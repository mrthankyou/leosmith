//! The safety pass: makes generated programs acceptable to the compiler without removing
//! their runtime halting behaviour.
//!
//! Leo rejects a program if an operation whose operands are compile-time constants would
//! halt (`[ECEV0378000] ... failed at compile time`). Constants reach operations through
//! literals, unrolled loop variables, inlined helper arguments, and the algebraic rules of
//! `SsaConstPropagation` (`x * 0 -> 0`, `x && false -> false`, `x == x -> true`, ...).
//!
//! This module abstractly interprets the program the way the compiler's constant folding
//! sees it (loops unrolled, helpers interpreted per call site, both branches of every `if`
//! visited, the statements after a `return` it always reaches dropped, aggregates tracked
//! element by element). Each value is `Known` (exact), `Const` (compile-time constant, value unknown)
//! or `Dyn` (depends on inputs or chain state). A halting operation whose operands are all
//! constant and which halts (or might) is replaced by its total version (`add` ->
//! `add_wrapped`, `div` -> `div_wrapped(b | 1)`, lossy cast -> literal, ...). The pass runs
//! to a fixpoint.
//!
//! The analysis errs towards "constant": treating a runtime value as constant only causes
//! an unnecessary (harmless) rewrite, while the opposite mistake causes a compile error.

use crate::{
    ast::*,
    int::{self, Int},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq)]
enum Abs {
    Known(Lit),
    Const,
    Dyn(u32),
    Arr(Vec<Abs>),
    Struct(Vec<(String, Abs)>),
    Tuple(Vec<Abs>),
}

impl Abs {
    fn is_const(&self) -> bool {
        match self {
            Abs::Known(_) | Abs::Const => true,
            Abs::Dyn(_) => false,
            Abs::Arr(xs) | Abs::Tuple(xs) => xs.iter().all(Abs::is_const),
            Abs::Struct(fs) => fs.iter().all(|(_, a)| a.is_const()),
        }
    }

    fn fully_known(&self) -> bool {
        match self {
            Abs::Known(_) => true,
            Abs::Const | Abs::Dyn(_) => false,
            Abs::Arr(xs) | Abs::Tuple(xs) => xs.iter().all(Abs::fully_known),
            Abs::Struct(fs) => fs.iter().all(|(_, a)| a.fully_known()),
        }
    }

    fn has_dyn(&self) -> bool {
        !self.is_const()
    }

    fn known(&self) -> Option<&Lit> {
        if let Abs::Known(l) = self { Some(l) } else { None }
    }

    fn kz(&self) -> bool {
        self.known().is_some_and(Lit::is_zero)
    }

    fn ko(&self) -> bool {
        self.known().is_some_and(Lit::is_one)
    }

    fn kb(&self, b: bool) -> bool {
        self.known() == Some(&Lit::Bool(b))
    }
}

/// The path condition of a statement.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Guard {
    True,
    False,
    Const,
    Dyn,
}

impl Guard {
    fn and(self, c: &Abs, positive: bool) -> Guard {
        match (self, c) {
            (Guard::False, _) => Guard::False,
            (g, Abs::Known(Lit::Bool(b))) => {
                if *b == positive {
                    g
                } else {
                    Guard::False
                }
            }
            (Guard::Dyn, _) => Guard::Dyn,
            (_, c) if c.is_const() => Guard::Const,
            _ => Guard::Dyn,
        }
    }
}

type Env = BTreeMap<String, Abs>;

/// Whether a statement ends its block for the compiler: a `return`, reached through
/// conditions it folds. The compiler drops the statements after such a return.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Term {
    No,
    /// Through constant conditions whose value we do not know, or in a way whose treatment we
    /// do not model: the statements after it may or may not count.
    May,
    Must,
}

thread_local! {
    /// `SMITH_SAFETY_TRACE=<let name>`: print every subexpression of that `let` as evaluated.
    static TRACE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub struct SafetyStats {
    pub passes: usize,
    pub repairs: usize,
}

struct Interp<'p> {
    structs: &'p [StructDef],
    storage: &'p [Storage],
    imports: &'p [External],
    mappings: &'p [Mapping],
    /// The result types of the program's views.
    views: Vec<Vec<Ty>>,
    helpers: Vec<Option<Func>>,
    called: Vec<bool>,
    /// The global constants, visible in every function.
    globals: Env,
    next_id: u32,
    changed: bool,
    repairs: usize,
    /// The declared type of each local (names are unique within a program).
    var_tys: BTreeMap<String, Ty>,
    /// The parts each runtime aggregate was split into (see `shape`).
    expanded: BTreeMap<u32, Abs>,
}

pub fn make_safe(prog: &mut Program) -> SafetyStats {
    let mut stats = SafetyStats { passes: 0, repairs: 0 };
    let helpers = std::mem::take(&mut prog.helpers);
    let mut consts = std::mem::take(&mut prog.consts);
    let mut it = Interp {
        globals: Env::new(),
        structs: &prog.structs,
        storage: &prog.storage,
        imports: &prog.imports,
        mappings: &prog.mappings,
        views: prog.views.iter().map(|f| f.rets.iter().map(|(t, _)| t.clone()).collect()).collect(),
        called: vec![false; helpers.len()],
        helpers: helpers.into_iter().map(Some).collect(),
        next_id: 0,
        changed: false,
        repairs: 0,
        var_tys: BTreeMap::new(),
        expanded: BTreeMap::new(),
    };
    for _ in 0..100 {
        stats.passes += 1;
        it.changed = false;
        it.called.iter_mut().for_each(|c| *c = false);
        // Global constants, in order (each sees the earlier ones).
        it.globals.clear();
        for (name, _, e) in consts.iter_mut() {
            let env = it.globals.clone();
            let v = it.eval(e, &env, None);
            it.globals.insert(name.clone(), v);
        }
        for f in prog.entries.iter_mut().chain(prog.views.iter_mut()) {
            let args = f.params.iter().map(|p| it.dyn_of(&p.ty, None)).collect();
            it.exec_fn(f, args, None);
        }
        // Helpers that are never called are still compiled (and generic templates are still
        // constant-folded before monomorphization drops them); their parameters are runtime
        // values. A template is interpreted with N = 1, which covers every N-independent constant.
        for h in 0..it.helpers.len() {
            if !it.called[h] {
                let mut f = it.helpers[h].take().unwrap();
                let n = f.generic.then_some(1);
                let args = f.params.iter().map(|p| p.ty.clone()).collect::<Vec<_>>();
                let args = args.iter().map(|t| it.dyn_of(t, n)).collect();
                it.exec_fn(&mut f, args, n);
                it.helpers[h] = Some(f);
            }
        }
        if !it.changed {
            break;
        }
    }
    stats.repairs = it.repairs;
    prog.helpers = it.helpers.into_iter().map(Option::unwrap).collect();
    prog.consts = consts;
    stats
}

impl Interp<'_> {
    fn fresh(&mut self) -> Abs {
        self.next_id += 1;
        Abs::Dyn(self.next_id)
    }

    fn repaired(&mut self) {
        self.changed = true;
        self.repairs += 1;
    }

    /// A runtime value of the given type, with the shape of the type.
    fn dyn_of(&mut self, ty: &Ty, n: Option<u32>) -> Abs {
        match ty {
            Ty::Array(e, len) => {
                let k = match len {
                    Len::N(k) => *k,
                    Len::Param => n.unwrap_or(1),
                };
                Abs::Arr((0..k).map(|_| self.dyn_of(e, n)).collect())
            }
            Ty::Struct(si) => {
                let fields = self.structs[*si].fields.clone();
                Abs::Struct(fields.iter().map(|(f, t)| (f.clone(), self.dyn_of(t, n))).collect())
            }
            Ty::Optional(t) => {
                let is_some = self.fresh();
                opt(is_some, self.dyn_of(t, n))
            }
            _ => self.fresh(),
        }
    }

    /// `v`, given the shape of its array or struct type, so that a later write to one element
    /// or field lands (the compiler tracks elements separately). A runtime aggregate always
    /// splits into the same parts, so copies of it stay equal.
    fn shape(&mut self, v: Abs, ty: &Ty, n: Option<u32>) -> Abs {
        match (v, ty) {
            (Abs::Dyn(id), Ty::Array(..) | Ty::Struct(_)) => {
                if let Some(x) = self.expanded.get(&id) {
                    return x.clone();
                }
                let x = self.dyn_of(ty, n);
                self.expanded.insert(id, x.clone());
                x
            }
            (Abs::Const, Ty::Array(e, len)) => {
                let k = match len {
                    Len::N(k) => *k,
                    Len::Param => n.unwrap_or(1),
                };
                Abs::Arr((0..k).map(|_| self.shape(Abs::Const, e, n)).collect())
            }
            (Abs::Const, Ty::Struct(si)) => {
                let fields = self.structs[*si].fields.clone();
                Abs::Struct(fields.iter().map(|(f, t)| (f.clone(), self.shape(Abs::Const, t, n))).collect())
            }
            (Abs::Arr(xs), Ty::Array(e, _)) => Abs::Arr(xs.into_iter().map(|x| self.shape(x, e, n)).collect()),
            (Abs::Struct(fs), Ty::Struct(si)) => {
                let fields = self.structs[*si].fields.clone();
                Abs::Struct(
                    fs.into_iter()
                        .map(|(f, x)| {
                            let x = match fields.iter().find(|(g, _)| *g == f) {
                                Some((_, t)) => self.shape(x, t, n),
                                None => x,
                            };
                            (f, x)
                        })
                        .collect(),
                )
            }
            (v, _) => v,
        }
    }

    /// Binds a local of a declared type.
    fn bind(&mut self, env: &mut Env, name: &str, ty: &Ty, v: Abs, n: Option<u32>) {
        let v = self.shape(v, ty, n);
        self.var_tys.insert(name.to_string(), ty.clone());
        env.insert(name.to_string(), v);
    }

    // -----------------------------------------------------------------------
    // Functions and statements
    // -----------------------------------------------------------------------

    fn exec_fn(&mut self, f: &mut Func, args: Vec<Abs>, n: Option<u32>) -> Abs {
        self.exec_fn_c(f, args, n, None)
    }

    /// `c` is the value of a const parameter `C` (unknown for a template that is not called).
    fn exec_fn_c(&mut self, f: &mut Func, args: Vec<Abs>, n: Option<u32>, c: Option<Abs>) -> Abs {
        let mut env = self.globals.clone();
        if let Some(t) = f.cparam.clone() {
            let v = c.unwrap_or_else(|| self.dyn_of(&t, None));
            self.bind(&mut env, "C", &t, v, n);
        }
        for (p, a) in f.params.iter().zip(args) {
            self.bind(&mut env, &p.name, &p.ty, a, n);
        }
        let mut rets = Vec::new();
        self.exec_stmts(&mut f.body, &mut env, Guard::True, &mut rets, n);
        if let Some(fb) = &mut f.final_block {
            let mut fenv = env.clone();
            let mut unused = Vec::new();
            self.exec_stmts(&mut fb.body, &mut fenv, Guard::True, &mut unused, n);
        }
        self.combine_returns(rets)
    }

    fn combine_returns(&mut self, rets: Vec<(Guard, Abs)>) -> Abs {
        let mut cands: Vec<(Guard, Abs)> = Vec::new();
        for (g, v) in rets {
            if g == Guard::False {
                continue;
            }
            let stop = g == Guard::True;
            cands.push((g, v));
            if stop {
                break;
            }
        }
        if cands.is_empty() {
            return Abs::Const;
        }
        let all_const_guards = cands.iter().all(|(g, _)| *g != Guard::Dyn);
        // A return reached through constant guards only may be the one the compiler keeps (its
        // guard folds to true, and the earlier ones to false): err towards its value.
        let const_reachable: Vec<Abs> = cands.iter().take_while(|(g, _)| *g != Guard::Dyn).map(|(_, v)| v.clone()).collect();
        let mut it = cands.into_iter();
        let mut acc = it.next().unwrap().1;
        for (_, v) in it {
            let c = if all_const_guards { Abs::Const } else { self.fresh() };
            acc = self.merge(&c, &v, &acc);
        }
        for v in &const_reachable {
            acc = lean_const(acc, v);
        }
        acc
    }

    fn exec_block(&mut self, stmts: &mut [Stmt], env: &mut Env, g: Guard, rets: &mut Vec<(Guard, Abs)>, n: Option<u32>) -> Term {
        let before: BTreeSet<String> = env.keys().cloned().collect();
        let t = self.exec_stmts(stmts, env, g, rets, n);
        env.retain(|k, _| before.contains(k));
        t
    }

    fn exec_stmts(&mut self, stmts: &mut [Stmt], env: &mut Env, g: Guard, rets: &mut Vec<(Guard, Abs)>, n: Option<u32>) -> Term {
        let mut end: Option<(Term, Env, usize)> = None;
        for s in stmts.iter_mut() {
            let t = self.exec_stmt(s, env, g, rets, n);
            if end.is_none() && t != Term::No {
                end = Some((t, env.clone(), rets.len()));
            }
        }
        // The statements after the end are still visited (their operations may be checked),
        // but their effects are dropped, or (when the end is uncertain) only kept where both
        // views agree.
        match end {
            None => Term::No,
            Some((t, snap, len)) => {
                if t == Term::Must {
                    rets.truncate(len);
                    for (k, v) in env.iter_mut() {
                        if let Some(x) = snap.get(k) {
                            *v = x.clone();
                        }
                    }
                } else {
                    for (k, v) in env.iter_mut() {
                        if let Some(x) = snap.get(k) {
                            *v = lean_const(v.clone(), x);
                        }
                    }
                }
                t
            }
        }
    }

    fn exec_stmt(&mut self, s: &mut Stmt, env: &mut Env, g: Guard, rets: &mut Vec<(Guard, Abs)>, n: Option<u32>) -> Term {
        match s {
            Stmt::Let(name, ty, e) => {
                let trace = std::env::var("SMITH_SAFETY_TRACE").is_ok_and(|t| t == *name);
                if trace {
                    TRACE.with(|t| t.set(true));
                }
                let v = self.eval(e, env, n);
                TRACE.with(|t| t.set(false));
                if std::env::var_os("SMITH_SAFETY_DEBUG").is_some() {
                    eprintln!("let {name} = {v:?}");
                }
                self.bind(env, name, ty, v, n);
            }
            Stmt::Const(name, ty, e) => {
                let v = self.eval(e, env, n);
                self.bind(env, name, ty, v, n);
            }
            Stmt::LetTuple(names, e) => {
                let v = self.eval(e, env, n);
                for (i, (name, ty)) in names.iter().enumerate() {
                    let x = match &v {
                        Abs::Tuple(xs) => xs[i].clone(),
                        other if other.is_const() => Abs::Const,
                        _ => self.fresh(),
                    };
                    self.bind(env, name, ty, x, n);
                }
            }
            Stmt::Assign(place, compound, e) => {
                let mut v = self.eval(e, env, n);
                let path = self.eval_path(&mut place.path, env, n);
                if let Some((op, ty)) = compound {
                    let cur = read_path(env.get(&place.var), &path);
                    let mut style = Style::Method;
                    v = self.bin(op, &mut style, ty, &cur, &v);
                }
                if path.is_empty()
                    && let Some(ty) = self.var_tys.get(&place.var).cloned()
                {
                    v = self.shape(v, &ty, n);
                }
                if let Some(root) = env.get_mut(&place.var) {
                    write_path(root, &path, v);
                }
            }
            Stmt::If(c, then, otherwise) => {
                let cv = self.eval(c, env, n);
                let mut env_t = env.clone();
                let tt = self.exec_block(then, &mut env_t, g.and(&cv, true), rets, n);
                let mut env_e = env.clone();
                let te = match otherwise {
                    Some(o) => self.exec_block(o, &mut env_e, g.and(&cv, false), rets, n),
                    None => Term::No,
                };
                let keys: Vec<String> = env.keys().cloned().collect();
                for k in keys {
                    let (a, b) = (env_t[&k].clone(), env_e[&k].clone());
                    let m = self.merge(&cv, &a, &b);
                    env.insert(k, m);
                }
                return match &cv {
                    Abs::Known(Lit::Bool(true)) => tt,
                    Abs::Known(Lit::Bool(false)) => te,
                    c if c.is_const() && tt == Term::Must && te == Term::Must => Term::Must,
                    _ if tt != Term::No && te != Term::No => Term::May,
                    c if c.is_const() && (tt != Term::No || te != Term::No) => Term::May,
                    _ => Term::No,
                };
            }
            Stmt::For { var, ty, lo, hi, body } => {
                let hi = match hi {
                    Bound::N(h) => *h,
                    Bound::Param => n.unwrap_or(1) as i32,
                };
                // A return in an iteration ends the loop like the statements after it.
                let mut end: Option<(Term, Env, usize)> = None;
                for k in *lo..hi {
                    env.insert(var.clone(), Abs::Known(Lit::Int(*ty, Int::from_i128(k as i128))));
                    let t = self.exec_block(body, env, g, rets, n);
                    if end.is_none() && t != Term::No {
                        end = Some((t, env.clone(), rets.len()));
                    }
                }
                env.remove(var.as_str());
                if let Some((t, mut snap, len)) = end {
                    snap.remove(var.as_str());
                    if t == Term::Must {
                        rets.truncate(len);
                        for (k, v) in env.iter_mut() {
                            if let Some(x) = snap.get(k) {
                                *v = x.clone();
                            }
                        }
                    } else {
                        for (k, v) in env.iter_mut() {
                            if let Some(x) = snap.get(k) {
                                *v = lean_const(v.clone(), x);
                            }
                        }
                    }
                    return t;
                }
            }
            Stmt::Assert(c) => {
                // Not a compile error, but an assertion that always fails is useless.
                if self.eval(c, env, n).kb(false) {
                    *s = Stmt::Nop;
                    self.repaired();
                }
            }
            Stmt::AssertEq(..) | Stmt::AssertNeq(..) => {
                let is_eq = matches!(s, Stmt::AssertEq(..));
                let (a, b) = match s {
                    Stmt::AssertEq(a, b) | Stmt::AssertNeq(a, b) => (a, b),
                    _ => unreachable!(),
                };
                let (va, vb) = (self.eval(a, env, n), self.eval(b, env, n));
                if va.fully_known() && vb.fully_known() && ((va == vb) != is_eq) {
                    *s = Stmt::Nop;
                    self.repaired();
                }
            }
            Stmt::Return(es) => {
                let vals: Vec<Abs> = es.iter_mut().map(|e| self.eval(e, env, n)).collect();
                let v = if vals.len() == 1 { vals.into_iter().next().unwrap() } else { Abs::Tuple(vals) };
                rets.push((g, v));
                return Term::Must;
            }
            Stmt::MapSet(_, k, v) => {
                self.eval(k, env, n);
                self.eval(v, env, n);
            }
            Stmt::MapRemove(_, k) => {
                self.eval(k, env, n);
            }
            // Storage holds chain state: whatever is read from it is a runtime value.
            Stmt::RunFinal(_) => {}
            Stmt::Call(e) => {
                self.eval(e, env, n);
            }
            Stmt::Storage(op) => match op {
                StorageOp::Assign(_, e) | StorageOp::Push(_, e) => {
                    self.eval(e, env, n);
                }
                StorageOp::Set(_, i, e) => {
                    self.eval(i, env, n);
                    self.eval(e, env, n);
                }
                StorageOp::Clear(_) => {}
                StorageOp::Pop(x, s) => {
                    let ty = Ty::Optional(Box::new(self.storage[*s].ty.clone()));
                    let v = self.dyn_of(&ty, n);
                    env.insert(x.clone(), v);
                }
                StorageOp::SwapRemove(x, s, i) => {
                    self.eval(i, env, n);
                    let ty = self.storage[*s].ty.clone();
                    let v = self.dyn_of(&ty, n);
                    env.insert(x.clone(), v);
                }
            },
            Stmt::Nop => {}
        }
        Term::No
    }

    /// Evaluates the index expressions of a place path.
    fn eval_path(&mut self, path: &mut [Access], env: &Env, n: Option<u32>) -> Vec<PathStep> {
        path.iter_mut()
            .map(|a| match a {
                Access::Index(e) => match self.eval(e, env, n) {
                    Abs::Known(Lit::Int(_, k)) => PathStep::Index(Some(k.mag as usize)),
                    _ => PathStep::Index(None),
                },
                Access::Field(f) => PathStep::Field(f.clone()),
            })
            .collect()
    }

    // -----------------------------------------------------------------------
    // Expressions
    // -----------------------------------------------------------------------

    // `n` (the generic helper's `N`) only matters to statements, but is threaded through.
    #[allow(clippy::only_used_in_recursion)]
    fn eval(&mut self, e: &mut Expr, env: &Env, n: Option<u32>) -> Abs {
        let v = self.eval_inner(e, env, n);
        if TRACE.with(|t| t.get()) {
            let kind = format!("{e:?}");
            eprintln!("  {:<60} => {v:?}", kind.chars().take(60).collect::<String>());
        }
        v
    }

    #[allow(clippy::only_used_in_recursion)]
    fn eval_inner(&mut self, e: &mut Expr, env: &Env, n: Option<u32>) -> Abs {
        match e {
            Expr::Lit(l) | Expr::Untyped(l) => Abs::Known(*l),
            Expr::Var(x) => match env.get(x.as_str()) {
                Some(v) => v.clone(),
                None => self.fresh(),
            },
            Expr::Index(b, i) => {
                let bv = self.eval(b, env, n);
                let iv = self.eval(i, env, n);
                match (bv, iv) {
                    (Abs::Arr(xs), Abs::Known(Lit::Int(_, k))) if (k.mag as usize) < xs.len() => xs[k.mag as usize].clone(),
                    (b, _) if b.is_const() => Abs::Const,
                    _ => self.fresh(),
                }
            }
            Expr::Member(b, f) => {
                let bv = self.eval(b, env, n);
                match bv {
                    Abs::Struct(fs) => match fs.into_iter().find(|(name, _)| name == f) {
                        Some((_, v)) => v,
                        None => self.fresh(),
                    },
                    // An element of a call's results (`h(x).1`).
                    Abs::Tuple(xs) if f.parse::<usize>().is_ok_and(|i| i < xs.len()) => xs[f.parse::<usize>().unwrap()].clone(),
                    b if b.is_const() => Abs::Const,
                    _ => self.fresh(),
                }
            }
            Expr::Bin(op, style, ty, l, r) => {
                let lv = self.eval(l, env, n);
                let rv = self.eval(r, env, n);
                let ty = ty.clone();
                self.bin(op, style, &ty, &lv, &rv)
            }
            Expr::Un(op, ty, x) => {
                let v = self.eval(x, env, n);
                let ty = ty.clone();
                self.un(op, &ty, &v)
            }
            Expr::Cast(x, from, to) => {
                let v = self.eval(x, env, n);
                match self.cast(from, to, &v) {
                    Some(v) => v,
                    None => {
                        // A constant lossy cast that may halt: replace it by a literal.
                        let lit = Lit::zero_of(to).expect("casts are to scalar types");
                        *e = Expr::Lit(lit);
                        self.repaired();
                        Abs::Known(lit)
                    }
                }
            }
            Expr::Ternary(c, t, f) => {
                let cv = self.eval(c, env, n);
                let tv = self.eval(t, env, n);
                let fv = self.eval(f, env, n);
                self.merge(&cv, &tv, &fv)
            }
            Expr::StructInit(si, inits, base) => {
                let base_v = base.as_ref().and_then(|b| env.get(b.as_str()).cloned());
                let mut given: Vec<(String, Abs)> = Vec::new();
                for (f, x) in inits.iter_mut() {
                    let v = self.eval(x, env, n);
                    given.push((f.clone(), v));
                }
                let fields = self.structs[*si].fields.clone();
                let mut out = Vec::new();
                for (f, _) in fields {
                    let v = match given.iter().find(|(g, _)| *g == f) {
                        Some((_, v)) => v.clone(),
                        None => match &base_v {
                            Some(Abs::Struct(bf)) => bf.iter().find(|(g, _)| *g == f).map(|(_, v)| v.clone()).unwrap_or(Abs::Const),
                            Some(b) if b.is_const() => Abs::Const,
                            _ => self.fresh(),
                        },
                    };
                    out.push((f, v));
                }
                Abs::Struct(out)
            }
            Expr::ArrayLit(xs) => Abs::Arr(xs.iter_mut().map(|x| self.eval(x, env, n)).collect()),
            Expr::Repeat(x, k) => {
                let v = self.eval(x, env, n);
                Abs::Arr(vec![v; *k as usize])
            }
            Expr::Call(h, cn, args) => {
                let argv: Vec<Abs> = args.iter_mut().map(|a| self.eval(a, env, n)).collect();
                // A length `N`, or the value of `C` (a constant the compiler substitutes).
                let (cn, cv) = match cn {
                    None => (None, None),
                    Some(CArg::N(k)) => (Some(*k), None),
                    Some(CArg::Val(c)) => (None, Some(self.eval(c, env, n))),
                };
                let h = *h;
                self.called[h] = true;
                let mut f = self.helpers[h].take().expect("helpers never recurse");
                let r = self.exec_fn_c(&mut f, argv, cn, cv);
                self.helpers[h] = Some(f);
                r
            }
            Expr::MapGet(m, k) => {
                self.eval(k, env, n);
                let ty = self.mappings[*m].value.clone();
                self.dyn_of(&ty, None)
            }
            Expr::MapGetOrUse(m, k, d) => {
                self.eval(k, env, n);
                self.eval(d, env, n);
                let ty = self.mappings[*m].value.clone();
                self.dyn_of(&ty, None)
            }
            Expr::MapContains(_, k) => {
                self.eval(k, env, n);
                self.fresh()
            }
            // Values the compiler might know (the program's address, the network, ...) count as
            // constants.
            Expr::Ctx(c) => {
                if c.is_runtime() {
                    self.fresh()
                } else {
                    Abs::Const
                }
            }
            // A hash cannot halt (the generator only hashes inputs that fit); it is constant
            // when its input is.
            Expr::Hash(_, x) => {
                let v = self.eval(x, env, n);
                if v.is_const() { Abs::Const } else { self.fresh() }
            }
            // An optional is modelled as the pair the compiler lowers it to: `(is_some, val)`.
            // The value of `none` is some constant.
            Expr::StorageRead(s) => {
                let ty = Ty::Optional(Box::new(self.storage[*s].ty.clone()));
                self.dyn_of(&ty, n)
            }
            Expr::VecLen(_) => self.fresh(),
            // A record's fields are checked (and read) at run time.
            Expr::DynCast(e) | Expr::DynField(e, _) => {
                self.eval(e, env, n);
                self.fresh()
            }
            // Another program's results are runtime values.
            Expr::ExtCall(i, f, args) => {
                for a in args.iter_mut() {
                    self.eval(a, env, n);
                }
                let rets = self.imports[*i].entries[*f].rets.clone();
                let mut vs: Vec<Abs> = rets.iter().map(|t| self.dyn_of(t, n)).collect();
                if vs.len() == 1 { vs.pop().unwrap() } else { Abs::Tuple(vs) }
            }
            Expr::VecGet(s, i) => {
                self.eval(i, env, n);
                let ty = Ty::Optional(Box::new(self.storage[*s].ty.clone()));
                self.dyn_of(&ty, n)
            }
            Expr::NoneLit => opt(Abs::Known(Lit::Bool(false)), Abs::Const),
            Expr::Wrap(x) => {
                let v = self.eval(x, env, n);
                opt(Abs::Known(Lit::Bool(true)), v)
            }
            // `unwrap` asserts `is_some` (at run time, even when it is a constant `false`).
            Expr::Unwrap(x) => {
                let v = self.eval(x, env, n);
                match opt_parts(&v) {
                    Some((_, val)) => val,
                    None if v.is_const() => Abs::Const,
                    None => self.fresh(),
                }
            }
            Expr::UnwrapOr(x, d) => {
                let v = self.eval(x, env, n);
                let dv = self.eval(d, env, n);
                match opt_parts(&v) {
                    Some((is_some, val)) => self.merge(&is_some, &val, &dv),
                    None if v.is_const() && dv.is_const() => Abs::Const,
                    None => self.fresh(),
                }
            }
            // Likewise a commitment, when both its input and its randomness are.
            Expr::Commit(_, x, r) => {
                let (v, w) = (self.eval(x, env, n), self.eval(r, env, n));
                if v.is_const() && w.is_const() { Abs::Const } else { self.fresh() }
            }
            // The compiler might know these (as it might know `edition()`): constants.
            Expr::Prog(..) => Abs::Const,
            // The standard library: the generator is a constant; the Aleo generator (and its
            // powers) and random values are resolved at run time; the rest is constant when its
            // operands are. None of them halts as generated outside raw mode.
            Expr::Std(f, args) => {
                let vs: Vec<Abs> = args.iter_mut().map(|a| self.eval(a, env, n)).collect();
                match f {
                    StdFn::Generator => Abs::Const,
                    StdFn::AleoGenerator | StdFn::AleoGeneratorPowers | StdFn::Rand(_) => self.fresh(),
                    _ if vs.iter().all(Abs::is_const) => Abs::Const,
                    _ => self.fresh(),
                }
            }
            // A view is a separate function, run on chain: its results are runtime values.
            Expr::ViewCall(imp, v, args) => {
                for a in args.iter_mut() {
                    self.eval(a, env, n);
                }
                let rets = match imp {
                    None => self.views[*v].clone(),
                    Some(i) => self.imports[*i].views[*v].rets.clone(),
                };
                let mut vs: Vec<Abs> = rets.iter().map(|t| self.dyn_of(t, n)).collect();
                if vs.len() == 1 { vs.pop().unwrap() } else { Abs::Tuple(vs) }
            }
            // A signature check cannot halt; it is constant when its operands are.
            Expr::Verify(_, s, a, m) => {
                let vs = [self.eval(s, env, n), self.eval(a, env, n), self.eval(m, env, n)];
                if vs.iter().all(Abs::is_const) { Abs::Const } else { self.fresh() }
            }
        }
    }

    /// Phi / ternary: `c ? a : b`.
    fn merge(&mut self, c: &Abs, a: &Abs, b: &Abs) -> Abs {
        match c {
            Abs::Known(Lit::Bool(true)) => return a.clone(),
            Abs::Known(Lit::Bool(false)) => return b.clone(),
            _ => {}
        }
        if a == b {
            return a.clone();
        }
        match (a, b) {
            (Abs::Arr(x), Abs::Arr(y)) if x.len() == y.len() => {
                Abs::Arr(x.iter().zip(y).map(|(p, q)| self.merge(c, p, q)).collect())
            }
            (Abs::Tuple(x), Abs::Tuple(y)) if x.len() == y.len() => {
                Abs::Tuple(x.iter().zip(y).map(|(p, q)| self.merge(c, p, q)).collect())
            }
            (Abs::Struct(x), Abs::Struct(y)) if x.len() == y.len() => {
                Abs::Struct(x.iter().zip(y).map(|((f, p), (_, q))| (f.clone(), self.merge(c, p, q))).collect())
            }
            // `c ? true : false` is `c`.
            (Abs::Known(Lit::Bool(true)), Abs::Known(Lit::Bool(false))) => c.clone(),
            // A constant condition makes the result whichever arm it selects; we do not know
            // which, so (erring towards constant) call it constant.
            _ if c.is_const() => Abs::Const,
            // Two distinct literals under a runtime condition stay a ternary: SsaConstPropagation
            // only collapses identical SSA variables and identical *bool* literals.
            (Abs::Known(_), Abs::Known(_)) => self.fresh(),
            // Two constants of which we do not know both values might be the same variable or
            // the same bool literal, which the compiler would collapse: err towards constant.
            _ if a.is_const() && b.is_const() => Abs::Const,
            _ => self.fresh(),
        }
    }

    fn bin(&mut self, op: &mut BinOp, style: &mut Style, ty: &Ty, l: &Abs, r: &Abs) -> Abs {
        loop {
            if can_halt(*op, ty) {
                let repair = if l.is_const() && r.is_const() {
                    match exact_bin(*op, ty, l, r) {
                        Some(Ok(v)) => return v,
                        // Halts, or might (value unknown).
                        _ => true,
                    }
                } else {
                    certain_halt(*op, ty, l, r)
                };
                if repair {
                    let total = op.total_version(ty).expect("every halting binary op has a total version");
                    *op = total;
                    if op.infix().is_none() {
                        *style = Style::Method;
                    }
                    self.repaired();
                    continue;
                }
            }
            if l.fully_known() && r.fully_known() {
                if std::env::var_os("SMITH_SAFETY_DEBUG").is_some() && !matches!(exact_bin(*op, ty, l, r), Some(Ok(_))) {
                    eprintln!("imprecise: {op:?} on {ty:?}: {l:?}, {r:?}");
                }
                match exact_bin(*op, ty, l, r) {
                    Some(Ok(v)) => return v,
                    // A total operation cannot halt; if the model disagrees, stay conservative.
                    Some(Err(())) | None => return Abs::Const,
                }
            }
            // `==` on optionals: only the self-comparison rule.
            if let Ty::Optional(_) = ty {
                if l == r && l.has_dyn() {
                    return Abs::Known(Lit::Bool(*op == BinOp::Eq));
                }
                if (matches!(l, Abs::Const) && r.has_dyn()) || (matches!(r, Abs::Const) && l.has_dyn()) {
                    return Abs::Const;
                }
                return if l.is_const() && r.is_const() { Abs::Const } else { self.fresh() };
            }
            if let Some(v) = algebraic(*op, ty, l, r) {
                return v;
            }
            return if l.is_const() && r.is_const() { Abs::Const } else { self.fresh() };
        }
    }

    fn un(&mut self, op: &mut UnOp, ty: &Ty, v: &Abs) -> Abs {
        loop {
            let halting = match (*op, ty) {
                (UnOp::Neg | UnOp::Abs, Ty::Int(t)) => t.signed(),
                (UnOp::Inv | UnOp::SquareRoot, _) => true,
                _ => false,
            };
            if halting && v.is_const() {
                match exact_un(*op, ty, v) {
                    Some(Ok(x)) => return x,
                    _ => {
                        *op = op.total_version(ty).expect("every halting unary op has a total version");
                        self.repaired();
                        continue;
                    }
                }
            }
            if halting {
                return self.fresh();
            }
            return match exact_un(*op, ty, v) {
                Some(Ok(x)) => x,
                _ if v.is_const() => Abs::Const,
                _ => self.fresh(),
            };
        }
    }

    /// `None`: the cast is constant and may halt, so it must be replaced.
    fn cast(&mut self, from: &Ty, to: &Ty, v: &Abs) -> Option<Abs> {
        let lossless = match (from, to) {
            (Ty::Bool, _)
            | (Ty::Int(_) | Ty::Address | Ty::Group | Ty::Scalar, Ty::Field)
            | (Ty::Group, Ty::Address)
            | (Ty::Address, Ty::Group)
            | (Ty::Int(_), Ty::Scalar) => true,
            (Ty::Int(f), Ty::Int(t)) => {
                (f.signed() == t.signed() && f.bits() <= t.bits()) || (!f.signed() && t.signed() && f.bits() < t.bits())
            }
            _ => false,
        };
        let known_int = |v: &Abs| -> Option<Int> {
            match v {
                Abs::Known(Lit::Int(_, x)) => Some(*x),
                Abs::Known(Lit::Bool(b)) => Some(if *b { Int::ONE } else { Int::ZERO }),
                Abs::Known(Lit::Field(FieldLit::Small(x))) => Some(Int::new(false, *x)),
                _ => None,
            }
        };
        if !v.is_const() {
            return Some(self.fresh());
        }
        match (known_int(v), to) {
            (Some(x), Ty::Int(t)) => {
                if int::cast(*t, x).is_ok() {
                    Some(Abs::Known(Lit::Int(*t, x)))
                } else {
                    None
                }
            }
            (Some(x), Ty::Field) if !x.neg => Some(Abs::Known(Lit::Field(FieldLit::Small(x.mag)))),
            // snarkVM casts an integer to a field by its bits: `-1i8 as field` is `255field`.
            (Some(x), Ty::Field) => match from {
                Ty::Int(ft) => Some(Abs::Known(Lit::Field(FieldLit::Small(x.to_bits(*ft))))),
                _ => Some(Abs::Const),
            },
            _ if lossless => Some(Abs::Const),
            _ => None,
        }
    }
}

fn opt(is_some: Abs, val: Abs) -> Abs {
    Abs::Struct(vec![("is_some".into(), is_some), ("val".into(), val)])
}

fn opt_parts(v: &Abs) -> Option<(Abs, Abs)> {
    match v {
        Abs::Struct(fs) if fs.len() == 2 && fs[0].0 == "is_some" => Some((fs[0].1.clone(), fs[1].1.clone())),
        _ => None,
    }
}

/// `acc`, made constant wherever `alt` (another value the expression may fold to) is constant,
/// element by element.
fn lean_const(acc: Abs, alt: &Abs) -> Abs {
    match (acc, alt) {
        (Abs::Tuple(xs), Abs::Tuple(ys)) if xs.len() == ys.len() => {
            Abs::Tuple(xs.into_iter().zip(ys).map(|(x, y)| lean_const(x, y)).collect())
        }
        (Abs::Arr(xs), Abs::Arr(ys)) if xs.len() == ys.len() => {
            Abs::Arr(xs.into_iter().zip(ys).map(|(x, y)| lean_const(x, y)).collect())
        }
        (Abs::Struct(xs), Abs::Struct(ys)) if xs.len() == ys.len() => {
            Abs::Struct(xs.into_iter().zip(ys).map(|((f, x), (_, y))| (f, lean_const(x, y))).collect())
        }
        (a, b) if a == *b => a,
        (_, b) if b.is_const() => Abs::Const,
        (a, _) => a,
    }
}

// ---------------------------------------------------------------------------
// Places
// ---------------------------------------------------------------------------

#[derive(Debug)]
enum PathStep {
    Index(Option<usize>),
    Field(String),
}

fn read_path(root: Option<&Abs>, path: &[PathStep]) -> Abs {
    let Some(mut cur) = root else { return Abs::Const };
    for step in path {
        cur = match (step, cur) {
            (PathStep::Index(Some(i)), Abs::Arr(xs)) if *i < xs.len() => &xs[*i],
            (PathStep::Field(f), Abs::Struct(fs)) => match fs.iter().find(|(g, _)| g == f) {
                Some((_, v)) => v,
                None => return Abs::Const,
            },
            // Unknown position: conservatively a constant.
            _ => return Abs::Const,
        };
    }
    cur.clone()
}

fn write_path(root: &mut Abs, path: &[PathStep], v: Abs) {
    match path.split_first() {
        None => *root = v,
        Some((PathStep::Index(Some(i)), rest)) => {
            if let Abs::Arr(xs) = root
                && *i < xs.len()
            {
                write_path(&mut xs[*i], rest, v);
            }
        }
        Some((PathStep::Field(f), rest)) => {
            if let Abs::Struct(fs) = root
                && let Some((_, x)) = fs.iter_mut().find(|(g, _)| g == f)
            {
                write_path(x, rest, v);
            }
        }
        Some((PathStep::Index(None), _)) => {}
    }
}

// ---------------------------------------------------------------------------
// Operation semantics
// ---------------------------------------------------------------------------

/// Can this operation halt for some operands of this type?
pub fn can_halt(op: BinOp, ty: &Ty) -> bool {
    use BinOp::*;
    match ty {
        Ty::Int(_) => matches!(op, Add | Sub | Mul | Div | DivW | Rem | RemW | Mod | Pow | Shl | Shr),
        Ty::Field => op == Div,
        _ => false,
    }
}

/// A halting operation with some runtime operand that nevertheless always halts.
fn certain_halt(op: BinOp, ty: &Ty, _l: &Abs, r: &Abs) -> bool {
    use BinOp::*;
    match op {
        Div | DivW | Rem | RemW | Mod => r.kz(),
        Shl | Shr => match (ty, r) {
            (Ty::Int(t), Abs::Known(Lit::Int(_, s))) => s.mag >= t.bits() as u128,
            _ => false,
        },
        _ => false,
    }
}

/// The algebraic simplifications of `SsaConstPropagation` (one operand a literal).
fn algebraic(op: BinOp, ty: &Ty, l: &Abs, r: &Abs) -> Option<Abs> {
    use BinOp::*;
    let num = matches!(ty, Ty::Int(_) | Ty::Field);
    Some(match op {
        Add | AddW if r.kz() => l.clone(),
        Add | AddW if l.kz() => r.clone(),
        Sub | SubW if r.kz() => l.clone(),
        Mul | MulW if r.ko() => l.clone(),
        Mul | MulW if l.ko() => r.clone(),
        Mul | MulW if num && r.kz() => r.clone(),
        Mul | MulW if num && l.kz() => l.clone(),
        Div | DivW if r.ko() => l.clone(),
        // `a.div_wrapped(b | 1)`: when `b | 1` folds to 1, the result is `a`.
        SafeDiv if matches!(r, Abs::Known(Lit::Int(_, b)) if b.mag <= 1 && !b.neg) => l.clone(),
        And if r.kb(true) => l.clone(),
        And if l.kb(true) => r.clone(),
        And if r.kb(false) => r.clone(),
        And if l.kb(false) => l.clone(),
        Or if r.kb(false) => l.clone(),
        Or if l.kb(false) => r.clone(),
        Or if r.kb(true) => r.clone(),
        Or if l.kb(true) => l.clone(),
        BitAnd if r.kz() => r.clone(),
        BitAnd if l.kz() => l.clone(),
        BitAnd if r.kb(true) => l.clone(),
        BitAnd if l.kb(true) => r.clone(),
        BitOr if r.kz() => l.clone(),
        BitOr if l.kz() => r.clone(),
        BitOr if r.kb(true) => r.clone(),
        BitOr if l.kb(true) => l.clone(),
        Xor if r.kz() => l.clone(),
        Xor if l.kz() => r.clone(),
        // An unknown constant may turn out to be the absorbing element (`0`, `false`, `true`),
        // and then the compiler folds the whole operation to a constant, whatever the other
        // operand is.
        Mul | MulW if num && (matches!(l, Abs::Const) || matches!(r, Abs::Const)) => Abs::Const,
        And | Or | BitAnd if matches!(l, Abs::Const) || matches!(r, Abs::Const) => Abs::Const,
        BitOr if *ty == Ty::Bool && (matches!(l, Abs::Const) || matches!(r, Abs::Const)) => Abs::Const,
        // Self-comparison of the same value.
        Eq if l == r && l.has_dyn() => Abs::Known(Lit::Bool(true)),
        Neq if l == r && l.has_dyn() => Abs::Known(Lit::Bool(false)),
        // An unknown constant may be a runtime value picked by a constant condition, so it may
        // be the other operand itself.
        Eq | Neq if (matches!(l, Abs::Const) && r.has_dyn()) || (matches!(r, Abs::Const) && l.has_dyn()) => Abs::Const,
        _ => return None,
    })
}

fn mag_of(a: &Abs) -> Option<u128> {
    match a {
        Abs::Known(Lit::Int(_, v)) if !v.neg => Some(v.mag),
        _ => None,
    }
}

/// Exact evaluation. `None`: the value cannot be computed here (e.g. field arithmetic).
fn exact_bin(op: BinOp, ty: &Ty, l: &Abs, r: &Abs) -> Option<Result<Abs, ()>> {
    use BinOp::*;
    let known_bool = |b: bool| Some(Ok(Abs::Known(Lit::Bool(b))));
    // Equality works on any (fully known) values.
    if matches!(op, Eq | Neq) {
        if l.fully_known() && r.fully_known() {
            return known_bool((l == r) == (op == Eq));
        }
        return None;
    }
    match (ty, l.known()?, r.known()?) {
        (Ty::Int(t), Lit::Int(_, a), rl) => {
            let t = *t;
            let a = *a;
            let b = match rl {
                Lit::Int(_, b) => *b,
                _ => return None,
            };
            let int = |x: Result<Int, ()>| Some(x.map(|v| Abs::Known(Lit::Int(t, v))));
            let ok = |v: Int| Some(Ok(Abs::Known(Lit::Int(t, v))));
            let mag = || mag_of(r);
            match op {
                Add => int(int::add(t, a, b)),
                AddW => ok(int::add_w(t, a, b)),
                Sub => int(int::sub(t, a, b)),
                SubW => ok(int::sub_w(t, a, b)),
                Mul => int(int::mul(t, a, b)),
                MulW => ok(int::mul_w(t, a, b)),
                Div => int(int::div(t, a, b)),
                DivW => int(int::div_w(t, a, b)),
                Rem => int(int::rem(t, a, b)),
                RemW => int(int::rem_w(t, a, b)),
                Mod => int(int::modulo(t, a, b)),
                SafeDiv => int(int::div_w(t, a, int::bitor(t, b, Int::ONE))),
                SafeRem => int(int::rem_w(t, a, int::bitor(t, b, Int::ONE))),
                SafeMod => int(int::modulo(t, a, int::bitor(t, b, Int::ONE))),
                Pow => int(int::pow(t, a, mag()?)),
                PowW => ok(int::pow_w(t, a, mag()?)),
                Shl => int(int::shl(t, a, mag()?)),
                ShlW => ok(int::shl_w(t, a, mag()?)),
                Shr => int(int::shr(t, a, mag()?)),
                ShrW => ok(int::shr_w(t, a, mag()?)),
                BitAnd => ok(int::bitand(t, a, b)),
                BitOr => ok(int::bitor(t, a, b)),
                Xor => ok(int::bitxor(t, a, b)),
                Lt => known_bool(a.cmp_val(b).is_lt()),
                Le => known_bool(a.cmp_val(b).is_le()),
                Gt => known_bool(a.cmp_val(b).is_gt()),
                Ge => known_bool(a.cmp_val(b).is_ge()),
                _ => None,
            }
        }
        (Ty::Bool, Lit::Bool(a), Lit::Bool(b)) => {
            let (a, b) = (*a, *b);
            match op {
                And | BitAnd => known_bool(a && b),
                Or | BitOr => known_bool(a || b),
                Nand => known_bool(!(a && b)),
                Nor => known_bool(!(a || b)),
                Xor => known_bool(a ^ b),
                _ => None,
            }
        }
        (Ty::Field, Lit::Field(a), Lit::Field(b)) => {
            let ord = |a: &FieldLit, b: &FieldLit| -> std::cmp::Ordering {
                // Small < Big < Max.
                let rank = |f: &FieldLit| match f {
                    FieldLit::Small(_) => 0,
                    FieldLit::Big(_) => 1,
                    FieldLit::Max => 2,
                };
                match (a, b) {
                    (FieldLit::Small(x), FieldLit::Small(y)) => x.cmp(y),
                    (FieldLit::Big(x), FieldLit::Big(y)) => x.iter().rev().cmp(y.iter().rev()),
                    _ => rank(a).cmp(&rank(b)),
                }
            };
            let field = |f: Option<FieldLit>| f.map(|f| Ok(Abs::Known(Lit::Field(f))));
            match op {
                Div if *b == FieldLit::Small(0) => Some(Err(())),
                Div if *b == FieldLit::Small(1) => field(Some(*a)),
                Div if *a == FieldLit::Small(0) => field(Some(*a)),
                Add => field(field_add(*a, *b)),
                Sub => field(field_add(*a, field_neg(*b)?)),
                Mul => field(field_mul(*a, *b)),
                // The powers whose value does not depend on the operands' size.
                Pow => match (*a, *b) {
                    (_, FieldLit::Small(0)) => field(Some(FieldLit::Small(1))),
                    (_, FieldLit::Small(1)) => field(Some(*a)),
                    (FieldLit::Small(0), _) => field(Some(FieldLit::Small(0))),
                    (FieldLit::Small(1), _) => field(Some(FieldLit::Small(1))),
                    _ => None,
                },
                Lt => known_bool(ord(a, b).is_lt()),
                Le => known_bool(ord(a, b).is_le()),
                Gt => known_bool(ord(a, b).is_gt()),
                Ge => known_bool(ord(a, b).is_ge()),
                _ => None,
            }
        }
        _ => None,
    }
}

fn exact_un(op: UnOp, ty: &Ty, v: &Abs) -> Option<Result<Abs, ()>> {
    match (ty, v.known()?) {
        (Ty::Int(t), Lit::Int(_, a)) => {
            let t = *t;
            let r = match op {
                UnOp::Neg => int::neg(t, *a),
                UnOp::NegW => Ok(int::neg_w(t, *a)),
                UnOp::Abs => int::abs(t, *a),
                UnOp::AbsW => Ok(int::abs_w(t, *a)),
                UnOp::Not => Ok(int::bitnot(t, *a)),
                _ => return None,
            };
            Some(r.map(|x| Abs::Known(Lit::Int(t, x))))
        }
        (Ty::Bool, Lit::Bool(b)) if op == UnOp::Not => Some(Ok(Abs::Known(Lit::Bool(!b)))),
        (Ty::Field, Lit::Field(f)) => match op {
            UnOp::Inv if *f == FieldLit::Small(0) => Some(Err(())),
            UnOp::Inv if *f == FieldLit::Small(1) => Some(Ok(Abs::Known(Lit::Field(*f)))),
            UnOp::Inv if *f == FieldLit::Max => Some(Ok(Abs::Known(Lit::Field(*f)))),
            UnOp::Neg => field_neg(*f).map(|x| Ok(Abs::Known(Lit::Field(x)))),
            UnOp::Double => field_add(*f, *f).map(|x| Ok(Abs::Known(Lit::Field(x)))),
            UnOp::Square => field_mul(*f, *f).map(|x| Ok(Abs::Known(Lit::Field(x)))),
            // 0 and 1 are their own square roots; anything else might not be a square.
            UnOp::SquareRoot if matches!(f, FieldLit::Small(0 | 1)) => Some(Ok(Abs::Known(Lit::Field(*f)))),
            UnOp::SquareRoot => Some(Err(())),
            _ => None,
        },
        _ => None,
    }
}

// Field arithmetic on the values the model can represent: small values (exact, since the
// modulus is far above 2^128) and `p - 1`. `None` when the result is not representable.

fn field_add(a: FieldLit, b: FieldLit) -> Option<FieldLit> {
    use FieldLit::*;
    match (a, b) {
        (Small(x), Small(y)) => x.checked_add(y).map(Small),
        (Max, Small(0)) | (Small(0), Max) => Some(Max),
        (Max, Small(k)) | (Small(k), Max) => Some(Small(k - 1)),
        (Max, Max) => None,
        // Large values: not computed.
        _ => None,
    }
}

fn field_neg(a: FieldLit) -> Option<FieldLit> {
    use FieldLit::*;
    match a {
        Small(0) => Some(Small(0)),
        Small(1) => Some(Max),
        Max => Some(Small(1)),
        Small(_) | Big(_) => None,
    }
}

fn field_mul(a: FieldLit, b: FieldLit) -> Option<FieldLit> {
    use FieldLit::*;
    match (a, b) {
        (Small(x), Small(y)) => x.checked_mul(y).map(Small),
        (Max, Max) => Some(Small(1)),
        (Max, Small(k)) | (Small(k), Max) => field_neg(Small(k)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn u8_lit(v: u128) -> Expr {
        Expr::Lit(Lit::Int(IntTy::U8, Int::new(false, v)))
    }

    fn entry(body: Vec<Stmt>) -> Program {
        Program {
            name: "t.aleo".into(),
            consts: vec![],
            structs: vec![],
            helpers: vec![],
            mappings: vec![],
            storage: vec![],
            constructor: Constructor::NoUpgrade,
            views: vec![],
            library: None,
            interfaces: vec![],
            implements: vec![],
            imports: vec![],
            inferred: Default::default(),
            annotations: Default::default(),
            modules: vec![],
            placed: Default::default(),
            entries: vec![Func {
                kind: FnKind::Regular,
                name: "e0".into(),
                is_entry: true,
                generic: false, cparam: None,
                params: vec![Param { name: "p".into(), ty: Ty::Int(IntTy::U8), mode: Mode::None }],
                rets: vec![(Ty::Int(IntTy::U8), Mode::None)],
                body,
                final_block: None,
            }],
        }
    }

    fn bin(op: BinOp, l: Expr, r: Expr) -> Expr {
        Expr::Bin(op, Style::Infix, Ty::Int(IntTy::U8), Box::new(l), Box::new(r))
    }

    fn op_of(p: &Program, i: usize) -> BinOp {
        match &p.entries[0].body[i] {
            Stmt::Let(_, _, Expr::Bin(op, ..)) => *op,
            other => panic!("unexpected {other:?}"),
        }
    }

    #[test]
    fn unwrap_or_sees_through_optionals() {
        // let o: u8? = p;   let x = 7u8 / o.unwrap_or(0u8);   (runtime: o is some)
        // let n: u8? = none; let y = 7u8 / n.unwrap_or(0u8);  (compile time: 7 / 0)
        let opt = Ty::Optional(Box::new(Ty::Int(IntTy::U8)));
        let unwrap_or = |v: &str| Expr::UnwrapOr(Box::new(Expr::Var(v.into())), Box::new(u8_lit(0)));
        let mut p = entry(vec![
            Stmt::Let("o".into(), opt.clone(), Expr::Wrap(Box::new(Expr::Var("p".into())))),
            Stmt::Let("x".into(), Ty::Int(IntTy::U8), bin(BinOp::Div, u8_lit(7), unwrap_or("o"))),
            Stmt::Let("n".into(), opt, Expr::NoneLit),
            Stmt::Let("y".into(), Ty::Int(IntTy::U8), bin(BinOp::Div, u8_lit(7), unwrap_or("n"))),
            Stmt::Return(vec![Expr::Var("x".into())]),
        ]);
        make_safe(&mut p);
        assert_eq!(op_of(&p, 1), BinOp::Div);
        assert_eq!(op_of(&p, 3), BinOp::SafeDiv);
    }

    #[test]
    fn constant_overflow_is_rewritten() {
        // `200u8 + 100u8` would be a compile-time error.
        let mut p = entry(vec![
            Stmt::Let("x".into(), Ty::Int(IntTy::U8), bin(BinOp::Add, u8_lit(200), u8_lit(100))),
            Stmt::Return(vec![Expr::Var("x".into())]),
        ]);
        let s = make_safe(&mut p);
        assert_eq!(op_of(&p, 0), BinOp::AddW);
        assert!(s.repairs >= 1);
    }

    #[test]
    fn runtime_overflow_is_kept() {
        // `p + 100u8` may halt, but only at run time.
        let mut p = entry(vec![
            Stmt::Let("x".into(), Ty::Int(IntTy::U8), bin(BinOp::Add, Expr::Var("p".into()), u8_lit(100))),
            Stmt::Return(vec![Expr::Var("x".into())]),
        ]);
        make_safe(&mut p);
        assert_eq!(op_of(&p, 0), BinOp::Add);
    }

    #[test]
    fn folded_operand_is_seen_through() {
        // `p * 0u8` folds to 0 in SsaConstPropagation, so `7u8 / (p * 0u8)` divides by zero at
        // compile time.
        let zero = bin(BinOp::Mul, Expr::Var("p".into()), u8_lit(0));
        let mut p = entry(vec![
            Stmt::Let("x".into(), Ty::Int(IntTy::U8), bin(BinOp::Div, u8_lit(7), zero)),
            Stmt::Return(vec![Expr::Var("x".into())]),
        ]);
        make_safe(&mut p);
        assert_eq!(op_of(&p, 0), BinOp::SafeDiv);
    }

    #[test]
    fn unrolled_loop_variable_is_constant() {
        // `for k in 0..3 { x = 255u8 + k; }`: k = 1 overflows after unrolling.
        let body = vec![Stmt::Assign(
            Place { var: "x".into(), path: vec![] },
            None,
            bin(BinOp::Add, u8_lit(255), Expr::Var("k".into())),
        )];
        let mut p = entry(vec![
            Stmt::Let("x".into(), Ty::Int(IntTy::U8), u8_lit(0)),
            Stmt::For { var: "k".into(), ty: IntTy::U8, lo: 0, hi: Bound::N(3), body },
            Stmt::Return(vec![Expr::Var("x".into())]),
        ]);
        make_safe(&mut p);
        let Stmt::For { body, .. } = &p.entries[0].body[1] else { panic!() };
        assert!(matches!(&body[0], Stmt::Assign(_, _, Expr::Bin(BinOp::AddW, ..))));
    }

    #[test]
    fn unknown_constant_may_absorb() {
        // If `c` is a constant the model cannot evaluate, `c * p` may fold to `0` (when c = 0),
        // so the product must count as constant, or a later `x / (c * p)` is left unrewritten.
        let u8t = Ty::Int(IntTy::U8);
        for op in [BinOp::Mul, BinOp::MulW, BinOp::BitAnd] {
            assert_eq!(algebraic(op, &u8t, &Abs::Const, &Abs::Dyn(0)), Some(Abs::Const), "{op:?}");
            assert_eq!(algebraic(op, &u8t, &Abs::Dyn(0), &Abs::Const), Some(Abs::Const), "{op:?}");
        }
        for op in [BinOp::And, BinOp::Or, BinOp::BitAnd, BinOp::BitOr] {
            assert_eq!(algebraic(op, &Ty::Bool, &Abs::Dyn(0), &Abs::Const), Some(Abs::Const), "{op:?}");
        }
        // No absorbing element: stays dynamic.
        assert_eq!(algebraic(BinOp::AddW, &u8t, &Abs::Const, &Abs::Dyn(0)), None);
        assert_eq!(algebraic(BinOp::BitOr, &u8t, &Abs::Const, &Abs::Dyn(0)), None);
    }

    #[test]
    fn return_behind_unknown_constant_guard_counts_as_constant() {
        // fn h(q: u8) -> u8 {
        //     if BIG * 3field < 5field { return 0u8; }   // constant guard the model cannot evaluate
        //     if q == 1u8 { return 1u8; }                  // runtime guard
        //     return 84u8;
        // }
        // The compiler may fold the first guard to true, so `h(p)` may be the constant 0, and
        // `4u8 % h(p)` must be rewritten.
        let field = |l: FieldLit| Expr::Lit(Lit::Field(l));
        let big = FieldLit::from_limbs([1, 2, 3, 4]);
        let guard = Expr::Bin(
            BinOp::Lt,
            Style::Infix,
            Ty::Field,
            Box::new(Expr::Bin(BinOp::Mul, Style::Infix, Ty::Field, Box::new(field(big)), Box::new(field(FieldLit::Small(3))))),
            Box::new(field(FieldLit::Small(5))),
        );
        let q_is_1 = Expr::Bin(BinOp::Eq, Style::Infix, Ty::Int(IntTy::U8), Box::new(Expr::Var("q".into())), Box::new(u8_lit(1)));
        let helper = Func {
            kind: FnKind::Regular,
            name: "h0".into(),
            is_entry: false,
            generic: false, cparam: None,
            params: vec![Param { name: "q".into(), ty: Ty::Int(IntTy::U8), mode: Mode::None }],
            rets: vec![(Ty::Int(IntTy::U8), Mode::None)],
            body: vec![
                Stmt::If(guard, vec![Stmt::Return(vec![u8_lit(0)])], None),
                Stmt::If(q_is_1, vec![Stmt::Return(vec![u8_lit(1)])], None),
                Stmt::Return(vec![u8_lit(84)]),
            ],
            final_block: None,
        };
        let call = Expr::Call(0, None, vec![Expr::Var("p".into())]);
        let mut p = entry(vec![
            Stmt::Let("x".into(), Ty::Int(IntTy::U8), bin(BinOp::Rem, u8_lit(4), call)),
            Stmt::Return(vec![Expr::Var("x".into())]),
        ]);
        p.helpers.push(helper);
        make_safe(&mut p);
        assert_eq!(op_of(&p, 0), BinOp::SafeRem);
    }

    #[test]
    fn statements_after_an_unconditional_return_do_not_count() {
        // let v: u8 = 0u8;
        // if true { if true { return 1u8; } v = 5u8; }   // `v = 5u8` is dropped by the compiler
        // let x: u8 = 7u8 / v;                            // so this is `7u8 / 0u8`
        let t = || Expr::Lit(Lit::Bool(true));
        let mut p = entry(vec![
            Stmt::Let("v".into(), Ty::Int(IntTy::U8), u8_lit(0)),
            Stmt::If(
                t(),
                vec![
                    Stmt::If(t(), vec![Stmt::Return(vec![u8_lit(1)])], None),
                    Stmt::Assign(Place { var: "v".into(), path: vec![] }, None, u8_lit(5)),
                ],
                None,
            ),
            Stmt::Let("x".into(), Ty::Int(IntTy::U8), bin(BinOp::Div, u8_lit(7), Expr::Var("v".into()))),
            Stmt::Return(vec![Expr::Var("x".into())]),
        ]);
        make_safe(&mut p);
        assert_eq!(op_of(&p, 2), BinOp::SafeDiv);
    }

    #[test]
    fn element_write_into_a_runtime_aggregate_lands() {
        // A runtime array (e.g. a field of an external call's result) whose element is then
        // overwritten with a constant: reading that element must give the constant.
        let mut it = Interp {
            structs: &[],
            storage: &[],
            imports: &[],
            mappings: &[],
            views: vec![],
            helpers: vec![],
            called: vec![],
            globals: Env::new(),
            next_id: 100,
            changed: false,
            repairs: 0,
            var_tys: BTreeMap::new(),
            expanded: BTreeMap::new(),
        };
        let mut env = Env::new();
        let ty = Ty::Array(Box::new(Ty::Bool), Len::N(2));
        it.bind(&mut env, "a", &ty, Abs::Dyn(7), None);
        write_path(env.get_mut("a").unwrap(), &[PathStep::Index(Some(0))], Abs::Known(Lit::Bool(true)));
        assert_eq!(read_path(env.get("a"), &[PathStep::Index(Some(0))]), Abs::Known(Lit::Bool(true)));
        assert!(read_path(env.get("a"), &[PathStep::Index(Some(1))]).has_dyn());
        // Copies of the same runtime value split into the same parts.
        it.bind(&mut env, "b", &ty, Abs::Dyn(7), None);
        it.bind(&mut env, "c", &ty, Abs::Dyn(7), None);
        assert_eq!(env["b"], env["c"]);
    }

    #[test]
    fn comparison_with_an_unknown_constant_may_be_a_self_comparison() {
        // `p == (k ? p - 1 : p)` with `k` a constant the model cannot evaluate: the compiler may
        // fold the ternary to `p`, and then `p == p` to `true`.
        let u8t = Ty::Int(IntTy::U8);
        for op in [BinOp::Eq, BinOp::Neq] {
            assert_eq!(algebraic(op, &u8t, &Abs::Dyn(0), &Abs::Const), Some(Abs::Const), "{op:?}");
            assert_eq!(algebraic(op, &u8t, &Abs::Const, &Abs::Dyn(0)), Some(Abs::Const), "{op:?}");
        }
    }

    #[test]
    fn lossy_constant_cast_is_replaced() {
        let cast = Expr::Cast(Box::new(Expr::Lit(Lit::Int(IntTy::U16, Int::new(false, 300)))), Ty::Int(IntTy::U16), Ty::Int(IntTy::U8));
        let mut p = entry(vec![Stmt::Let("x".into(), Ty::Int(IntTy::U8), cast), Stmt::Return(vec![Expr::Var("x".into())])]);
        make_safe(&mut p);
        assert!(matches!(&p.entries[0].body[0], Stmt::Let(_, _, Expr::Lit(_))));
    }
}
