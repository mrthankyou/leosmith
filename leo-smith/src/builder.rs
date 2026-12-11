//! Random, type-directed program generation.
//!
//! Every expression is generated *for* a target type, so programs are well-typed by
//! construction. Each operation that can halt (checked arithmetic, division, shifts, `pow`,
//! lossy casts, `inv`, `square_root`, `mapping.get`, ...) is emitted in its halting form with
//! probability `Config::raw_prob`, otherwise in a total form. The safety pass (`safety.rs`)
//! later turns halting operations whose operands are compile-time constants into total ones,
//! because the compiler rejects programs in which a constant operation provably halts.

use crate::{Config, ast::*, int::Int, rng::Rng};

#[derive(Clone)]
struct Var {
    name: String,
    ty: Ty,
    mutable: bool,
    /// Number of enclosing `if`s at the declaration.
    level: u32,
    /// A `const` (global or local): usable in `const` initializers.
    konst: bool,
}

#[derive(Clone)]
struct LoopVar {
    name: String,
    ty: IntTy,
    hi: Bound,
}

#[derive(Default)]
struct Ctx {
    scopes: Vec<Vec<Var>>,
    loops: Vec<LoopVar>,
    /// May `return` early inside branches.
    allow_return: bool,
    rets: Vec<Ty>,
    in_final: bool,
    /// Helpers `0..helper_limit` may be called.
    helper_limit: usize,
    /// Product of the iteration counts of the enclosing loops.
    loop_mult: u32,
    /// Number of enclosing `if`s.
    cond_level: u32,
    /// `set`/`remove` commands emitted in this `final { }` block (after unrolling).
    writes: u32,
    /// In a helper body (which may be inlined into a `final { }` block).
    in_helper: bool,
    /// In a `const` initializer: constants only.
    in_const: bool,
    /// In the body of an entry function (outside its `final { }` block): records allowed.
    in_entry: bool,
    /// The entry has a `final { }` block, which can run `Final`s from external calls.
    can_run_finals: bool,
    /// `Final`s from external calls, run at the start of the `final { }` block.
    finals: Vec<String>,
    /// Records already passed to an external call (each can be spent once).
    consumed: Vec<String>,
    /// An early `return` was generated: later external calls would depend on its condition.
    returned_early: bool,
    ext_calls: u32,
    /// `final fn`s below this index of `Program::helpers` may be called (in a `final { }` block
    /// or a `final fn`; 0 elsewhere).
    final_limit: usize,
    /// In a `view fn` (with `in_final`: on-chain reads, but no writes and no `std::prog`).
    in_view: bool,
    /// `if`s in this on-chain block (after unrolling and inlining `final fn`s).
    branches: u32,
    /// View calls in this on-chain block (after unrolling and inlining `final fn`s).
    calls: u32,
    /// In the arguments of a `std::` call (they do not nest).
    in_std: bool,
    /// What the next `expr` call may assume about its type (set by the caller, reset by `expr`).
    expect: Expect,
    /// The same, for the expression being generated.
    cur: Expect,
}

/// Whether an expression's type is known from its context, so that a literal in it may be
/// written without a suffix (`let x: u8 = 3;`).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
enum Expect {
    /// No: the expression's type must be evident from the expression itself.
    #[default]
    No,
    /// Yes: an expected type flows into it (an annotated `let`, an argument, a field, ...).
    Yes,
    /// Only from a sibling operand (`x + 3`): a bare literal may omit its suffix, but nothing
    /// below it can.
    Sibling,
}

/// A secp256k1 ECDSA signature (low-s) of the digest `[1u8; 32]` by the private key 1, whose
/// public key is the generator: `SECP_PUB` below.
const SECP_SIG: [u8; 65] = [
    92, 189, 240, 100, 110, 93, 180, 234, 163, 152, 243, 101, 242, 234, 122, 14, 61, 65, 155, 126, 3, 48, 227, 156,
    233, 43, 221, 237, 202, 196, 249, 188, 86, 136, 253, 233, 235, 86, 172, 70, 60, 21, 254, 87, 217, 179, 237, 1,
    208, 132, 158, 157, 50, 174, 41, 222, 124, 212, 205, 37, 198, 80, 91, 9, 0,
];

/// The compressed secp256k1 generator (a valid verifying key).
const SECP_PUB: [u8; 33] = [
    2, 121, 190, 102, 126, 249, 220, 187, 172, 85, 160, 98, 149, 206, 135, 11, 7, 2, 155, 252, 219, 45, 206, 40, 217,
    89, 242, 129, 91, 22, 248, 23, 152,
];

/// snarkVM's limit on `set`/`remove` commands per finalize block (`N::LATEST_MAX_WRITES`).
const MAX_WRITES: u32 = 32;

/// `if`s per on-chain block: each emits two branch positions, and snarkVM allows 255.
const MAX_BRANCHES: u32 = 100;

/// snarkVM's limit on `call` commands (view calls) per finalize block (`N::MAX_CALLS`).
const MAX_CALLS: u32 = 32;

impl Ctx {
    fn vars(&self) -> impl Iterator<Item = &Var> {
        self.scopes.iter().flatten()
    }
}

pub struct Gen<'a> {
    pub rng: &'a mut Rng,
    pub cfg: &'a Config,
    pub prog: Program,
    /// The program is imported by another: its entries may take records as inputs (the importer
    /// passes back the records it outputs).
    pub record_inputs: bool,
    /// Give the program a library of this name.
    pub library: Option<String>,
    /// Have the program implement an interface (for its importer's dynamic calls).
    pub interface: bool,
    /// Generating the library's items.
    in_library: bool,
    next_name: u32,
    /// The parameters being generated may have a generic struct's type (helpers and entries).
    inst_params: bool,
}

impl<'a> Gen<'a> {
    pub fn new(rng: &'a mut Rng, cfg: &'a Config, name: String) -> Self {
        Gen {
            rng,
            cfg,
            prog: Program {
                name,
                consts: vec![],
                structs: vec![],
                helpers: vec![],
                mappings: vec![],
                storage: vec![],
                entries: vec![],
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
            },
            record_inputs: false,
            library: None,
            interface: false,
            in_library: false,
            next_name: 0,
            inst_params: false,
        }
    }

    fn fresh(&mut self, prefix: &str) -> String {
        self.next_name += 1;
        format!("{prefix}{}", self.next_name)
    }

    /// The scope every function starts with: the global constants.
    fn base_scope(&self) -> Vec<Var> {
        self.prog
            .consts
            .iter()
            .map(|(name, ty, _)| Var { name: name.clone(), ty: ty.clone(), mutable: false, level: 0, konst: true })
            .collect()
    }

    /// A context for a `const` initializer: the constants visible from `ctx` and nothing else.
    fn const_ctx(&self, ctx: &Ctx) -> Ctx {
        let consts = ctx.vars().filter(|v| v.konst).cloned().collect();
        Ctx { scopes: vec![consts], in_const: true, loop_mult: 1, ..Default::default() }
    }

    /// A type for a constant.
    fn const_ty(&mut self) -> Ty {
        if self.cfg.on("address") && self.rng.chance(0.1) {
            Ty::Address
        } else if self.cfg.on("group_scalar") && self.rng.chance(0.1) {
            if self.rng.chance(0.5) { Ty::Group } else { Ty::Scalar }
        } else {
            self.rand_scalar_ty()
        }
    }

    /// `const NAME: T = e;` with an initializer built from literals and the visible constants.
    fn const_decl(&mut self, ctx: &Ctx, prefix: &str) -> (String, Ty, Expr) {
        let ty = self.const_ty();
        let name = self.fresh(prefix);
        let mut cctx = self.const_ctx(ctx);
        let e = self.texpr(&mut cctx, &ty, 2);
        (name, ty, e)
    }

    // -----------------------------------------------------------------------
    // Program
    // -----------------------------------------------------------------------

    /// Optional types may appear in signatures and struct fields.
    fn signature_opts(&self) -> bool {
        self.cfg.on("optionals")
    }

    fn struct_fields(&mut self) -> Vec<(String, Ty)> {
        let n_fields = self.rng.range(1, 4);
        let opt_fields = self.signature_opts() && self.cfg.on("optional_fields");
        (0..n_fields)
            .map(|f| {
                let t = if opt_fields && self.rng.chance(0.2) { self.opt_ty() } else { self.rand_ty(1) };
                (format!("f{f}"), t)
            })
            .collect()
    }

    /// An exported interface `I0` of some of the program's entries, mappings and storage
    /// (those with types an importer can name), which the program implements.
    fn export_interface(&mut self) {
        fn nameable(t: &Ty) -> bool {
            match t {
                Ty::Array(e, Len::N(_)) => nameable(e),
                Ty::Struct(_) | Ty::Optional(_) | Ty::Final | Ty::Array(_, Len::Param) => false,
                _ => true,
            }
        }
        // The program's own records may be in the signatures too (`record R;`), with
        // `dyn_records`.
        let structs = &self.prog.structs;
        let own_record = |t: &Ty| matches!(t, Ty::Struct(i) if structs[*i].is_record && structs[*i].external.is_none());
        let with_records = self.cfg.on("dyn_records");
        let ok = |t: &Ty| nameable(t) || (with_records && own_record(t));
        let fns: Vec<IfaceFn> = self
            .prog
            .entries
            .iter()
            .filter(|f| f.params.iter().all(|p| ok(&p.ty)) && f.rets.iter().all(|(t, _)| ok(t)))
            .map(|f| IfaceFn { name: f.name.clone(), params: f.params.clone(), rets: f.rets.clone(), is_final: f.final_block.is_some() })
            .collect();
        let mut records: Vec<String> = Vec::new();
        for f in &fns {
            for t in f.params.iter().map(|p| &p.ty).chain(f.rets.iter().map(|(t, _)| t)) {
                if let Ty::Struct(i) = t
                    && !records.contains(&structs[*i].name)
                {
                    records.push(structs[*i].name.clone());
                }
            }
        }
        let mut mappings = Vec::new();
        for m in self.prog.mappings.iter().filter(|m| m.external.is_none() && nameable(&m.key) && nameable(&m.value)) {
            if self.rng.chance(0.7) {
                mappings.push((m.name.clone(), m.key.clone(), m.value.clone()));
            }
        }
        let mut storage = Vec::new();
        for s in self.prog.storage.iter().filter(|s| s.external.is_none() && nameable(&s.ty)) {
            if self.rng.chance(0.7) {
                storage.push((s.name.clone(), s.ty.clone(), s.vector));
            }
        }
        if fns.is_empty() && mappings.is_empty() && storage.is_empty() {
            return;
        }
        self.prog.interfaces.push(Interface { name: "I0".into(), export: true, fns, mappings, records, storage });
        self.prog.implements.push("I0".into());
    }

    /// The library's items come first, so that they only refer to each other.
    fn library_items(&mut self, lib: &str) {
        self.in_library = true;
        let q = |n: &str| format!("{lib}::{n}");
        if self.cfg.on("consts") {
            for _ in 0..self.rng.range(0, 2) {
                let ctx = Ctx { scopes: vec![self.base_scope()], ..Default::default() };
                let (name, ty, e) = self.const_decl(&ctx, "LG");
                self.prog.consts.push((q(&name), ty, e));
            }
        }
        for i in 0..self.rng.range(0, 2) {
            let fields = self.struct_fields();
            self.prog.structs.push(StructDef { name: q(&format!("LS{i}")), fields, is_record: false, external: None, generic: Generic::No });
        }
        for _ in 0..self.rng.range(1, 3) {
            let i = self.prog.helpers.len();
            let mut f = if self.rng.chance(self.cfg.generic_prob) { self.generic_helper(i) } else { self.helper(i) };
            f.name = q(&format!("l{}", f.name));
            self.prog.helpers.push(f);
        }
        self.in_library = false;
    }

    pub fn program(mut self) -> Program {
        if let Some(lib) = self.library.clone() {
            self.prog.library = Some(lib.clone());
            self.library_items(&lib);
        }
        let n_structs = self.rng.range(0, self.cfg.max_structs as u32);
        for i in 0..n_structs {
            let fields = self.struct_fields();
            self.prog.structs.push(StructDef { name: format!("S{i}"), fields, is_record: false, external: None, generic: Generic::No });
        }
        if self.cfg.on("generic_structs") && self.rng.chance(0.5) {
            for t in 0..self.rng.range(1, 3) as usize {
                self.generic_struct(t);
            }
        }
        // An imported program usually has records, for the importer to pass back.
        if self.cfg.on("records") && self.rng.chance(if self.record_inputs { 0.9 } else { 0.4 }) {
            for i in 0..self.rng.range(1, 3) {
                let mut fields = vec![("owner".to_string(), Ty::Address)];
                for f in 0..self.rng.range(1, 4) {
                    fields.push((format!("f{f}"), self.rand_ty(1)));
                }
                self.prog.structs.push(StructDef { name: format!("R{i}"), fields, is_record: true, external: None, generic: Generic::No });
            }
        }

        if self.cfg.on("consts") {
            for _ in 0..self.rng.range(0, 3) {
                let ctx = Ctx { scopes: vec![self.base_scope()], ..Default::default() };
                let decl = self.const_decl(&ctx, "G");
                self.prog.consts.push(decl);
            }
        }

        if self.cfg.onchain && self.rng.chance(self.cfg.mapping_prob) {
            for i in 0..self.rng.range(1, 2) {
                let key = self.rand_mapping_key();
                let value = self.rand_ty(1);
                self.prog.mappings.push(Mapping { name: format!("m{i}"), key, value, external: None });
            }
        }
        // A `@checksum` constructor, governed by a `[u8; 32]` mapping: an imported program's, or
        // one of this program's own (`ck`, which `final { }` blocks write checksums into).
        let mut checksum_ctor = None;
        if self.cfg.onchain && self.cfg.on("upgrades") && self.rng.chance(0.15) {
            let ck = ProgFn::Checksum.ty();
            let ext: Vec<usize> = (0..self.prog.mappings.len())
                .filter(|&m| self.prog.mappings[m].external.is_some() && !is_dynamic(&self.prog.mappings[m].external))
                .filter(|&m| self.prog.mappings[m].value == ck)
                .filter(|&m| matches!(self.prog.mappings[m].key, Ty::Bool | Ty::Int(_)))
                .collect();
            let m = if !ext.is_empty() && self.rng.chance(0.5) {
                *self.rng.pick(&ext)
            } else {
                self.prog.mappings.push(Mapping { name: "ck".into(), key: Ty::Bool, value: ck, external: None });
                self.prog.mappings.len() - 1
            };
            let map = &self.prog.mappings[m];
            let owner = map.external.clone().unwrap_or_else(|| self.prog.name.clone());
            let locator = format!("{owner}::{}", map.name);
            let key = map.key.clone();
            let key = self.rand_lit(&key).to_string();
            checksum_ctor = Some(Constructor::Checksum { mapping: locator, key });
        }
        if self.cfg.onchain && self.cfg.on("storage") && self.rng.chance(self.cfg.mapping_prob * 0.6) {
            for i in 0..self.rng.range(1, 4) {
                let vector = self.rng.chance(0.4);
                let ty = self.rand_ty(1);
                let name = if vector { format!("sv{i}") } else { format!("st{i}") };
                self.prog.storage.push(Storage { name, ty, vector, external: None });
            }
        }

        let n_helpers = self.rng.range(0, self.cfg.max_helpers as u32) as usize;
        for _ in 0..n_helpers {
            let i = self.prog.helpers.len();
            let f = if !self.rng.chance(self.cfg.generic_prob) {
                self.helper(i)
            } else if self.cfg.on("const_generics") && self.rng.chance(0.5) {
                self.const_generic_helper(i)
            } else {
                self.generic_helper(i)
            };
            self.prog.helpers.push(f);
        }
        // Views come before the on-chain code that may call them.
        if self.cfg.onchain && self.cfg.on("views") && self.rng.chance(0.4) {
            for i in 0..self.rng.range(1, 3) {
                let f = self.view(i as usize);
                self.prog.views.push(f);
            }
        }
        // `final fn`s come after the regular helpers (which they may call) in `helpers`.
        if self.cfg.onchain && self.cfg.on("final_fns") && self.rng.chance(0.5) {
            for i in 0..self.rng.range(1, 3) {
                let f = self.final_fn(i as usize);
                self.prog.helpers.push(f);
            }
        }

        let n_entries = self.rng.range(1, self.cfg.max_entries as u32) as usize;
        for i in 0..n_entries {
            let f = self.entry(i);
            self.prog.entries.push(f);
        }
        if self.interface {
            self.export_interface();
        }
        // `@no_inline` (a separate AVM function where possible) and the no-op `@inline`. Not on
        // generic helpers (rejected) or library functions (printed elsewhere).
        if self.cfg.on("no_inline") {
            for f in &self.prog.helpers {
                // Not on `final fn`s (rejected).
                if f.generic || f.name.contains("::") || f.kind != FnKind::Regular {
                    continue;
                }
                if self.rng.chance(0.3) {
                    self.prog.annotations.insert(f.name.clone(), "@no_inline");
                } else if self.rng.chance(0.05) {
                    self.prog.annotations.insert(f.name.clone(), "@inline");
                }
            }
        }

        self.place_modules();
        if let Some(c) = checksum_ctor {
            self.prog.constructor = c;
        } else if self.cfg.on("upgrades") {
            self.prog.constructor = match self.rng.weighted(&[5, 2, 3]) {
                0 => Constructor::NoUpgrade,
                // The admin must be the deployer (the test key's address).
                1 => Constructor::Admin(DEPLOYER),
                _ => self.custom_constructor(),
            };
        }
        self.prog
    }

    /// Moves some of the program's consts, structs and helpers into module files (`m0.leo`,
    /// `m1.leo`, `m0/sub.leo`), from where the rest of the program names them by path
    /// (`m0::f`, `smith_x.aleo::m1::S`). Only the printer sees the difference.
    fn place_modules(&mut self) {
        if !self.cfg.on("modules") || !self.rng.chance(0.3) {
            return;
        }
        let mut modules = vec!["m0".to_string()];
        if self.rng.chance(0.5) {
            modules.push("m1".into());
        }
        if self.rng.chance(0.4) {
            modules.push("m0::sub".into());
        }
        // Library items stay in the library: their names are qualified with it.
        let lib = |name: &str| name.contains("::");
        let mut items: Vec<Item> = Vec::new();
        items.extend((0..self.prog.consts.len()).filter(|&i| !lib(&self.prog.consts[i].0)).map(Item::Const));
        items.extend(
            (0..self.prog.structs.len())
                .filter(|&i| {
                    let s = &self.prog.structs[i];
                    !s.is_record
                        && s.external.is_none()
                        && !lib(&s.name)
                        && !matches!(s.generic, Generic::Inst(..))
                })
                .map(Item::Struct),
        );
        // A module's `final fn` names the program's mappings by path. It does not write storage
        // (a module cannot assign a program's storage).
        items.extend(
            (0..self.prog.helpers.len())
                .filter(|&i| {
                    let f = &self.prog.helpers[i];
                    !lib(&f.name)
                        && match f.kind {
                            FnKind::Regular => true,
                            FnKind::Final { .. } => !uses_storage(&f.body),
                            FnKind::View => false,
                        }
                })
                .map(Item::Helper),
        );
        for item in items {
            if self.rng.chance(0.5) {
                let m = self.rng.below(modules.len());
                self.prog.placed.insert(item, m);
            }
        }
        if !self.prog.placed.is_empty() {
            self.prog.modules = modules;
        }
    }

    /// `@custom constructor() { if edition() == 0u16 { <initial writes> return; } assert_eq(...); }`:
    /// at deployment (edition 0) it writes some initial mapping entries and storage; an upgrade
    /// must come from a fixed owner.
    fn custom_constructor(&mut self) -> Constructor {
        let mut ctx = Ctx { scopes: vec![self.base_scope()], in_const: true, loop_mult: 1, ..Default::default() };
        let mut init = Vec::new();
        let (maps, storage) = (self.own_maps(), self.own_storage());
        for _ in 0..self.rng.range(0, 4) {
            if !maps.is_empty() && (storage.is_empty() || self.rng.chance(0.5)) {
                let m = *self.rng.pick(&maps);
                let (k, v) = (self.prog.mappings[m].key.clone(), self.prog.mappings[m].value.clone());
                init.push(Stmt::MapSet(m, self.leaf(&mut ctx, &k), self.leaf(&mut ctx, &v)));
            } else if !storage.is_empty() {
                let s = *self.rng.pick(&storage);
                let ty = self.prog.storage[s].ty.clone();
                let e = self.leaf(&mut ctx, &ty);
                init.push(Stmt::Storage(if self.prog.storage[s].vector { StorageOp::Push(s, e) } else { StorageOp::Assign(s, e) }));
            }
        }
        init.push(Stmt::Return(vec![]));
        let edition = Expr::Bin(
            BinOp::Eq,
            Style::Infix,
            Ty::Int(IntTy::U16),
            Box::new(Expr::Ctx(CtxFn::Edition)),
            Box::new(Expr::Lit(Lit::Int(IntTy::U16, Int::ZERO))),
        );
        let owner = Expr::Lit(Lit::Address(self.rng.below(ADDRESSES.len()) as u8));
        Constructor::Custom(vec![Stmt::If(edition, init, None), Stmt::AssertEq(Expr::Ctx(CtxFn::ProgramOwner), owner)])
    }

    /// `std::prog::f::[p]()` may be used here: on-chain code outside views.
    fn prog_queries_ok(&self, ctx: &Ctx) -> bool {
        ctx.in_final && !ctx.in_view && !ctx.in_const
    }

    /// This program's name and those of the programs it imports.
    fn program_names(&self) -> Vec<String> {
        std::iter::once(self.prog.name.clone()).chain(self.prog.imports.iter().map(|i| i.name.clone())).collect()
    }

    /// Plain structs (not records): usable anywhere a type is.
    fn plain_structs(&self) -> Vec<usize> {
        (0..self.prog.structs.len())
            .filter(|&i| !self.prog.structs[i].is_record && self.prog.structs[i].generic == Generic::No)
            .collect()
    }

    /// Instantiations `W::[n]` of generic structs. They are not among the types `rand_ty`
    /// picks: they are the types of `let`s, helper and entry parameters, and helper results.
    fn insts(&self) -> Vec<usize> {
        (0..self.prog.structs.len()).filter(|&i| matches!(self.prog.structs[i].generic, Generic::Inst(..))).collect()
    }

    fn is_inst(&self, t: &Ty) -> bool {
        matches!(t, Ty::Struct(i) if matches!(self.prog.structs[*i].generic, Generic::Inst(..)))
    }

    /// A generic struct template `W{t}::[N: u32]` (an `[T; N]` field and others), and one to
    /// three instantiations.
    fn generic_struct(&mut self, t: usize) {
        fn subst(t: &Ty, n: u32) -> Ty {
            match t {
                Ty::Array(e, Len::Param) => Ty::Array(Box::new(subst(e, n)), Len::N(n)),
                Ty::Array(e, l) => Ty::Array(Box::new(subst(e, n)), *l),
                t => t.clone(),
            }
        }
        let elem = self.rand_scalar_ty();
        let mut fields = vec![Ty::Array(Box::new(elem), Len::Param)];
        if self.rng.chance(0.4) {
            fields.push(Ty::Array(Box::new(Ty::Array(Box::new(Ty::Bool), Len::Param)), Len::N(2)));
        }
        for _ in 0..self.rng.range(0, 3) {
            fields.push(self.rand_ty(0));
        }
        for i in (1..fields.len()).rev() {
            fields.swap(i, self.rng.below(i + 1));
        }
        let fields: Vec<(String, Ty)> = fields.into_iter().enumerate().map(|(i, t)| (format!("f{i}"), t)).collect();
        let name = format!("W{t}");
        let ti = self.prog.structs.len();
        self.prog.structs.push(StructDef {
            name: name.clone(),
            fields: fields.clone(),
            is_record: false,
            external: None,
            generic: Generic::Template,
        });
        let mut ns: Vec<u32> = (1..=4).collect();
        for i in (1..ns.len()).rev() {
            ns.swap(i, self.rng.below(i + 1));
        }
        for &n in ns.iter().take(self.rng.range(1, 4) as usize) {
            let fields = fields.iter().map(|(f, t)| (f.clone(), subst(t, n))).collect();
            self.prog.structs.push(StructDef { name: name.clone(), fields, is_record: false, external: None, generic: Generic::Inst(ti, n) });
        }
    }

    /// The type is or contains an optional (through arrays and struct fields). Such types are
    /// only used where optionals are allowed: not in entry inputs or outputs, mappings,
    /// storage, records or constants.
    fn holds_opt(&self, t: &Ty) -> bool {
        match t {
            Ty::Optional(_) => true,
            Ty::Array(e, _) => self.holds_opt(e),
            Ty::Struct(i) => self.prog.structs[*i].fields.iter().any(|(_, f)| self.holds_opt(f)),
            _ => false,
        }
    }

    /// Plain structs with an optional field (at any depth).
    fn opt_structs(&self) -> Vec<usize> {
        self.plain_structs().into_iter().filter(|&i| self.holds_opt(&Ty::Struct(i))).collect()
    }

    /// The program's own records.
    fn records(&self) -> Vec<usize> {
        (0..self.prog.structs.len()).filter(|&i| self.prog.structs[i].is_record && self.prog.structs[i].external.is_none()).collect()
    }

    /// The program's own mappings (imported ones are read-only).
    fn own_maps(&self) -> Vec<usize> {
        (0..self.prog.mappings.len()).filter(|&i| self.prog.mappings[i].external.is_none()).collect()
    }

    fn own_storage(&self) -> Vec<usize> {
        (0..self.prog.storage.len()).filter(|&i| self.prog.storage[i].external.is_none()).collect()
    }

    /// Makes `dep` importable: its records, mappings, storage and entries whose types this
    /// program can name (scalars, arrays of them, and `dep`'s records) are added, marked
    /// external. Must be called before `program`.
    pub fn import(&mut self, dep: &Program) {
        fn portable(t: &Ty) -> bool {
            match t {
                Ty::Array(e, Len::N(_)) => portable(e),
                Ty::Struct(_) | Ty::Optional(_) | Ty::Final | Ty::Array(_, Len::Param) => false,
                _ => true,
            }
        }
        let ext = dep.name.clone();
        let mut records = std::collections::BTreeMap::new();
        for (i, s) in dep.structs.iter().enumerate().filter(|(_, s)| s.is_record && s.external.is_none()) {
            records.insert(i, self.prog.structs.len());
            let fields = s.fields.iter().filter(|(_, t)| portable(t)).cloned().collect();
            self.prog.structs.push(StructDef { name: s.name.clone(), fields, is_record: true, external: Some(ext.clone()), generic: Generic::No });
        }
        let tr = |t: &Ty| -> Option<Ty> {
            match t {
                Ty::Struct(i) => records.get(i).map(|&j| Ty::Struct(j)),
                t if portable(t) => Some(t.clone()),
                _ => None,
            }
        };
        let mut entries = Vec::new();
        for f in &dep.entries {
            let params: Option<Vec<Ty>> = f.params.iter().map(|p| tr(&p.ty)).collect();
            let rets: Option<Vec<Ty>> = f.rets.iter().map(|(t, _)| tr(t)).collect();
            if let (Some(params), Some(mut rets)) = (params, rets) {
                if f.final_block.is_some() {
                    rets.push(Ty::Final);
                }
                // An entry without results cannot be called as an expression.
                if !rets.is_empty() {
                    entries.push(ExtFn { name: f.name.clone(), path: None, params, rets });
                }
            }
        }
        let mut views = Vec::new();
        for f in &dep.views {
            let params: Option<Vec<Ty>> = f.params.iter().map(|p| tr(&p.ty)).collect();
            let rets: Option<Vec<Ty>> = f.rets.iter().map(|(t, _)| tr(t)).collect();
            if let (Some(params), Some(rets)) = (params, rets) {
                views.push(ExtFn { name: f.name.clone(), path: None, params, rets });
            }
        }
        for m in dep.mappings.iter().filter(|m| m.external.is_none() && portable(&m.key) && portable(&m.value)) {
            self.prog.mappings.push(Mapping { external: Some(ext.clone()), ..m.clone() });
        }
        for s in dep.storage.iter().filter(|s| s.external.is_none() && portable(&s.ty)) {
            self.prog.storage.push(Storage { external: Some(ext.clone()), ..s.clone() });
        }
        // Through the interfaces it implements: dynamic calls, and (in `final` code) dynamic reads
        // of its mappings and storage. The interface is either the exported one or a copy
        // that this program declares itself.
        let short = ext.trim_end_matches(".aleo");
        // A program's name as a field: its bytes, little-endian.
        let as_field = short.bytes().rev().fold(0u128, |n, b| (n << 8) | u128::from(b));
        for iface in dep.interfaces.iter().filter(|i| i.export && dep.implements.contains(&i.name)) {
            let prefix = if iface.records.is_empty() && self.rng.chance(0.4) {
                let local = format!("J{}", self.prog.interfaces.len());
                self.prog.interfaces.push(Interface { name: local.clone(), export: false, ..iface.clone() });
                local
            } else {
                format!("{ext}::{}", iface.name)
            };
            let mut target = || if self.rng.chance(0.6) { format!("'{short}'") } else { format!("{as_field}field") };
            for f in &iface.fns {
                let params: Option<Vec<Ty>> = f.params.iter().map(|p| tr(&p.ty)).collect();
                // A record result is a `dyn record` (of the record it really is).
                let rets: Option<Vec<Ty>> = f
                    .rets
                    .iter()
                    .map(|(t, _)| match tr(t) {
                        Some(Ty::Struct(j)) => Some(Ty::DynRecord(j)),
                        t => t,
                    })
                    .collect();
                if let (Some(params), Some(mut rets)) = (params, rets) {
                    if f.is_final {
                        rets.push(Ty::Final);
                    }
                    if !rets.is_empty() {
                        let path = Some(format!("{prefix}@({})::{}", target(), f.name));
                        entries.push(ExtFn { name: f.name.clone(), path, params, rets });
                    }
                }
            }
            for (name, key, value) in &iface.mappings {
                let external = Some(format!("{prefix}@({})", target()));
                self.prog.mappings.push(Mapping { name: name.clone(), key: key.clone(), value: value.clone(), external });
            }
            for (name, ty, vector) in &iface.storage {
                let external = Some(format!("{prefix}@({})", target()));
                self.prog.storage.push(Storage { name: name.clone(), ty: ty.clone(), vector: *vector, external });
            }
        }
        self.prog.imports.push(External { name: ext, entries, views });
    }

    // -----------------------------------------------------------------------
    // Types and literals
    // -----------------------------------------------------------------------

    pub fn rand_int_ty(&mut self) -> IntTy {
        use IntTy::*;
        const TYS: [IntTy; 10] = [U8, U16, U32, U64, U128, I8, I16, I32, I64, I128];
        TYS[self.rng.weighted(&[16, 8, 12, 7, 5, 8, 5, 6, 4, 4])]
    }

    /// A random type; `agg` limits how deeply arrays/structs nest.
    fn rand_ty(&mut self, agg: u32) -> Ty {
        let plain: Vec<usize> =
            self.plain_structs().into_iter().filter(|&i| !self.holds_opt(&Ty::Struct(i))).collect();
        let has_structs = !plain.is_empty();
        let address = if self.cfg.on("address") { 5 } else { 0 };
        let gs = if self.cfg.on("group_scalar") { 4 } else { 0 };
        let sig = if self.cfg.on("signatures") { 3 } else { 0 };
        let w = [60, 14, 8, if agg > 0 { 10 } else { 0 }, if agg > 0 && has_structs { 8 } else { 0 }, address, gs, gs, sig];
        match self.rng.weighted(&w) {
            0 => Ty::Int(self.rand_int_ty()),
            1 => Ty::Bool,
            2 => Ty::Field,
            3 => Ty::Array(Box::new(self.rand_ty(agg - 1)), Len::N(self.rng.range(1, 4))),
            4 => Ty::Struct(*self.rng.pick(&plain)),
            5 => Ty::Address,
            6 => Ty::Group,
            7 => Ty::Scalar,
            _ => Ty::Signature,
        }
    }

    /// A type for an optional local or helper parameter/return: `T?` or `[T?; N]`.
    fn opt_ty(&mut self) -> Ty {
        let os = self.opt_structs();
        if !os.is_empty() && self.rng.chance(0.3) {
            let t = Ty::Struct(*self.rng.pick(&os));
            return if self.rng.chance(0.2) { Ty::Array(Box::new(t), Len::N(self.rng.range(1, 3))) } else { t };
        }
        let t = loop {
            let t = self.rand_ty(0);
            if t.is_scalar() {
                break Ty::Optional(Box::new(t));
            }
        };
        if self.rng.chance(0.2) { Ty::Array(Box::new(t), Len::N(self.rng.range(1, 4))) } else { t }
    }

    fn rand_scalar_ty(&mut self) -> Ty {
        match self.rng.weighted(&[70, 18, 12]) {
            0 => Ty::Int(self.rand_int_ty()),
            1 => Ty::Bool,
            _ => Ty::Field,
        }
    }

    fn rand_mapping_key(&mut self) -> Ty {
        use IntTy::*;
        if self.cfg.on("aggregate_keys") && self.rng.chance(0.25) {
            // A struct or an array (of scalars or structs).
            return loop {
                let t = self.rand_ty(1);
                if !t.is_scalar() {
                    break t;
                }
            };
        }
        if self.cfg.on("address") && self.rng.chance(0.2) {
            return Ty::Address;
        }
        if self.cfg.on("group_scalar") && self.rng.chance(0.1) {
            return if self.rng.chance(0.5) { Ty::Group } else { Ty::Scalar };
        }
        match self.rng.below(6) {
            0 => Ty::Bool,
            1 => Ty::Field,
            _ => Ty::Int(*self.rng.pick(&[U8, U16, U32, U64, I32])),
        }
    }

    pub fn rand_int(&mut self, t: IntTy) -> Int {
        let bits = t.bits();
        let full = |r: &mut Rng| Int::from_bits(t, r.next_u128());
        match self.rng.weighted(&[12, 12, 20, 8, 8, 4, 6, 20, 10]) {
            0 => Int::ZERO,
            1 => Int::ONE,
            2 => Int::new(false, self.rng.range(2, 16) as u128),
            3 => Int::max(t),
            4 if t.signed() => Int::min(t),
            5 => Int::new(false, Int::max(t).mag - 1),
            6 if t.signed() => Int::new(true, 1),
            7 => full(self.rng),
            _ => Int::from_bits(t, self.rng.below(256) as u128 & if bits == 128 { u128::MAX } else { (1 << bits) - 1 }),
        }
    }

    fn rand_lit(&mut self, ty: &Ty) -> Lit {
        match ty {
            Ty::Bool => Lit::Bool(self.rng.chance(0.5)),
            Ty::Int(t) => {
                let v = self.rand_int(*t);
                assert!(v.in_range(*t), "literal {v:?} out of range for {t:?}");
                Lit::Int(*t, v)
            }
            Ty::Field => {
                let wide = if self.cfg.on("wide_fields") { 8 } else { 0 };
                Lit::Field(match self.rng.weighted(&[10, 10, 15, 5, wide]) {
                    0 => FieldLit::Small(0),
                    1 => FieldLit::Small(1),
                    2 => FieldLit::Small(self.rng.next_u64() as u128),
                    3 => FieldLit::Max,
                    _ => random_field(self.rng),
                })
            }
            Ty::Address => Lit::Address(self.rng.below(ADDRESSES.len()) as u8),
            Ty::Group => Lit::Group(if self.rng.chance(0.5) { GroupLit::Zero } else { GroupLit::Gen }),
            Ty::Scalar => Lit::Scalar(match self.rng.weighted(&[10, 10, 20, 10]) {
                0 => 0,
                1 => 1,
                2 => self.rng.range(2, 1000) as u128,
                _ => self.rng.next_u128(),
            }),
            Ty::Signature => Lit::Signature(self.rng.below(SIGNATURES.len()) as u8),
            _ => unreachable!("not a scalar"),
        }
    }

    // -----------------------------------------------------------------------
    // Places
    // -----------------------------------------------------------------------

    /// Index expressions that are always in bounds for an array of length `len`:
    /// a literal, or an enclosing (unsigned) loop variable whose range fits.
    fn indices(&mut self, ctx: &Ctx, len: Len) -> Vec<Expr> {
        let mut out = Vec::new();
        if let Len::N(n) = len {
            out.push(Expr::Lit(Lit::Int(IntTy::U32, Int::new(false, self.rng.below(n as usize) as u128))));
        }
        for lv in &ctx.loops {
            let fits = match (lv.hi, len) {
                (Bound::N(h), Len::N(n)) => h <= n as i32,
                (Bound::Param, Len::Param) => true,
                _ => false,
            };
            if fits && !lv.ty.signed() && lv.ty.bits() <= 32 {
                out.push(Expr::Var(lv.name.clone()));
            }
        }
        out
    }

    /// All readable sub-places of `base` (of type `ty`), with their types.
    fn sub_places(&mut self, ctx: &Ctx, base: Expr, ty: &Ty, depth: u32, out: &mut Vec<(Expr, Ty)>) {
        out.push((base.clone(), ty.clone()));
        if depth == 0 {
            return;
        }
        match ty {
            Ty::Array(elem, len) => {
                for idx in self.indices(ctx, *len) {
                    self.sub_places(ctx, Expr::Index(Box::new(base.clone()), Box::new(idx)), elem, depth - 1, out);
                }
            }
            Ty::Struct(si) => {
                for (f, fty) in self.prog.structs[*si].fields.clone() {
                    self.sub_places(ctx, Expr::Member(Box::new(base.clone()), f), &fty, depth - 1, out);
                }
            }
            _ => {}
        }
    }

    fn all_places(&mut self, ctx: &Ctx, mutable_only: bool) -> Vec<(Expr, Ty)> {
        // In a `final { }` block, a variable may only be assigned at the `if` depth where it
        // was declared ("cannot reassign from a conditional scope to an outer scope").
        let writable = |v: &Var| v.mutable && (!ctx.in_final || v.level == ctx.cond_level);
        let roots: Vec<(String, Ty)> =
            ctx.vars().filter(|v| !mutable_only || writable(v)).map(|v| (v.name.clone(), v.ty.clone())).collect();
        let mut out = Vec::new();
        for (name, ty) in roots {
            self.sub_places(ctx, Expr::Var(name), &ty, 3, &mut out);
        }
        // Whole generic arrays (`[T; N]`) cannot be used as values, and a `dyn record` is only
        // read (`dyn_record_stmt`) or passed to a dynamic call.
        out.retain(|(_, t)| !matches!(t, Ty::Array(_, Len::Param) | Ty::DynRecord(_)));
        // A record's owner is only set by its literal (see `field_init`).
        if mutable_only {
            out.retain(|(e, _)| !matches!(e, Expr::Member(_, f) if f == "owner"));
        }
        out
    }

    fn places_of(&mut self, ctx: &Ctx, ty: &Ty) -> Vec<Expr> {
        self.all_places(ctx, false).into_iter().filter(|(_, t)| t == ty).map(|(e, _)| e).collect()
    }

    // -----------------------------------------------------------------------
    // Expressions
    // -----------------------------------------------------------------------

    fn raw(&mut self) -> bool {
        self.rng.chance(self.cfg.raw_prob)
    }

    fn style(&mut self, op: BinOp) -> Style {
        if op.infix().is_some() && (op.method().is_none() || self.rng.chance(0.65)) { Style::Infix } else { Style::Method }
    }

    fn bin(&mut self, op: BinOp, ty: &Ty, l: Expr, r: Expr) -> Expr {
        let style = self.style(op);
        Expr::Bin(op, style, ty.clone(), Box::new(l), Box::new(r))
    }

    fn leaf(&mut self, ctx: &mut Ctx, ty: &Ty) -> Expr {
        if self.cfg.on("ctx_values") && !ctx.in_const && self.rng.chance(0.08) {
            let fns: Vec<CtxFn> = CtxFn::ALL
                .into_iter()
                .filter(|c| c.ty() == *ty && if ctx.in_final { c.on_chain() } else { c.off_chain(ctx.in_helper) })
                .collect();
            if !fns.is_empty() {
                return Expr::Ctx(*self.rng.pick(&fns));
            }
        }
        // A program's edition or owner (not in views).
        if self.cfg.on("program_info")
            && self.prog_queries_ok(ctx)
            && self.rng.chance(0.05)
        {
            let f = match ty {
                Ty::Int(IntTy::U16) => Some(ProgFn::Edition),
                Ty::Address => Some(ProgFn::Owner),
                _ => None,
            };
            if let Some(f) = f {
                let p = self.rng.pick(&self.program_names()).clone();
                return Expr::Prog(f, Some(p));
            }
        }
        let places = self.places_of(ctx, ty);
        if !places.is_empty() && self.rng.chance(0.75) {
            return self.rng.pick(&places).clone();
        }
        match ty {
            Ty::Array(e, Len::N(n)) => {
                // Elements infer their type from an expected array type, not from each other.
                let cur = ctx.cur;
                if cur != Expect::Yes {
                    ctx.cur = Expect::No;
                }
                let xs = (0..*n).map(|_| self.leaf(ctx, e)).collect();
                ctx.cur = cur;
                Expr::ArrayLit(xs)
            }
            Ty::Struct(si) => self.struct_init(ctx, *si, 0, false),
            Ty::Optional(t) => {
                if self.rng.chance(0.3) {
                    Expr::NoneLit
                } else {
                    let x = self.leaf(ctx, t);
                    self.wrap(x)
                }
            }
            Ty::Array(_, Len::Param) => unreachable!("generic arrays are never generated as values"),
            _ => {
                let lit = self.rand_lit(ty);
                if ctx.cur != Expect::No
                    && self.cfg.on("inference")
                    && lit.unsuffixed().is_some()
                    && self.rng.chance(0.35)
                {
                    Expr::Untyped(lit)
                } else {
                    Expr::Lit(lit)
                }
            }
        }
    }

    /// `expr`, with an expected type (a literal in it may omit its suffix).
    fn texpr(&mut self, ctx: &mut Ctx, ty: &Ty, depth: u32) -> Expr {
        ctx.expect = Expect::Yes;
        self.expr(ctx, ty, depth)
    }

    /// `expr` for a part that takes the current expression's expected type (an operand of an
    /// arithmetic operator, an arm, an element).
    fn iexpr(&mut self, ctx: &mut Ctx, ty: &Ty, depth: u32) -> Expr {
        ctx.expect = if ctx.cur == Expect::Yes { Expect::Yes } else { Expect::No };
        self.expr(ctx, ty, depth)
    }

    /// The two operands of a binary operator, of type `ty`. If the result has the operands'
    /// type and an expected type, both operands take it; otherwise the right one may be a bare
    /// literal that takes the left one's type.
    fn operands(&mut self, ctx: &mut Ctx, ty: &Ty, depth: u32, same_ty: bool) -> (Expr, Expr) {
        let yes = same_ty && ctx.cur == Expect::Yes;
        ctx.expect = if yes { Expect::Yes } else { Expect::No };
        let l = self.expr(ctx, ty, depth);
        ctx.expect = if yes { Expect::Yes } else { Expect::Sibling };
        let r = self.expr(ctx, ty, depth);
        (l, r)
    }

    fn expr(&mut self, ctx: &mut Ctx, ty: &Ty, depth: u32) -> Expr {
        let exp = std::mem::take(&mut ctx.expect);
        let saved = std::mem::replace(&mut ctx.cur, exp);
        let e = self.expr_node(ctx, ty, depth);
        ctx.cur = saved;
        ctx.expect = Expect::No;
        e
    }

    fn expr_node(&mut self, ctx: &mut Ctx, ty: &Ty, depth: u32) -> Expr {
        if depth == 0 || self.rng.chance(0.2) {
            return self.leaf(ctx, ty);
        }
        // Below a bare-literal position, nothing may omit its suffix.
        if ctx.cur == Expect::Sibling {
            ctx.cur = Expect::No;
        }
        // Helper calls and mapping reads are available for any type.
        if let Some(e) = self.maybe_call(ctx, ty, depth) {
            return e;
        }
        if let Some(e) = self.maybe_hash(ctx, ty, depth) {
            return e;
        }
        if let Some(e) = self.maybe_std(ctx, ty, depth) {
            return e;
        }
        if let Some(e) = self.maybe_view_call(ctx, ty, depth) {
            return e;
        }
        if let Some(e) = self.maybe_unwrap(ctx, ty, depth) {
            return e;
        }
        if ctx.in_final
            && let Some(e) = self.maybe_mapping_read(ctx, ty, depth)
        {
            return e;
        }
        match ty {
            Ty::Bool => self.bool_expr(ctx, depth),
            Ty::Int(t) => self.int_expr(ctx, *t, depth),
            Ty::Field => self.field_expr(ctx, depth),
            Ty::Array(elem, Len::N(n)) => match self.rng.weighted(&[3, 3, 2, 1]) {
                0 => self.leaf(ctx, ty),
                1 => Expr::ArrayLit((0..*n).map(|_| self.iexpr(ctx, elem, depth - 1)).collect()),
                2 => Expr::Repeat(Box::new(self.iexpr(ctx, elem, depth - 1)), *n),
                _ => self.ternary(ctx, ty, depth),
            },
            Ty::Struct(si) => match self.rng.weighted(&[3, 4, 1]) {
                0 => self.leaf(ctx, ty),
                1 => self.struct_init(ctx, *si, depth - 1, true),
                _ => self.ternary(ctx, ty, depth),
            },
            Ty::Address => match self.rng.weighted(&[5, 2, if self.cfg.on("group_scalar") { 1 } else { 0 }]) {
                0 => self.leaf(ctx, ty),
                1 => self.ternary(ctx, ty, depth),
                // Lossless: every group element is an address.
                _ => Expr::Cast(Box::new(self.expr(ctx, &Ty::Group, depth - 1)), Ty::Group, Ty::Address),
            },
            Ty::Group => self.group_expr(ctx, depth),
            Ty::Scalar => self.scalar_expr(ctx, depth),
            Ty::Signature => match self.rng.weighted(&[3, 1]) {
                0 => self.leaf(ctx, ty),
                _ => self.ternary(ctx, ty, depth),
            },
            Ty::Optional(t) => match self.rng.weighted(&[3, 5, 2, 2]) {
                0 => self.leaf(ctx, ty),
                1 => {
                    let x = self.iexpr(ctx, t, depth - 1);
                    self.wrap(x)
                }
                2 => Expr::NoneLit,
                _ => self.ternary(ctx, ty, depth),
            },
            Ty::Array(_, Len::Param) => unreachable!(),
            Ty::Final => unreachable!("a `Final` only comes from an external call"),
            Ty::DynRecord(_) => unreachable!("a `dyn record` only comes from a cast or a dynamic call"),
        }
    }

    /// A `T` value where a `T?` is expected.
    fn wrap(&mut self, x: Expr) -> Expr {
        Expr::Wrap(Box::new(x))
    }

    /// `x.unwrap_or(d)`, or (raw) `x.unwrap()`, where `x` is a `T?` variable or call.
    fn maybe_unwrap(&mut self, ctx: &mut Ctx, ty: &Ty, depth: u32) -> Option<Expr> {
        if !self.cfg.on("optionals") || ctx.in_const || !ty.is_scalar() || !self.rng.chance(0.08) {
            return None;
        }
        let opt = Ty::Optional(Box::new(ty.clone()));
        let call = self.maybe_call(ctx, &opt, depth);
        let x = match call {
            Some(c) => c,
            None => {
                let places = self.places_of(ctx, &opt);
                if places.is_empty() {
                    return None;
                }
                self.rng.pick(&places).clone()
            }
        };
        // `unwrap` halts on `none`.
        Some(if self.raw() && self.rng.chance(0.5) {
            Expr::Unwrap(Box::new(x))
        } else {
            Expr::UnwrapOr(Box::new(x), Box::new(self.texpr(ctx, ty, depth - 1)))
        })
    }

    /// An expression that has type `T?` without an expected type (an operand of `==`): a
    /// variable, `none`, or a ternary of those with a variable in an arm.
    fn opt_operand(&mut self, ctx: &mut Ctx, ty: &Ty, places: &[Expr], depth: u32) -> Expr {
        match self.rng.weighted(&[4, 2, if depth > 1 { 1 } else { 0 }]) {
            0 => self.rng.pick(places).clone(),
            1 => Expr::NoneLit,
            // One arm is a variable, which gives `none` in the other arm its type.
            _ => {
                let c = self.expr(ctx, &Ty::Bool, depth - 1);
                let mut a = self.rng.pick(places).clone();
                let mut b = self.opt_operand(ctx, ty, places, depth - 1);
                if self.rng.chance(0.5) {
                    std::mem::swap(&mut a, &mut b);
                }
                Expr::Ternary(Box::new(c), Box::new(a), Box::new(b))
            }
        }
    }

    fn group_expr(&mut self, ctx: &mut Ctx, depth: u32) -> Expr {
        let d = depth - 1;
        let g = Ty::Group;
        match self.rng.weighted(&[4, 3, 2, 3, 1, 2]) {
            0 => self.leaf(ctx, &g),
            1 => {
                let op = *self.rng.pick(&[BinOp::Add, BinOp::Sub]);
                let (l, r) = (self.expr(ctx, &g, d), self.expr(ctx, &g, d));
                self.bin(op, &g, l, r)
            }
            2 => {
                let op = *self.rng.pick(&[UnOp::Neg, UnOp::Double]);
                Expr::Un(op, g, Box::new(self.expr(ctx, &Ty::Group, d)))
            }
            // Scalar multiplication: `g * s` (the right operand is a scalar).
            3 => {
                let (l, r) = (self.expr(ctx, &g, d), self.expr(ctx, &Ty::Scalar, d));
                self.bin(BinOp::Mul, &g, l, r)
            }
            // Casts: from `address` and `bool` they are lossless; from integers, fields and
            // scalars (raw only) they halt unless the value is an x-coordinate.
            4 => {
                let from = if self.raw() {
                    match self.rng.below(3) {
                        0 => Ty::Int(self.rand_int_ty()),
                        1 => Ty::Field,
                        _ => Ty::Scalar,
                    }
                } else if self.cfg.on("address") && self.rng.chance(0.7) {
                    Ty::Address
                } else {
                    Ty::Bool
                };
                Expr::Cast(Box::new(self.expr(ctx, &from, d)), from, g)
            }
            _ => self.ternary(ctx, &g, depth),
        }
    }

    fn scalar_expr(&mut self, ctx: &mut Ctx, depth: u32) -> Expr {
        let d = depth - 1;
        let s = Ty::Scalar;
        match self.rng.weighted(&[4, 3, 2, 2]) {
            0 => self.leaf(ctx, &s),
            // `+` is the only arithmetic on scalars (it wraps around the group order).
            1 => {
                let (l, r) = self.operands(ctx, &s, d, true);
                self.bin(BinOp::Add, &s, l, r)
            }
            // Casts: from integers and `bool` they are lossless; from fields, groups and
            // addresses (raw only) they may halt.
            2 => {
                let from = if self.raw() {
                    match self.rng.below(3) {
                        0 => Ty::Field,
                        1 => Ty::Group,
                        _ => Ty::Int(self.rand_int_ty()),
                    }
                } else if self.rng.chance(0.85) {
                    Ty::Int(self.rand_int_ty())
                } else {
                    Ty::Bool
                };
                Expr::Cast(Box::new(self.expr(ctx, &from, d)), from, s)
            }
            _ => self.ternary(ctx, &s, depth),
        }
    }

    fn ternary(&mut self, ctx: &mut Ctx, ty: &Ty, depth: u32) -> Expr {
        let c = self.expr(ctx, &Ty::Bool, depth - 1);
        let t = self.iexpr(ctx, ty, depth - 1);
        let f = self.iexpr(ctx, ty, depth - 1);
        Expr::Ternary(Box::new(c), Box::new(t), Box::new(f))
    }

    fn struct_init(&mut self, ctx: &mut Ctx, si: usize, depth: u32, allow_base: bool) -> Expr {
        let fields = self.prog.structs[si].fields.clone();
        let bases: Vec<String> = ctx.vars().filter(|v| v.ty == Ty::Struct(si)).map(|v| v.name.clone()).collect();
        // The fields in the order they are written: declaration order, or (with
        // `struct_shuffle`) any order.
        let mut order: Vec<usize> = (0..fields.len()).collect();
        let shuffle = self.cfg.on("struct_shuffle");
        if shuffle {
            for i in (1..order.len()).rev() {
                order.swap(i, self.rng.below(i + 1));
            }
        }
        if allow_base && !bases.is_empty() && fields.len() > 1 && self.rng.chance(0.3) {
            // `S { f: e, ..base }`: override a non-empty proper subset of the fields (a prefix
            // of the declaration order, or with `struct_shuffle` any subset).
            let base = self.rng.pick(&bases).clone();
            let keep = self.rng.below(fields.len() - 1) + 1;
            let mut inits = Vec::new();
            for &i in order.iter().take(keep) {
                let (f, fty) = &fields[i];
                let e = self.field_init(ctx, si, f, fty, depth);
                inits.push((f.clone(), e));
            }
            return Expr::StructInit(si, inits, Some(base));
        }
        let inits = order
            .iter()
            .map(|&i| {
                let (f, fty) = &fields[i];
                (f.clone(), self.field_init(ctx, si, f, fty, depth))
            })
            .collect();
        Expr::StructInit(si, inits, None)
    }

    /// A field value of a struct literal. A record's owner is the signer, the caller or an
    /// address literal: snarkVM refuses to deploy a program that makes its own ID a record
    /// owner, so arbitrary address expressions are avoided.
    fn field_init(&mut self, ctx: &mut Ctx, si: usize, f: &str, fty: &Ty, depth: u32) -> Expr {
        if !(self.prog.structs[si].is_record && f == "owner") {
            return self.texpr(ctx, fty, depth);
        }
        // A record that the importer passes back is spent by the signer, who should own it.
        let w = if self.record_inputs { [8, 1, 1] } else { [4, 2, 3] };
        match self.rng.weighted(&w) {
            0 => Expr::Ctx(CtxFn::Signer),
            1 => Expr::Ctx(CtxFn::Caller),
            _ => Expr::Lit(Lit::Address(self.rng.below(ADDRESSES.len()) as u8)),
        }
    }

    /// The `set`/`remove` commands and the `if`s that the `final fn` calls in `e` add.
    fn final_cost(&self, e: &Expr) -> (u32, u32, u32) {
        let (mut w, mut b, mut c) = (0, 0, 0);
        e.visit(&mut |e| {
            if let Expr::Call(h, _, _) = e
                && let FnKind::Final { writes, branches, calls } = self.prog.helpers[*h].kind
            {
                w += writes;
                b += branches;
                c += calls;
            }
            if let Expr::ViewCall(..) = e {
                c += 1;
            }
        });
        (w, b, c)
    }

    /// A second copy of `e` fits in the write and branch budgets; if so, its cost is counted.
    fn fits_copy(&self, ctx: &mut Ctx, e: &Expr) -> bool {
        let (w, b, c) = self.final_cost(e);
        let m = ctx.loop_mult.max(1);
        if ctx.writes + w * m > MAX_WRITES || ctx.branches + b * m > MAX_BRANCHES || ctx.calls + c * m > MAX_CALLS {
            return false;
        }
        ctx.writes += w * m;
        ctx.branches += b * m;
        ctx.calls += c * m;
        true
    }

    /// Helper `h` may be called here. A `final fn` call adds its writes (once per iteration of
    /// the enclosing loops), which must fit in the block's budget.
    fn callable(&self, ctx: &Ctx, h: usize) -> bool {
        match self.prog.helpers[h].kind {
            FnKind::Final { writes, branches, calls } => {
                let m = ctx.loop_mult.max(1);
                h < ctx.final_limit
                    && ctx.writes + writes * m <= MAX_WRITES
                    && ctx.branches + branches * m <= MAX_BRANCHES
                    && ctx.calls + calls * m <= MAX_CALLS
            }
            _ => h < ctx.helper_limit,
        }
    }

    fn maybe_call(&mut self, ctx: &mut Ctx, ty: &Ty, depth: u32) -> Option<Expr> {
        if ctx.in_const || !self.rng.chance(0.12) {
            return None;
        }
        let candidates: Vec<usize> = (0..self.prog.helpers.len())
            .filter(|&h| {
                let f = &self.prog.helpers[h];
                self.callable(ctx, h) && f.rets.len() == 1 && &f.rets[0].0 == ty
            })
            .collect();
        // `h(args).i`: an element of a call with several results. Occasional, so that it does
        // not add many calls where no single-result helper fits.
        if self.cfg.on("tuple_access") && self.rng.chance(if candidates.is_empty() { 0.25 } else { 0.15 }) {
            let multi: Vec<(usize, usize)> = (0..self.prog.helpers.len())
                .filter(|&h| self.callable(ctx, h) && self.prog.helpers[h].rets.len() > 1)
                .flat_map(|h| {
                    let rets = &self.prog.helpers[h].rets;
                    (0..rets.len()).filter(|&i| &rets[i].0 == ty).map(move |i| (h, i))
                })
                .collect();
            if !multi.is_empty() {
                let (h, i) = *self.rng.pick(&multi);
                let call = self.call(ctx, h, depth);
                return Some(Expr::Member(Box::new(call), i.to_string()));
            }
        }
        if candidates.is_empty() {
            return None;
        }
        let h = *self.rng.pick(&candidates);
        Some(self.call(ctx, h, depth))
    }

    /// A call of a `view fn` (this program's or an imported one's) in on-chain code: a
    /// `final { }` block or a `final fn` (not a view, nor a helper inlined into one).
    fn maybe_view_call(&mut self, ctx: &mut Ctx, ty: &Ty, depth: u32) -> Option<Expr> {
        if !self.cfg.on("view_calls")
            || !ctx.in_final
            || ctx.in_view
            || ctx.in_helper
            || ctx.in_const
            || ctx.calls + ctx.loop_mult.max(1) > MAX_CALLS
            || !self.rng.chance(0.06)
        {
            return None;
        }
        // (import, view, result index or `None` for a single result).
        let mut cands: Vec<(Option<usize>, usize, Option<usize>)> = Vec::new();
        let mut add = |imp: Option<usize>, v: usize, rets: &[Ty]| {
            for (i, t) in rets.iter().enumerate() {
                if t == ty {
                    cands.push((imp, v, (rets.len() > 1).then_some(i)));
                }
            }
        };
        for (v, f) in self.prog.views.iter().enumerate() {
            let rets: Vec<Ty> = f.rets.iter().map(|(t, _)| t.clone()).collect();
            add(None, v, &rets);
        }
        for (i, ext) in self.prog.imports.iter().enumerate() {
            for (v, f) in ext.views.iter().enumerate() {
                add(Some(i), v, &f.rets);
            }
        }
        if cands.is_empty() {
            return None;
        }
        let (imp, v, elem) = *self.rng.pick(&cands);
        ctx.calls += ctx.loop_mult.max(1);
        let params: Vec<Ty> = match imp {
            None => self.prog.views[v].params.iter().map(|p| p.ty.clone()).collect(),
            Some(i) => self.prog.imports[i].views[v].params.clone(),
        };
        let args = params.iter().map(|t| self.texpr(ctx, t, depth - 1)).collect();
        let call = Expr::ViewCall(imp, v, args);
        Some(match elem {
            Some(i) => Expr::Member(Box::new(call), i.to_string()),
            None => call,
        })
    }

    /// A standard library call of type `ty`: `std::grp`, `std::serialize`, and in on-chain code
    /// `std::rand` and `std::sig`.
    fn maybe_std(&mut self, ctx: &mut Ctx, ty: &Ty, depth: u32) -> Option<Expr> {
        if !self.cfg.on("std_lib") || ctx.in_const || ctx.in_std || !self.rng.chance(0.03) {
            return None;
        }
        let on_chain = ctx.in_final && !ctx.in_view;
        let gs = self.cfg.on("group_scalar");
        let prim = matches!(ty, Ty::Bool | Ty::Int(_) | Ty::Field | Ty::Group | Ty::Scalar | Ty::Address);
        // 0 rand, 1 grp generators, 2 coordinates, 3 from_bits, 4 a bit of to_bits, 5 sig
        let w = [
            if on_chain && prim { 3 } else { 0 },
            if *ty == Ty::Group { 4 } else { 0 },
            if *ty == Ty::Field && gs { 2 } else { 0 },
            if prim && *ty != Ty::Bool { 4 } else { 0 },
            if *ty == Ty::Bool { 4 } else { 0 },
            if *ty == Ty::Bool && on_chain && self.cfg.on("signatures") { 4 } else { 0 },
        ];
        if w.iter().all(|&x| x == 0) {
            return None;
        }
        let d = depth - 1;
        ctx.in_std = true;
        let e = match self.rng.weighted(&w) {
            0 => Expr::Std(StdFn::Rand(ty.clone()), vec![]),
            1 if self.rng.chance(0.3) => Expr::Std(StdFn::Generator, vec![]),
            1 => {
                let g = if self.rng.chance(0.5) {
                    Expr::Std(StdFn::AleoGenerator, vec![])
                } else {
                    let is = self.indices(ctx, Len::N(251));
                    let i = self.rng.pick(&is).clone();
                    Expr::Index(Box::new(Expr::Std(StdFn::AleoGeneratorPowers, vec![])), Box::new(i))
                };
                g
            }
            2 => {
                let f = if self.rng.chance(0.5) { StdFn::ToX } else { StdFn::ToY };
                Expr::Std(f, vec![self.expr(ctx, &Ty::Group, d)])
            }
            3 => self.from_bits(ctx, ty, d),
            4 => {
                let src = self.serializable_ty();
                let raw = self.rng.chance(0.5);
                let x = self.expr(ctx, &src, d);
                let n = serialized_bits(&src, raw);
                let is = self.indices(ctx, Len::N(n));
                let i = self.rng.pick(&is).clone();
                Expr::Index(Box::new(Expr::Std(StdFn::ToBits(src, raw), vec![x])), Box::new(i))
            }
            _ => self.sig_check(ctx, d),
        };
        ctx.in_std = false;
        Some(e)
    }

    /// A primitive type that `std::serialize` takes.
    fn serializable_ty(&mut self) -> Ty {
        let mut c = vec![Ty::Bool, Ty::Field, Ty::Int(self.rand_int_ty())];
        if self.cfg.on("address") {
            c.push(Ty::Address);
        }
        if self.cfg.on("group_scalar") {
            c.extend([Ty::Group, Ty::Scalar]);
        }
        self.rng.pick(&c).clone()
    }

    /// `std::serialize::from_bits[_raw]_T(bits)`. The bits come from `to_bits` of a value they
    /// decode back from: the same type, or (raw) an integer of the same width or an address
    /// for a field. In raw mode they may also be bits that do not decode (a halt).
    fn from_bits(&mut self, ctx: &mut Ctx, ty: &Ty, d: u32) -> Expr {
        let raw_form = self.rng.chance(0.5);
        let n = serialized_bits(ty, raw_form);
        let halting = self.raw() && self.rng.chance(0.3);
        let src = if halting && !raw_form {
            // A tag of another type of the same width.
            match ty {
                Ty::Int(t) => {
                    let other = IntTy::ALL.into_iter().find(|o| o.bits() == t.bits() && o.signed() != t.signed()).unwrap();
                    Some(Ty::Int(other))
                }
                Ty::Field | Ty::Group | Ty::Address => {
                    let c: Vec<Ty> = [Ty::Field, Ty::Group, Ty::Address].into_iter().filter(|t| t != ty).collect();
                    Some(self.rng.pick(&c).clone())
                }
                _ => None,
            }
        } else if halting {
            // Arbitrary bits.
            None
        } else if raw_form {
            Some(match ty {
                Ty::Int(t) => {
                    let same: Vec<IntTy> = IntTy::ALL.into_iter().filter(|o| o.bits() == t.bits()).collect();
                    Ty::Int(*self.rng.pick(&same))
                }
                Ty::Field if self.cfg.on("address") && self.rng.chance(0.3) => Ty::Address,
                _ => ty.clone(),
            })
        } else {
            Some(ty.clone())
        };
        let bits = match src {
            Some(src) => {
                let x = self.expr(ctx, &src, d);
                Expr::Std(StdFn::ToBits(src, raw_form), vec![x])
            }
            None => Expr::Repeat(Box::new(self.expr(ctx, &Ty::Bool, d)), n),
        };
        Expr::Std(StdFn::FromBits(ty.clone(), raw_form), vec![bits])
    }

    /// `std::sig::verify_schnorr` or `verify_ecdsa_digest[_eth]`. Outside raw mode, the ECDSA
    /// operands are well-formed (snarkVM halts on a malformed signature or verifying key).
    fn sig_check(&mut self, ctx: &mut Ctx, d: u32) -> Expr {
        let u8t = Ty::Int(IntTy::U8);
        let byte = |b: u8| Expr::Lit(Lit::Int(IntTy::U8, Int::new(false, b as u128)));
        let bytes = |xs: &[u8]| Expr::ArrayLit(xs.iter().map(|&b| byte(b)).collect());
        match self.rng.below(3) {
            0 => {
                if self.rng.chance(0.35) {
                    let mut addrs = vec![Expr::Lit(Lit::Address(DEPLOYER))];
                    addrs.push(Expr::Ctx(CtxFn::ProgramOwner));
                    let a = self.rng.pick(&addrs).clone();
                    let args = vec![Expr::Lit(Lit::Signature(0)), a, Expr::Lit(Lit::Field(FieldLit::Small(5)))];
                    return Expr::Std(StdFn::Schnorr, args);
                }
                let args = vec![self.expr(ctx, &Ty::Signature, d), self.expr(ctx, &Ty::Address, d), self.expr(ctx, &Ty::Field, d)];
                Expr::Std(StdFn::Schnorr, args)
            }
            k => {
                let eth = k == 2;
                let raw = self.raw();
                // The signature that verifies (for the digest `[1u8; 32]` and `SECP_PUB`), or
                // one built byte by byte.
                let sig = if self.rng.chance(0.3) {
                    bytes(&SECP_SIG)
                } else {
                    let mut xs = Vec::new();
                    for i in 0..65 {
                        let mut b = if self.rng.chance(0.15) { self.expr(ctx, &u8t, d.min(1)) } else { byte(self.rng.below(256) as u8) };
                        // Well-formed: 0 < r, s < n (a top byte below 0x80 and an odd last
                        // byte), and a recovery id in 0..=3.
                        if !raw {
                            let mask = match i {
                                0 | 32 => Some((BinOp::BitAnd, 127u8)),
                                31 | 63 => Some((BinOp::BitOr, 1u8)),
                                64 => Some((BinOp::BitAnd, 3u8)),
                                _ => None,
                            };
                            if let Some((op, m)) = mask {
                                b = self.bin(op, &u8t, b, byte(m));
                            }
                        }
                        xs.push(b);
                    }
                    Expr::ArrayLit(xs)
                };
                let key = if eth {
                    if self.rng.chance(0.5) {
                        Expr::Repeat(Box::new(self.expr(ctx, &u8t, d)), 20)
                    } else {
                        let xs: Vec<u8> = (0..20).map(|_| self.rng.below(256) as u8).collect();
                        bytes(&xs)
                    }
                } else if raw && self.rng.chance(0.4) {
                    Expr::Repeat(Box::new(self.expr(ctx, &u8t, d)), 33)
                } else {
                    bytes(&SECP_PUB)
                };
                let digest = if self.rng.chance(0.4) {
                    Expr::Repeat(Box::new(byte(1)), 32)
                } else {
                    Expr::Repeat(Box::new(self.expr(ctx, &u8t, d)), 32)
                };
                Expr::Std(if eth { StdFn::EcdsaEth } else { StdFn::Ecdsa }, vec![sig, key, digest])
            }
        }
    }

    fn call(&mut self, ctx: &mut Ctx, h: usize, depth: u32) -> Expr {
        if let FnKind::Final { writes, branches, calls } = self.prog.helpers[h].kind {
            ctx.writes += writes * ctx.loop_mult.max(1);
            ctx.branches += branches * ctx.loop_mult.max(1);
            ctx.calls += calls * ctx.loop_mult.max(1);
        }
        let e = self.call_inner(ctx, h, depth);
        e
    }

    fn call_inner(&mut self, ctx: &mut Ctx, h: usize, depth: u32) -> Expr {
        let f = self.prog.helpers[h].clone();
        if let Some(cty) = &f.cparam {
            // c::[C](args)
            let c = self.const_arg(ctx, cty);
            let args = self.call_args(ctx, &f.params, depth);
            Expr::Call(h, Some(CArg::Val(Box::new(c))), args)
        } else if f.generic {
            // g::[n](xs: [T; n], a: T)
            let n = self.rng.range(1, 4);
            let elem = match &f.params[0].ty {
                Ty::Array(e, _) => (**e).clone(),
                _ => unreachable!(),
            };
            let xs = self.expr(ctx, &Ty::Array(Box::new(elem.clone()), Len::N(n)), depth - 1);
            let a = self.expr(ctx, &elem, depth - 1);
            Expr::Call(h, Some(CArg::N(n)), vec![xs, a])
        } else {
            let args = self.call_args(ctx, &f.params, depth);
            Expr::Call(h, None, args)
        }
    }

    /// Arguments of a helper call.
    fn call_args(&mut self, ctx: &mut Ctx, params: &[Param], depth: u32) -> Vec<Expr> {
        params.iter().map(|p| self.texpr(ctx, &p.ty, depth - 1)).collect()
    }

    /// The const argument for `C: T`: a global constant of the type or a literal (unsuffixed
    /// where inference allows).
    fn const_arg(&mut self, ctx: &Ctx, ty: &Ty) -> Expr {
        let consts: Vec<String> =
            ctx.scopes[0].iter().filter(|v| v.konst && &v.ty == ty).map(|v| v.name.clone()).collect();
        if !consts.is_empty() && self.rng.chance(0.3) {
            return Expr::Var(self.rng.pick(&consts).clone());
        }
        let lit = self.rand_lit(ty);
        if self.cfg.on("inference") && lit.unsuffixed().is_some() && self.rng.chance(0.3) {
            Expr::Untyped(lit)
        } else {
            Expr::Lit(lit)
        }
    }

    /// `Alg::hash_to_T(x)` and its variants, for field, address and integer results.
    fn maybe_hash(&mut self, ctx: &mut Ctx, ty: &Ty, depth: u32) -> Option<Expr> {
        if !self.cfg.on("hashes")
            || ctx.in_const
            || !matches!(ty, Ty::Field | Ty::Address | Ty::Int(_) | Ty::Group | Ty::Scalar)
            || !self.rng.chance(0.03)
        {
            return None;
        }
        if self.cfg.on("commitments") && matches!(ty, Ty::Field | Ty::Group | Ty::Address) && self.rng.chance(0.35) {
            return Some(self.commit(ctx, ty, depth));
        }
        let alg = self.rng.below(HASH_ALGS.len());
        let form = [HashForm::Generic, HashForm::Raw, HashForm::Std][self.rng.weighted(&[6, 2, 2])];
        let input = self.hash_input_ty(alg, form);
        let x = self.expr(ctx, &input, depth - 1);
        Some(Expr::Hash(Hash { alg, form, input, output: ty.clone() }, Box::new(x)))
    }

    /// `Alg::commit_to_T(x, r)` or `std::commit::alg::commit_I_to_T(x, r)` (BHP and Pedersen only).
    fn commit(&mut self, ctx: &mut Ctx, ty: &Ty, depth: u32) -> Expr {
        let algs: Vec<usize> =
            (0..HASH_ALGS.len()).filter(|&i| HASH_ALGS[i].0.starts_with("BHP") || HASH_ALGS[i].0.starts_with("Pedersen")).collect();
        let alg = *self.rng.pick(&algs);
        let form = if self.rng.chance(0.25) { HashForm::Std } else { HashForm::Generic };
        let input = self.hash_input_ty(alg, form);
        let x = self.expr(ctx, &input, depth - 1);
        let r = self.expr(ctx, &Ty::Scalar, depth - 1);
        Expr::Commit(Hash { alg, form, input, output: ty.clone() }, Box::new(x), Box::new(r))
    }

    /// An input type that the hash accepts and that cannot make it halt.
    fn hash_input_ty(&mut self, alg: usize, form: HashForm) -> Ty {
        use IntTy::*;
        let ints = |tys: &[IntTy]| -> Vec<Ty> { tys.iter().map(|t| Ty::Int(*t)).chain([Ty::Bool]).collect() };
        let name = HASH_ALGS[alg].0;
        let raw = form == HashForm::Raw;
        // Pedersen hashes take small inputs only; in raw form, the input's bits must fit.
        let choices = match name {
            "Pedersen64" if raw => ints(&[U8, U16, U32, U64, I8, I16, I32, I64]),
            "Pedersen64" => ints(&[U8, U16, U32, I8, I16, I32]),
            "Pedersen128" if raw => ints(&IntTy::ALL),
            "Pedersen128" => ints(&[U8, U16, U32, U64, I8, I16, I32, I64]),
            // Raw Keccak and SHA3 hash a whole number of bytes: integers, and arrays of them.
            _ if raw && (name.starts_with("Keccak") || name.starts_with("SHA3")) => {
                let t = Ty::Int(self.rand_int_ty());
                return if self.rng.chance(0.3) { Ty::Array(Box::new(t), Len::N(self.rng.range(1, 4))) } else { t };
            }
            _ if form == HashForm::Std => {
                let mut c = vec![Ty::Bool, Ty::Field, Ty::Int(self.rand_int_ty())];
                if self.cfg.on("address") {
                    c.push(Ty::Address);
                }
                if self.cfg.on("group_scalar") {
                    c.extend([Ty::Group, Ty::Scalar]);
                }
                c
            }
            _ => return self.rand_ty(1),
        };
        self.rng.pick(&choices).clone()
    }

    /// A read of a `storage` variable or vector of type `ty` (in a `final { }` block).
    fn storage_read(&mut self, ctx: &mut Ctx, ty: &Ty, depth: u32) -> Option<Expr> {
        // Views do not read through interfaces.
        let ok = |s: &Storage| !(ctx.in_view && is_dynamic(&s.external));
        let vecs: Vec<usize> = (0..self.prog.storage.len()).filter(|&s| self.prog.storage[s].vector && ok(&self.prog.storage[s])).collect();
        if *ty == Ty::Int(IntTy::U32) && !vecs.is_empty() && self.rng.chance(0.3) {
            return Some(Expr::VecLen(*self.rng.pick(&vecs)));
        }
        let ss: Vec<usize> = (0..self.prog.storage.len()).filter(|&s| &self.prog.storage[s].ty == ty && ok(&self.prog.storage[s])).collect();
        if ss.is_empty() {
            return None;
        }
        let s = *self.rng.pick(&ss);
        let x = if self.prog.storage[s].vector {
            let i = self.expr(ctx, &Ty::Int(IntTy::U32), depth - 1);
            Expr::VecGet(s, Box::new(i))
        } else {
            Expr::StorageRead(s)
        };
        // `unwrap` halts while the storage is empty.
        Some(if self.raw() && self.rng.chance(0.5) {
            Expr::Unwrap(Box::new(x))
        } else {
            Expr::UnwrapOr(Box::new(x), Box::new(self.texpr(ctx, ty, depth - 1)))
        })
    }

    fn maybe_mapping_read(&mut self, ctx: &mut Ctx, ty: &Ty, depth: u32) -> Option<Expr> {
        if !self.rng.chance(0.2) {
            return None;
        }
        if !self.prog.storage.is_empty() && self.rng.chance(0.4) {
            if let Some(e) = self.storage_read(ctx, ty, depth) {
                return Some(e);
            }
        }
        let ok = |m: &Mapping| !(ctx.in_view && is_dynamic(&m.external));
        let readable: Vec<usize> = (0..self.prog.mappings.len()).filter(|&m| ok(&self.prog.mappings[m])).collect();
        if *ty == Ty::Bool && !readable.is_empty() && self.rng.chance(0.4) {
            let m = *self.rng.pick(&readable);
            let key = self.prog.mappings[m].key.clone();
            let k = self.expr(ctx, &key, depth - 1);
            return Some(Expr::MapContains(m, Box::new(k)));
        }
        let ms: Vec<usize> = readable.into_iter().filter(|&m| &self.prog.mappings[m].value == ty).collect();
        if ms.is_empty() {
            return None;
        }
        let m = *self.rng.pick(&ms);
        let key = self.prog.mappings[m].key.clone();
        let k = self.expr(ctx, &key, depth - 1);
        // `get` halts whenever the key is missing, which is most of the time.
        let e = if self.raw() && self.rng.chance(0.5) {
            Expr::MapGet(m, Box::new(k))
        } else {
            let d = self.expr(ctx, ty, depth - 1);
            Expr::MapGetOrUse(m, Box::new(k), Box::new(d))
        };
        Some(e)
    }

    fn int_expr(&mut self, ctx: &mut Ctx, t: IntTy, depth: u32) -> Expr {
        use BinOp::*;
        let ty = Ty::Int(t);
        let d = depth - 1;
        match self.rng.weighted(&[30, 10, 6, 4, 7, 10, 6]) {
            // Arithmetic.
            0 => {
                let mut ops = vec![Add, Sub, Mul, Div, Rem, DivW, RemW];
                if !t.signed() {
                    ops.push(Mod);
                }
                let mut op = *self.rng.pick(&ops);
                if !self.raw() {
                    op = op.total_version(&ty).unwrap();
                }
                let (l, r) = self.operands(ctx, &ty, d, true);
                self.bin(op, &ty, l, r)
            }
            // Bitwise.
            1 => {
                let op = *self.rng.pick(&[BitAnd, BitOr, Xor]);
                let (l, r) = self.operands(ctx, &ty, d, true);
                self.bin(op, &ty, l, r)
            }
            // Shifts.
            2 => {
                let raw = self.raw();
                let op = match (self.rng.chance(0.5), raw) {
                    (true, true) => Shl,
                    (true, false) => ShlW,
                    (false, true) => Shr,
                    (false, false) => ShrW,
                };
                let m = *self.rng.pick(&IntTy::MAGNITUDE);
                let l = self.iexpr(ctx, &ty, d);
                let mut r = self.expr(ctx, &Ty::Int(m), d);
                if raw && self.rng.chance(0.7) {
                    // Keep most raw shifts in range so that they do not always halt.
                    let mask = Lit::Int(m, Int::new(false, (t.bits() - 1).min(255) as u128));
                    r = self.bin(BitAnd, &Ty::Int(m), r, Expr::Lit(mask));
                }
                self.bin(op, &ty, l, r)
            }
            // Exponentiation.
            3 => {
                let raw = self.raw();
                let m = *self.rng.pick(&IntTy::MAGNITUDE);
                let l = self.iexpr(ctx, &ty, d);
                let mut r = self.expr(ctx, &Ty::Int(m), d);
                if self.rng.chance(0.8) {
                    r = self.bin(BitAnd, &Ty::Int(m), r, Expr::Lit(Lit::Int(m, Int::new(false, 3))));
                }
                self.bin(if raw { Pow } else { PowW }, &ty, l, r)
            }
            // Unary.
            4 => {
                let op = if t.signed() {
                    let raw = self.raw();
                    match self.rng.below(3) {
                        0 => {
                            if raw {
                                UnOp::Neg
                            } else {
                                UnOp::NegW
                            }
                        }
                        1 => {
                            if raw {
                                UnOp::Abs
                            } else {
                                UnOp::AbsW
                            }
                        }
                        _ => UnOp::Not,
                    }
                } else {
                    UnOp::Not
                };
                Expr::Un(op, ty.clone(), Box::new(self.iexpr(ctx, &ty, d)))
            }
            // Casts.
            5 => {
                let raw = self.raw();
                let from = self.cast_source(t, raw);
                let e = self.expr(ctx, &from, d);
                Expr::Cast(Box::new(e), from, ty)
            }
            _ => self.ternary(ctx, &ty, depth),
        }
    }

    /// A type to cast from. Without `raw`, only lossless casts (which cannot halt).
    fn cast_source(&mut self, to: IntTy, raw: bool) -> Ty {
        if raw {
            let gs = if self.cfg.on("group_scalar") { 1 } else { 0 };
            return match self.rng.weighted(&[8, 1, 1, gs, gs]) {
                0 => Ty::Int(self.rand_int_ty()),
                1 => Ty::Field,
                2 => Ty::Bool,
                3 => Ty::Group,
                _ => Ty::Scalar,
            };
        }
        let mut c: Vec<Ty> = vec![Ty::Bool];
        for f in IntTy::ALL {
            let ok = (f.signed() == to.signed() && f.bits() <= to.bits()) || (!f.signed() && to.signed() && f.bits() < to.bits());
            if ok && f != to {
                c.push(Ty::Int(f));
            }
        }
        self.rng.pick(&c).clone()
    }

    fn bool_expr(&mut self, ctx: &mut Ctx, depth: u32) -> Expr {
        use BinOp::*;
        let d = depth - 1;
        if self.cfg.on("optionals") && !ctx.in_const && self.rng.chance(0.06) {
            let opts: Vec<(Expr, Ty)> =
                self.all_places(ctx, false).into_iter().filter(|(_, t)| matches!(t, Ty::Optional(_))).collect();
            if !opts.is_empty() {
                let (_, ty) = self.rng.pick(&opts).clone();
                let places = self.places_of(ctx, &ty);
                let l = self.rng.pick(&places).clone();
                let r = self.opt_operand(ctx, &ty, &places, d);
                let op = *self.rng.pick(&[Eq, Neq]);
                return self.bin(op, &ty, l, r);
            }
        }
        // Two values of a generic struct's instantiation (variables and their parts).
        if !ctx.in_const && self.rng.chance(0.06) {
            let tys: Vec<Ty> = ctx.vars().filter(|v| self.is_inst(&v.ty)).map(|v| v.ty.clone()).collect();
            if !tys.is_empty() {
                let ty = self.rng.pick(&tys).clone();
                let places = self.places_of(ctx, &ty);
                let (l, r) = (self.rng.pick(&places).clone(), self.rng.pick(&places).clone());
                let op = *self.rng.pick(&[Eq, Neq]);
                return self.bin(op, &ty, l, r);
            }
        }
        let verify = if self.cfg.on("signatures") { 4 } else { 0 };
        let checksums = if self.cfg.on("program_info") && ctx.in_final && !ctx.in_const { 3 } else { 0 };
        match self.rng.weighted(&[35, 20, 8, 5, verify, checksums]) {
            4 => self.verify(ctx, d),
            // Two program checksums compared whole (`std::ctx::checksum()` and, outside views,
            // `std::prog::checksum::[p]()`).
            5 => {
                let mut cands = vec![Expr::Prog(ProgFn::Checksum, None)];
                if self.prog_queries_ok(ctx) {
                    cands.extend(self.program_names().into_iter().map(|p| Expr::Prog(ProgFn::Checksum, Some(p))));
                }
                let (l, r) = (self.rng.pick(&cands).clone(), self.rng.pick(&cands).clone());
                let op = *self.rng.pick(&[BinOp::Eq, BinOp::Neq]);
                self.bin(op, &ProgFn::Checksum.ty(), l, r)
            }
            0 => {
                let gs = if self.cfg.on("group_scalar") { 3 } else { 0 };
                let operand = match self.rng.weighted(&[60, 15, 10, 5, gs, gs]) {
                    0 => Ty::Int(self.rand_int_ty()),
                    1 => Ty::Field,
                    2 => Ty::Bool,
                    3 => {
                        let os = self.opt_structs();
                        if !os.is_empty() && !ctx.in_const && self.rng.chance(0.3) {
                            Ty::Struct(*self.rng.pick(&os))
                        } else {
                            self.rand_ty(1)
                        }
                    }
                    4 => Ty::Group,
                    _ => Ty::Scalar,
                };
                let op = if operand.is_ordered() {
                    *self.rng.pick(&[Eq, Neq, Lt, Le, Gt, Ge])
                } else {
                    *self.rng.pick(&[Eq, Neq])
                };
                let (l, r) = self.operands(ctx, &operand, d, false);
                self.bin(op, &operand, l, r)
            }
            1 => {
                let op = *self.rng.pick(&[And, Or, Nand, Nor, Xor]);
                let (l, r) = (self.expr(ctx, &Ty::Bool, d), self.expr(ctx, &Ty::Bool, d));
                self.bin(op, &Ty::Bool, l, r)
            }
            2 => Expr::Un(UnOp::Not, Ty::Bool, Box::new(self.expr(ctx, &Ty::Bool, d))),
            _ => self.ternary(ctx, &Ty::Bool, depth),
        }
    }

    /// `s.verify(addr, msg)`. Sometimes the triple that verifies: the deployer's signature of
    /// `5field`, checked against the deployer (the signer of every case, and the program owner).
    fn verify(&mut self, ctx: &mut Ctx, d: u32) -> Expr {
        let std = self.rng.chance(0.3);
        if self.rng.chance(0.35) {
            let s = Expr::Lit(Lit::Signature(0));
            let mut addrs = vec![Expr::Lit(Lit::Address(DEPLOYER))];
            if ctx.in_final {
                addrs.push(Expr::Ctx(CtxFn::ProgramOwner));
            } else if CtxFn::Signer.off_chain(ctx.in_helper) && !ctx.in_const {
                addrs.push(Expr::Ctx(CtxFn::Signer));
            }
            let a = self.rng.pick(&addrs).clone();
            let m = Expr::Lit(Lit::Field(FieldLit::Small(5)));
            return Expr::Verify(std, Box::new(s), Box::new(a), Box::new(m));
        }
        let s = self.expr(ctx, &Ty::Signature, d);
        let a = self.expr(ctx, &Ty::Address, d);
        let mt = if self.rng.chance(0.4) { Ty::Field } else { self.rand_ty(1) };
        let m = self.expr(ctx, &mt, d);
        Expr::Verify(std, Box::new(s), Box::new(a), Box::new(m))
    }

    fn field_expr(&mut self, ctx: &mut Ctx, depth: u32) -> Expr {
        use BinOp::*;
        let d = depth - 1;
        let f = Ty::Field;
        let gs = if self.cfg.on("group_scalar") { 3 } else { 0 };
        match self.rng.weighted(&[30, 4, 12, 8, 5, gs]) {
            5 => {
                let op = *self.rng.pick(&[UnOp::ToX, UnOp::ToY]);
                Expr::Un(op, Ty::Group, Box::new(self.expr(ctx, &Ty::Group, d)))
            }
            0 => {
                let mut op = *self.rng.pick(&[Add, Sub, Mul, Div]);
                if op == Div && !self.raw() {
                    op = Mul;
                }
                let (l, r) = self.operands(ctx, &f, d, true);
                self.bin(op, &f, l, r)
            }
            1 => {
                let (l, r) = (self.expr(ctx, &f, d), self.expr(ctx, &f, d));
                self.bin(Pow, &f, l, r)
            }
            2 => {
                let raw = self.raw();
                let op = match self.rng.below(4) {
                    0 => UnOp::Neg,
                    1 => UnOp::Square,
                    2 => UnOp::Double,
                    _ if raw => *self.rng.pick(&[UnOp::Inv, UnOp::SquareRoot]),
                    _ => UnOp::Square,
                };
                Expr::Un(op, f.clone(), Box::new(self.iexpr(ctx, &f, d)))
            }
            3 => {
                let gs = if self.cfg.on("group_scalar") { 6 } else { 0 };
                let from = match self.rng.weighted(&[85, 15, if self.cfg.on("address") { 8 } else { 0 }, gs, gs]) {
                    0 => Ty::Int(self.rand_int_ty()),
                    1 => Ty::Bool,
                    2 => Ty::Address,
                    3 => Ty::Group,
                    _ => Ty::Scalar,
                };
                let e = self.expr(ctx, &from, d);
                Expr::Cast(Box::new(e), from, f)
            }
            _ => self.ternary(ctx, &f, depth),
        }
    }

    // -----------------------------------------------------------------------
    // Statements
    // -----------------------------------------------------------------------

    fn block(&mut self, ctx: &mut Ctx, depth: u32, n: u32, end_with_return: bool) -> Vec<Stmt> {
        ctx.scopes.push(Vec::new());
        let mut out = Vec::new();
        for _ in 0..n {
            if let Some(s) = self.stmt(ctx, depth) {
                out.push(s);
            }
        }
        if end_with_return {
            let s = self.ret(ctx);
            out.push(s);
        }
        ctx.scopes.pop();
        out
    }

    fn ret(&mut self, ctx: &mut Ctx) -> Stmt {
        let tys = ctx.rets.clone();
        Stmt::Return(tys.iter().map(|t| self.texpr(ctx, t, self.cfg.max_expr_depth)).collect())
    }

    fn declare(&mut self, ctx: &mut Ctx, name: &str, ty: Ty, mutable: bool) {
        let level = ctx.cond_level;
        ctx.scopes.last_mut().unwrap().push(Var { name: name.to_string(), ty, mutable, level, konst: false });
    }

    fn stmt(&mut self, ctx: &mut Ctx, depth: u32) -> Option<Stmt> {
        let ed = self.cfg.max_expr_depth;
        let writable = self.all_places(ctx, true);
        let tuple_helpers: Vec<usize> = (0..self.prog.helpers.len())
            .filter(|&h| self.callable(ctx, h) && self.prog.helpers[h].rets.len() > 1)
            .collect();
        let final_fns: Vec<usize> = (0..self.prog.helpers.len())
            .filter(|&h| matches!(self.prog.helpers[h].kind, FnKind::Final { .. }) && self.callable(ctx, h))
            .collect();
        let can_nest = depth < self.cfg.max_block_depth;
        let can_loop = can_nest && ctx.loop_mult * 2 <= self.cfg.max_loop_iterations;
        // On-chain, an `if` (and a possible `else if`) must fit in the branch budget.
        let can_if = can_nest && (!ctx.in_final || ctx.branches + 2 * ctx.loop_mult.max(1) <= MAX_BRANCHES);
        // Every branch's writes count, once per loop iteration.
        let writes_ok = ctx.in_final && !ctx.in_view;
        let has_maps = writes_ok && !self.own_maps().is_empty() && ctx.writes + ctx.loop_mult.max(1) <= MAX_WRITES;
        // A storage operation costs up to two writes.
        let has_storage =
            writes_ok && !self.own_storage().is_empty() && ctx.writes + 2 * ctx.loop_mult.max(1) <= MAX_WRITES;
        // External calls cannot depend on a condition (an `if`, a loop, an earlier early return).
        let ext_ok = ctx.in_entry
            && !self.prog.imports.is_empty()
            && ctx.loops.is_empty()
            && ctx.cond_level == 0
            && !ctx.returned_early
            && ctx.ext_calls < 3;
        // More likely while an external record waits to be spent.
        let ext_weight = if ctx.vars().any(|v| {
            matches!(v.ty, Ty::Struct(si) if self.prog.structs[si].external.is_some()) && !ctx.consumed.contains(&v.name)
        }) {
            60
        } else {
            14
        };
        // `dyn record`s: casts of records, and reads of their fields (in entry bodies).
        let dyn_weight = if !ctx.in_entry || ctx.in_final || !self.cfg.on("dyn_records") {
            0
        } else if ctx.vars().any(|v| match v.ty {
            Ty::DynRecord(_) => true,
            Ty::Struct(i) => self.prog.structs[i].is_record,
            _ => false,
        }) {
            10
        } else if !self.records().is_empty() {
            2
        } else {
            0
        };
        let w = [
            30,
            if writable.is_empty() { 0 } else { 28 },
            if can_if { 12 } else { 0 },
            if can_loop { 8 } else { 0 },
            self.cfg.assert_weight,
            if tuple_helpers.is_empty() { 0 } else { 6 },
            if has_maps { 14 } else { 0 },
            if has_maps { 3 } else { 0 },
            if self.cfg.on("consts") { 3 } else { 0 },
            if has_storage { 12 } else { 0 },
            if ext_ok { ext_weight } else { 0 },
            // Frequent: a `final fn` that nothing calls is left out.
            if final_fns.is_empty() { 0 } else { 40 },
            dyn_weight,
        ];
        Some(match self.rng.weighted(&w) {
            0 => {
                let records = self.records();
                let insts = self.insts();
                let ty = if ctx.in_entry && !records.is_empty() && self.rng.chance(0.15) {
                    Ty::Struct(*self.rng.pick(&records))
                } else if !insts.is_empty() && !ctx.in_const && self.rng.chance(0.15) {
                    Ty::Struct(*self.rng.pick(&insts))
                } else if self.cfg.on("optionals") && self.rng.chance(0.12) {
                    self.opt_ty()
                } else {
                    self.rand_ty(2)
                };
                let name = self.fresh("v");
                // `let v = e;`: the initializer's own type must be evident (no optionals).
                let infer = self.cfg.on("inference") && !self.holds_opt(&ty) && self.rng.chance(0.25);
                let e = if infer { self.expr(ctx, &ty, ed) } else { self.texpr(ctx, &ty, ed) };
                if infer {
                    self.prog.inferred.insert(name.clone());
                }
                self.declare(ctx, &name, ty.clone(), true);
                Stmt::Let(name, ty, e)
            }
            1 => {
                let (place, ty) = self.rng.pick(&writable).clone();
                let place = to_place(place);
                self.assign(ctx, place, &ty)
            }
            2 => {
                if ctx.in_final {
                    ctx.branches += ctx.loop_mult.max(1);
                }
                let c = self.expr(ctx, &Ty::Bool, ed);
                let early = ctx.allow_return && self.rng.chance(0.2);
                ctx.returned_early |= early;
                let n = self.rng.range(1, 3);
                ctx.cond_level += 1;
                let then = self.block(ctx, depth + 1, n, early);
                let else_if_ok = !ctx.in_final || ctx.branches + ctx.loop_mult.max(1) <= MAX_BRANCHES;
                let otherwise = match self.rng.weighted(&[5, 3, if else_if_ok { 2 } else { 0 }]) {
                    0 => None,
                    1 => {
                        let n = self.rng.range(1, 3);
                        Some(self.block(ctx, depth + 1, n, false))
                    }
                    // `else if`
                    _ => {
                        ctx.scopes.push(Vec::new());
                        let s = self.stmt_if(ctx, depth + 1);
                        ctx.scopes.pop();
                        Some(vec![s])
                    }
                };
                ctx.cond_level -= 1;
                Stmt::If(c, then, otherwise)
            }
            3 => {
                let var = self.fresh("k");
                let ty = *self.rng.pick(&[IntTy::U8, IntTy::U8, IntTy::U16, IntTy::U32, IntTy::I8, IntTy::I64]);
                // Signed loops may start below zero (`for k: i8 in -3i8..1i8`).
                let lo = if ty.signed() && self.cfg.on("neg_loops") {
                    self.rng.range(0, 5) as i32 - 3
                } else {
                    self.rng.range(0, 2) as i32
                };
                let max_n = (self.cfg.max_loop_iterations / ctx.loop_mult.max(1)).clamp(1, 4);
                let hi = lo + self.rng.range(1, max_n) as i32;
                ctx.loops.push(LoopVar { name: var.clone(), ty, hi: Bound::N(hi) });
                ctx.loop_mult *= (hi - lo) as u32;
                ctx.scopes.push(vec![Var { name: var.clone(), ty: Ty::Int(ty), mutable: false, level: 0, konst: false }]);
                let n = self.rng.range(1, 3);
                let body = self.block(ctx, depth + 1, n, false);
                ctx.scopes.pop();
                ctx.loop_mult /= (hi - lo) as u32;
                ctx.loops.pop();
                Stmt::For { var, ty, lo, hi: Bound::N(hi), body }
            }
            // Random assertions nearly always fail, so most are built to hold: `c || !c`, and
            // `assert_eq(e, e)` with two copies of the same (pure) expression.
            4 => match self.rng.below(3) {
                // A copy repeats the writes of the `final fn`s it calls: only when they fit.
                0 => {
                    let c = self.expr(ctx, &Ty::Bool, ed);
                    if self.rng.chance(0.5) || !self.fits_copy(ctx, &c) {
                        Stmt::Assert(c)
                    } else {
                        let not_c = Expr::Un(UnOp::Not, Ty::Bool, Box::new(c.clone()));
                        Stmt::Assert(self.bin(BinOp::Or, &Ty::Bool, c, not_c))
                    }
                }
                1 => {
                    let ty = self.rand_scalar_ty();
                    let a = self.expr(ctx, &ty, ed);
                    let b = if self.rng.chance(0.65) && self.fits_copy(ctx, &a) { a.clone() } else { self.expr(ctx, &ty, ed) };
                    Stmt::AssertEq(a, b)
                }
                _ => {
                    let ty = self.rand_scalar_ty();
                    let (a, b) = (self.expr(ctx, &ty, ed), self.expr(ctx, &ty, ed));
                    Stmt::AssertNeq(a, b)
                }
            },
            5 => {
                let h = *self.rng.pick(&tuple_helpers);
                let call = self.call(ctx, h, ed);
                let rets: Vec<Ty> = self.prog.helpers[h].rets.iter().map(|(t, _)| t.clone()).collect();
                self.let_tuple(ctx, rets, call)
            }
            6 => {
                ctx.writes += ctx.loop_mult.max(1);
                let m = *self.rng.pick(&self.own_maps());
                let (k, v) = (self.prog.mappings[m].key.clone(), self.prog.mappings[m].value.clone());
                let key = self.expr(ctx, &k, ed);
                // A checksum mapping mostly stores checksums (whole: never indexed).
                let val = if v == ProgFn::Checksum.ty() && self.cfg.on("program_info") && self.rng.chance(0.7) {
                    if self.prog_queries_ok(ctx) && self.rng.chance(0.5) {
                        Expr::Prog(ProgFn::Checksum, Some(self.rng.pick(&self.program_names()).clone()))
                    } else {
                        Expr::Prog(ProgFn::Checksum, None)
                    }
                } else {
                    self.expr(ctx, &v, ed)
                };
                Stmt::MapSet(m, key, val)
            }
            7 => {
                ctx.writes += ctx.loop_mult.max(1);
                let m = *self.rng.pick(&self.own_maps());
                let k = self.prog.mappings[m].key.clone();
                Stmt::MapRemove(m, self.expr(ctx, &k, ed))
            }
            9 => self.storage_stmt(ctx),
            10 => match self.ext_call_stmt(ctx) {
                Some(s) => s,
                None => return None,
            },
            12 => self.dyn_record_stmt(ctx),
            // A `final fn` call, as a statement or a declaration.
            11 => {
                let h = *self.rng.pick(&final_fns);
                let call = self.call(ctx, h, ed);
                let rets: Vec<Ty> = self.prog.helpers[h].rets.iter().map(|(t, _)| t.clone()).collect();
                match rets.len() {
                    0 => Stmt::Call(call),
                    1 => {
                        let name = self.fresh("v");
                        self.declare(ctx, &name, rets[0].clone(), true);
                        Stmt::Let(name, rets[0].clone(), call)
                    }
                    _ => self.let_tuple(ctx, rets, call),
                }
            }
            _ => {
                let (name, ty, e) = self.const_decl(ctx, "C");
                let level = ctx.cond_level;
                ctx.scopes.last_mut().unwrap().push(Var { name: name.clone(), ty: ty.clone(), mutable: false, level, konst: true });
                Stmt::Const(name, ty, e)
            }
        })
    }

    /// `let (a, b) = call;`, or (with `tuple_access`) `let t = call;` whose elements are then
    /// read as `t.0`, `t.1` (variables named so).
    fn let_tuple(&mut self, ctx: &mut Ctx, rets: Vec<Ty>, call: Expr) -> Stmt {
        let whole = self.cfg.on("tuple_access") && self.rng.chance(0.35);
        let names: Vec<(String, Ty)> = if whole {
            let t = self.fresh("t");
            if self.cfg.on("inference") && self.rng.chance(0.5) {
                self.prog.inferred.insert(t.clone());
            }
            rets.into_iter().enumerate().map(|(i, ty)| (format!("{t}.{i}"), ty)).collect()
        } else {
            rets.into_iter().map(|ty| (self.fresh("t"), ty)).collect()
        };
        // Tuple elements are immutable.
        let mutable = !whole;
        for (n, t) in &names {
            self.declare(ctx, n, t.clone(), mutable);
        }
        Stmt::LetTuple(names, call)
    }

    /// `let (x, f) = other.aleo::e(args);`: a call of an imported program's entry.
    fn ext_call_stmt(&mut self, ctx: &mut Ctx) -> Option<Stmt> {
        let ed = self.cfg.max_expr_depth;
        // The unspent records of type `t`, and (for a dynamic call) the unspent `dyn record`s of
        // that record.
        let unspent = |ctx: &Ctx, t: &Ty, dynamic: bool| -> Vec<String> {
            let ok = |v: &Ty| v == t || (dynamic && matches!((v, t), (Ty::DynRecord(a), Ty::Struct(b)) if a == b));
            ctx.vars().filter(|v| ok(&v.ty) && !ctx.consumed.contains(&v.name)).map(|v| v.name.clone()).collect()
        };
        // Weighted toward calls that spend a record, then calls that output one.
        let mut cands = Vec::new();
        let mut weights = Vec::new();
        let is_rec = |t: &Ty| matches!(t, Ty::Struct(si) if self.prog.structs[*si].is_record);
        for (i, imp) in self.prog.imports.iter().enumerate() {
            for (j, f) in imp.entries.iter().enumerate() {
                let runs_final = f.rets.contains(&Ty::Final);
                let records_ok = f.params.iter().all(|t| {
                    !matches!(t, Ty::Struct(si) if self.prog.structs[*si].is_record) || !unspent(ctx, t, f.path.is_some()).is_empty()
                });
                if records_ok && (!runs_final || ctx.can_run_finals) {
                    cands.push((i, j));
                    weights.push(if f.params.iter().any(is_rec) {
                        6
                    } else if f.rets.iter().any(is_rec) {
                        3
                    } else {
                        1
                    });
                }
            }
        }
        if cands.is_empty() {
            return None;
        }
        let (i, j) = cands[self.rng.weighted(&weights)];
        let f = self.prog.imports[i].entries[j].clone();
        let mut args = Vec::new();
        for t in &f.params {
            if matches!(t, Ty::Struct(si) if self.prog.structs[*si].is_record) {
                // Each record is spent once.
                let dynamic = f.path.is_some();
                let r = self.rng.pick(&unspent(ctx, t, dynamic)).clone();
                ctx.consumed.push(r.clone());
                // A dynamic call takes `dyn record`s.
                let is_dyn = ctx.vars().any(|v| v.name == r && matches!(v.ty, Ty::DynRecord(_)));
                args.push(if dynamic && !is_dyn { Expr::DynCast(Box::new(Expr::Var(r))) } else { Expr::Var(r) });
            } else {
                args.push(self.expr(ctx, t, ed));
            }
        }
        ctx.ext_calls += 1;
        let call = Expr::ExtCall(i, j, args);
        let mut names = Vec::new();
        for t in &f.rets {
            let n = self.fresh("x");
            if *t == Ty::Final {
                ctx.finals.push(n.clone());
            }
            // Results are immutable: records of other programs cannot be updated, and a
            // `Final` is only run.
            self.declare(ctx, &n, t.clone(), false);
            names.push((n, t.clone()));
        }
        Some(if names.len() == 1 {
            let (n, t) = names.pop().unwrap();
            Stmt::Let(n, t, call)
        } else {
            Stmt::LetTuple(names, call)
        })
    }

    /// `let d: dyn record = (r as dyn record);` of a record (a variable, or a new record of this
    /// program), or `let v: T = d.f;` of a `dyn record`'s field.
    fn dyn_record_stmt(&mut self, ctx: &mut Ctx) -> Stmt {
        fn readable(t: &Ty) -> bool {
            match t {
                Ty::Array(e, Len::N(_)) => readable(e),
                Ty::Struct(_) | Ty::Optional(_) | Ty::Final | Ty::DynRecord(_) | Ty::Array(_, Len::Param) => false,
                _ => true,
            }
        }
        let dyns: Vec<(String, usize)> = ctx
            .vars()
            .filter_map(|v| match v.ty {
                Ty::DynRecord(j) => Some((v.name.clone(), j)),
                _ => None,
            })
            .collect();
        let recs: Vec<(String, usize)> = ctx
            .vars()
            .filter_map(|v| match v.ty {
                Ty::Struct(i) if self.prog.structs[i].is_record => Some((v.name.clone(), i)),
                _ => None,
            })
            .collect();
        let own = self.records();
        if !dyns.is_empty() && (self.rng.chance(0.7) || (recs.is_empty() && own.is_empty())) {
            let (d, j) = self.rng.pick(&dyns).clone();
            // (`owner` is always readable.)
            let fields: Vec<(String, Ty)> = self.prog.structs[j].fields.iter().filter(|(_, t)| readable(t)).cloned().collect();
            let (f, t) = self.rng.pick(&fields).clone();
            let v = self.fresh("v");
            self.declare(ctx, &v, t.clone(), true);
            return Stmt::Let(v, t, Expr::DynField(Box::new(Expr::Var(d)), f));
        }
        let (src, j) = if !recs.is_empty() && (own.is_empty() || self.rng.chance(0.7)) {
            let (r, i) = self.rng.pick(&recs).clone();
            (Expr::Var(r), i)
        } else {
            // A new record.
            let i = *self.rng.pick(&own);
            let mut inits = Vec::new();
            for (f, t) in self.prog.structs[i].fields.clone() {
                let e = self.field_init(ctx, i, &f, &t, self.cfg.max_expr_depth);
                inits.push((f, e));
            }
            (Expr::StructInit(i, inits, None), i)
        };
        let d = self.fresh("d");
        self.declare(ctx, &d, Ty::DynRecord(j), false);
        Stmt::Let(d, Ty::DynRecord(j), Expr::DynCast(Box::new(src)))
    }

    fn storage_stmt(&mut self, ctx: &mut Ctx) -> Stmt {
        let ed = self.cfg.max_expr_depth;
        let s = *self.rng.pick(&self.own_storage());
        let ty = self.prog.storage[s].ty.clone();
        let op = if self.prog.storage[s].vector {
            match self.rng.weighted(&[35, 15, 20, 10, 10]) {
                0 => StorageOp::Push(s, self.expr(ctx, &ty, ed)),
                1 => {
                    let i = self.expr(ctx, &Ty::Int(IntTy::U32), 2);
                    StorageOp::Set(s, i, self.expr(ctx, &ty, ed))
                }
                2 => {
                    let x = self.fresh("v");
                    self.declare(ctx, &x, Ty::Optional(Box::new(ty)), true);
                    StorageOp::Pop(x, s)
                }
                3 => {
                    let i = self.expr(ctx, &Ty::Int(IntTy::U32), 2);
                    let x = self.fresh("v");
                    self.declare(ctx, &x, ty, true);
                    StorageOp::SwapRemove(x, s, i)
                }
                _ => StorageOp::Clear(s),
            }
        } else if self.rng.chance(0.8) {
            StorageOp::Assign(s, self.expr(ctx, &ty, ed))
        } else {
            StorageOp::Clear(s)
        };
        ctx.writes += op.writes() * ctx.loop_mult.max(1);
        Stmt::Storage(op)
    }

    fn stmt_if(&mut self, ctx: &mut Ctx, depth: u32) -> Stmt {
        if ctx.in_final {
            ctx.branches += ctx.loop_mult.max(1);
        }
        let c = self.expr(ctx, &Ty::Bool, self.cfg.max_expr_depth);
        let n = self.rng.range(1, 2);
        ctx.cond_level += 1;
        let then = self.block(ctx, depth + 1, n, false);
        let otherwise = if self.rng.chance(0.5) {
            Some(self.block(ctx, depth + 1, 1, false))
        } else {
            None
        };
        ctx.cond_level -= 1;
        Stmt::If(c, then, otherwise)
    }

    fn assign(&mut self, ctx: &mut Ctx, place: Place, ty: &Ty) -> Stmt {
        use BinOp::*;
        let ed = self.cfg.max_expr_depth;
        let compound = match ty {
            Ty::Int(_) if self.rng.chance(0.45) => {
                let op = *self.rng.pick(&[Add, Sub, Mul, Div, Rem, Pow, Shl, Shr, BitAnd, BitOr, Xor]);
                Some(if self.raw() { op } else { op.total_version(ty).unwrap_or(op) })
            }
            Ty::Field if self.rng.chance(0.3) => {
                let mut ops = vec![Add, Sub, Mul];
                if self.cfg.on("field_compound") {
                    ops.extend([Div, Pow]);
                }
                let op = *self.rng.pick(&ops);
                // `/=` halts on zero: only in raw form.
                Some(if op == Div && !self.raw() { Mul } else { op })
            }
            Ty::Group if self.rng.chance(0.3) => Some(*self.rng.pick(&[Add, Sub])),
            Ty::Scalar if self.rng.chance(0.3) => Some(Add),
            Ty::Bool if self.cfg.on("bool_compound") && self.rng.chance(0.35) => {
                Some(*self.rng.pick(&[And, Or, BitAnd, BitOr, Xor]))
            }
            _ => None,
        };
        match compound {
            Some(op) => {
                let magnitude = op.rhs_is_magnitude(ty);
                let rhs_ty = if magnitude { Ty::Int(*self.rng.pick(&IntTy::MAGNITUDE)) } else { ty.clone() };
                // An exponent or shift amount never takes the expected type.
                let mut e = if magnitude || matches!(op, Pow | PowW) {
                    self.expr(ctx, &rhs_ty, ed)
                } else {
                    self.texpr(ctx, &rhs_ty, ed)
                };
                if matches!(op, Pow | PowW) && matches!(rhs_ty, Ty::Int(_)) {
                    e = self.bin(BitAnd, &rhs_ty, e, Expr::Lit(Lit::Int(int_of(&rhs_ty), Int::new(false, 3))));
                }
                Stmt::Assign(place, Some((op, ty.clone())), e)
            }
            None => Stmt::Assign(place, None, self.texpr(ctx, ty, ed)),
        }
    }

    // -----------------------------------------------------------------------
    // Functions
    // -----------------------------------------------------------------------

    fn params(&mut self, ctx: &mut Ctx, n: u32, modes: bool) -> Vec<Param> {
        (0..n)
            .map(|_| {
                let name = self.fresh("p");
                let insts = self.insts();
                let ty = if self.inst_params && !insts.is_empty() && self.rng.chance(0.2) {
                    Ty::Struct(*self.rng.pick(&insts))
                } else if !modes && self.signature_opts() && self.rng.chance(0.15) {
                    self.opt_ty()
                } else {
                    self.rand_ty(1)
                };
                let mode = if modes { *self.rng.pick(&[Mode::None, Mode::Public, Mode::Private]) } else { Mode::None };
                self.declare(ctx, &name, ty.clone(), true);
                Param { name, ty, mode }
            })
            .collect()
    }

    fn helper(&mut self, index: usize) -> Func {
        let mut ctx = Ctx {
            scopes: vec![self.base_scope()],
            allow_return: true,
            helper_limit: index,
            loop_mult: 1,
            in_helper: true,
            ..Default::default()
        };
        let n_params = self.rng.range(0, 4);
        self.inst_params = !self.in_library;
        let params = self.params(&mut ctx, n_params, false);
        self.inst_params = false;
        let insts = if self.in_library { vec![] } else { self.insts() };
        let rets: Vec<(Ty, Mode)> = (0..self.rng.range(1, 3))
            .map(|_| {
                let t = if !insts.is_empty() && self.rng.chance(0.12) {
                    Ty::Struct(*self.rng.pick(&insts))
                } else if self.signature_opts() && self.rng.chance(0.12) {
                    self.opt_ty()
                } else {
                    self.rand_ty(1)
                };
                (t, Mode::None)
            })
            .collect();
        ctx.rets = rets.iter().map(|(t, _)| t.clone()).collect();
        let n = self.rng.range(2, self.cfg.max_stmts);
        let body = self.block(&mut ctx, 0, n, true);
        Func { kind: FnKind::Regular, name: format!("h{index}"), is_entry: false, generic: false, cparam: None, params, rets, body, final_block: None }
    }

    /// `view fn vK(...)`: a read-only query (mappings, storage, chain context, regular helpers).
    /// Its inputs and outputs are like an entry's, without modes; it has cases of its own.
    fn view(&mut self, index: usize) -> Func {
        let mut ctx = Ctx {
            scopes: vec![self.base_scope()],
            allow_return: true,
            helper_limit: self.prog.helpers.iter().take_while(|f| f.kind == FnKind::Regular).count(),
            loop_mult: 1,
            in_final: true,
            in_view: true,
            ..Default::default()
        };
        let params: Vec<Param> = (0..self.rng.range(1, 4))
            .map(|_| {
                let name = self.fresh("p");
                let ty = self.rand_ty(1);
                self.declare(&mut ctx, &name, ty.clone(), true);
                Param { name, ty, mode: Mode::None }
            })
            .collect();
        let rets: Vec<(Ty, Mode)> = (0..self.rng.range(1, 3)).map(|_| (self.rand_ty(1), Mode::None)).collect();
        ctx.rets = rets.iter().map(|(t, _)| t.clone()).collect();
        let n = self.rng.range(2, self.cfg.max_stmts);
        let body = self.block(&mut ctx, 0, n, true);
        Func { kind: FnKind::View, name: format!("v{index}"), is_entry: false, generic: false, cparam: None, params, rets, body, final_block: None }
    }

    /// `final fn fK(...)`: on-chain code (mapping and storage reads and writes, chain context)
    /// that `final { }` blocks and later `final fn`s call.
    fn final_fn(&mut self, index: usize) -> Func {
        // A `final fn` may use up to 8 of its caller's writes and 12 of its `if`s.
        const BUDGET: u32 = 8;
        const BRANCH_BUDGET: u32 = 12;
        // And 6 of its view calls.
        const CALL_BUDGET: u32 = 6;
        let me = self.prog.helpers.len();
        let mut ctx = Ctx {
            scopes: vec![self.base_scope()],
            allow_return: true,
            helper_limit: self.prog.helpers.iter().take_while(|f| f.kind == FnKind::Regular).count(),
            final_limit: me,
            loop_mult: 1,
            in_final: true,
            writes: MAX_WRITES - BUDGET,
            branches: MAX_BRANCHES - BRANCH_BUDGET,
            calls: MAX_CALLS - CALL_BUDGET,
            ..Default::default()
        };
        let n_params = self.rng.range(0, 4);
        let params = self.params(&mut ctx, n_params, false);
        let rets: Vec<(Ty, Mode)> = (0..self.rng.range(0, 3))
            .map(|_| {
                let t = if self.signature_opts() && self.rng.chance(0.12) { self.opt_ty() } else { self.rand_ty(1) };
                (t, Mode::None)
            })
            .collect();
        ctx.rets = rets.iter().map(|(t, _)| t.clone()).collect();
        let n = self.rng.range(2, self.cfg.max_stmts);
        let body = self.block(&mut ctx, 0, n, !rets.is_empty());
        let writes = ctx.writes - (MAX_WRITES - BUDGET);
        let branches = ctx.branches - (MAX_BRANCHES - BRANCH_BUDGET);
        let calls = ctx.calls - (MAX_CALLS - CALL_BUDGET);
        Func {
            kind: FnKind::Final { writes, branches, calls },
            name: format!("f{index}"),
            is_entry: false,
            generic: false, cparam: None,
            params,
            rets,
            body,
            final_block: None,
        }
    }

    /// `fn gK::[N: u32](xs: [T; N], a: T) -> T`: folds `xs` with a loop over `0..N`.
    /// `fn cK::[C: T](...)`: a helper with a value const parameter, which its body reads like an
    /// immutable variable.
    fn const_generic_helper(&mut self, index: usize) -> Func {
        let gs = if self.cfg.on("group_scalar") { 2 } else { 0 };
        let address = if self.cfg.on("address") { 2 } else { 0 };
        let cty = match self.rng.weighted(&[12, 3, 3, gs, gs, address]) {
            0 => Ty::Int(self.rand_int_ty()),
            1 => Ty::Bool,
            2 => Ty::Field,
            3 => Ty::Group,
            4 => Ty::Scalar,
            _ => Ty::Address,
        };
        let mut ctx = Ctx {
            scopes: vec![self.base_scope()],
            allow_return: true,
            helper_limit: index,
            loop_mult: 1,
            in_helper: true,
            ..Default::default()
        };
        ctx.scopes[0].push(Var { name: "C".into(), ty: cty.clone(), mutable: false, level: 0, konst: false });
        let n_params = self.rng.range(1, 4);
        let params = self.params(&mut ctx, n_params, false);
        let ret = if self.rng.chance(0.5) { cty.clone() } else { self.rand_ty(1) };
        ctx.rets = vec![ret.clone()];
        // Short: each call with another constant is a separate copy, inlined.
        let n = self.rng.range(1, 6.min(self.cfg.max_stmts));
        let body = self.block(&mut ctx, 0, n, true);
        Func {
            kind: FnKind::Regular,
            name: format!("c{index}"),
            is_entry: false,
            generic: true,
            cparam: Some(cty),
            params,
            rets: vec![(ret, Mode::None)],
            body,
            final_block: None,
        }
    }

    fn generic_helper(&mut self, index: usize) -> Func {
        let elem = self.rand_scalar_ty();
        let mut ctx = Ctx {
            scopes: vec![self.base_scope()],
            allow_return: false,
            helper_limit: index,
            loop_mult: 1,
            rets: vec![elem.clone()],
            in_helper: true,
            ..Default::default()
        };
        let xs = self.fresh("xs");
        let a = self.fresh("a");
        ctx.scopes[0].push(Var {
            name: xs.clone(),
            ty: Ty::Array(Box::new(elem.clone()), Len::Param),
            mutable: false,
            level: 0,
            konst: false,
        });
        self.declare(&mut ctx, &a, elem.clone(), true);
        let acc = self.fresh("acc");
        let mut body = vec![Stmt::Let(acc.clone(), elem.clone(), Expr::Var(a.clone()))];
        self.declare(&mut ctx, &acc, elem.clone(), true);

        let i = self.fresh("k");
        ctx.loops.push(LoopVar { name: i.clone(), ty: IntTy::U32, hi: Bound::Param });
        ctx.loop_mult = 4;
        ctx.scopes.push(vec![Var { name: i.clone(), ty: Ty::Int(IntTy::U32), mutable: false, level: 0, konst: false }]);
        let n = self.rng.range(0, 2);
        let mut loop_body = self.block(&mut ctx, 1, n, false);
        // Always fold the element into the accumulator.
        let x = Expr::Index(Box::new(Expr::Var(xs.clone())), Box::new(Expr::Var(i.clone())));
        let op = match &elem {
            Ty::Bool => *self.rng.pick(&[BinOp::And, BinOp::Or, BinOp::Xor]),
            Ty::Field => *self.rng.pick(&[BinOp::Add, BinOp::Mul, BinOp::Sub]),
            _ => {
                let op = *self.rng.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Xor, BinOp::BitOr]);
                if self.raw() { op } else { op.total_version(&elem).unwrap_or(op) }
            }
        };
        let folded = self.bin(op, &elem, Expr::Var(acc.clone()), x);
        loop_body.push(Stmt::Assign(Place { var: acc.clone(), path: vec![] }, None, folded));
        ctx.scopes.pop();
        ctx.loops.pop();
        body.push(Stmt::For { var: i, ty: IntTy::U32, lo: 0, hi: Bound::Param, body: loop_body });
        body.push(Stmt::Return(vec![Expr::Var(acc)]));
        Func {
            kind: FnKind::Regular,
            name: format!("g{index}"),
            is_entry: false,
            generic: true, cparam: None,
            params: vec![
                Param { name: xs, ty: Ty::Array(Box::new(elem.clone()), Len::Param), mode: Mode::None },
                Param { name: a, ty: elem.clone(), mode: Mode::None },
            ],
            rets: vec![(elem, Mode::None)],
            body,
            final_block: None,
        }
    }

    fn entry(&mut self, index: usize) -> Func {
        let ext_finals = self.prog.imports.iter().any(|i| i.entries.iter().any(|f| f.rets.contains(&Ty::Final)));
        let has_final = (!self.own_maps().is_empty() || !self.own_storage().is_empty() || ext_finals)
            && self.rng.chance(self.cfg.final_prob);
        let mut ctx = Ctx {
            scopes: vec![self.base_scope()],
            in_entry: true,
            can_run_finals: has_final,
            allow_return: !has_final,
            helper_limit: self.prog.helpers.len(),
            loop_mult: 1,
            ..Default::default()
        };
        let n_params = self.rng.range(1, 5);
        self.inst_params = true;
        let mut params = self.params(&mut ctx, n_params, true);
        self.inst_params = false;
        // A record input (only callable from another program, which passes a record this
        // program output).
        let records = self.records();
        if self.record_inputs && !records.is_empty() && self.rng.chance(0.5) {
            let name = self.fresh("r");
            let ty = Ty::Struct(*self.rng.pick(&records));
            self.declare(&mut ctx, &name, ty.clone(), true);
            params.insert(0, Param { name, ty, mode: Mode::None });
        }
        let n_rets = if has_final {
            self.rng.range(0, 2)
        } else if self.cfg.on("void_entries") && self.rng.chance(0.15) {
            0
        } else {
            self.rng.range(1, 3)
        };
        let records = self.records();
        let rets: Vec<(Ty, Mode)> = (0..n_rets)
            .map(|_| {
                if !records.is_empty() && self.rng.chance(if self.record_inputs { 0.5 } else { 0.3 }) {
                    // A record output has no visibility mode.
                    (Ty::Struct(*self.rng.pick(&records)), Mode::None)
                } else {
                    (self.rand_ty(1), *self.rng.pick(&[Mode::None, Mode::Public, Mode::Private]))
                }
            })
            .collect();
        ctx.rets = rets.iter().map(|(t, _)| t.clone()).collect();
        let n = self.rng.range(2, self.cfg.max_stmts);

        // Generate the body without popping the top-level scope, so that its variables can be
        // captured by the `final { }` block.
        ctx.scopes.push(Vec::new());
        let mut body = Vec::new();
        for _ in 0..n {
            if let Some(s) = self.stmt(&mut ctx, 0) {
                body.push(s);
            }
        }
        let final_block = has_final.then(|| {
            // Capture a few of the variables in scope (each captured variable becomes a
            // finalize input; Aleo allows at most 16).
            let mut captured: Vec<Var> = Vec::new();
            // Constants are not captured: the global ones are in scope anyway.
            // Records cannot be captured either.
            let structs = &self.prog.structs;
            let has_record = |t: &Ty| -> bool {
                fn go(t: &Ty, s: &[StructDef]) -> bool {
                    match t {
                        Ty::Struct(i) => s[*i].is_record,
                        Ty::DynRecord(_) => true,
                        Ty::Array(e, _) | Ty::Optional(e) => go(e, s),
                        _ => false,
                    }
                }
                go(t, structs)
            };
            let vars: Vec<Var> = ctx
                .vars()
                .filter(|v| !v.konst && !has_record(&v.ty) && v.ty != Ty::Final)
                // An element of a tuple bound whole (`t.0`) is not a variable of its own.
                .filter(|v| !v.name.contains('.'))
                .cloned()
                .collect();
            for v in vars {
                if captured.len() < 5 && self.rng.chance(0.5) {
                    captured.push(Var { name: v.name.clone(), ty: v.ty.clone(), mutable: false, level: 0, konst: false });
                }
            }
            let regular = self.prog.helpers.iter().take_while(|f| f.kind == FnKind::Regular).count();
            let mut fctx = Ctx {
                scopes: vec![self.base_scope(), captured],
                in_final: true,
                helper_limit: if self.cfg.on("final_calls") { regular } else { 0 },
                final_limit: self.prog.helpers.len(),
                loop_mult: 1,
                ..Default::default()
            };
            let n = self.rng.range(2, 5);
            // Every `Final` from an external call is run, once, first.
            let mut body: Vec<Stmt> = ctx.finals.iter().map(|f| Stmt::RunFinal(f.clone())).collect();
            body.extend(self.block(&mut fctx, 0, n, false));
            FinalBlock { body }
        });
        body.push(self.ret(&mut ctx));
        ctx.scopes.pop();
        Func { kind: FnKind::Regular, name: format!("e{index}"), is_entry: true, generic: false, cparam: None, params, rets, body, final_block }
    }
}

/// A uniformly random field value below 2^252.
fn random_field(rng: &mut Rng) -> FieldLit {
    FieldLit::from_limbs([rng.next_u64(), rng.next_u64(), rng.next_u64(), rng.next_u64()])
}

fn int_of(ty: &Ty) -> IntTy {
    match ty {
        Ty::Int(t) => *t,
        _ => unreachable!(),
    }
}

/// Converts a readable place expression into an assignable place.
fn to_place(e: Expr) -> Place {
    let mut path = Vec::new();
    let mut cur = e;
    loop {
        match cur {
            Expr::Var(var) => {
                path.reverse();
                return Place { var, path };
            }
            Expr::Index(base, idx) => {
                path.push(Access::Index(*idx));
                cur = *base;
            }
            Expr::Member(base, f) => {
                path.push(Access::Field(f));
                cur = *base;
            }
            _ => unreachable!("not a place"),
        }
    }
}

/// Random input values for a parameter, as Aleo literals. Biased towards edge values.
pub fn input_value(rng: &mut Rng, cfg: &Config, prog: &Program, ty: &Ty) -> String {
    let mut g = InputGen { rng, wide_fields: cfg.on("wide_fields") };
    g.value(prog, ty)
}

struct InputGen<'a> {
    rng: &'a mut Rng,
    wide_fields: bool,
}

impl InputGen<'_> {
    fn value(&mut self, prog: &Program, ty: &Ty) -> String {
        match ty {
            Ty::Bool => self.rng.chance(0.5).to_string(),
            Ty::Int(t) => {
                let v = match self.rng.weighted(&[10, 10, 25, 8, 8, 4, 6, 15, 14]) {
                    0 => Int::ZERO,
                    1 => Int::ONE,
                    2 => Int::new(false, self.rng.range(2, 16) as u128),
                    3 => Int::max(*t),
                    4 => Int::min(*t),
                    5 => Int::new(false, Int::max(*t).mag - 1),
                    6 if t.signed() => Int::new(true, self.rng.range(1, 16) as u128),
                    7 => Int::from_bits(*t, self.rng.next_u128()),
                    _ => Int::from_bits(*t, self.rng.range(16, 200) as u128),
                };
                assert!(v.in_range(*t), "input {v:?} out of range for {t:?}");
                Lit::Int(*t, v).to_string()
            }
            Ty::Field => {
                let wide = if self.wide_fields { 12 } else { 0 };
                Lit::Field(match self.rng.weighted(&[10, 10, 20, 5, wide]) {
                    0 => FieldLit::Small(0),
                    1 => FieldLit::Small(1),
                    2 => FieldLit::Small(self.rng.next_u64() as u128),
                    3 => FieldLit::Max,
                    _ => random_field(self.rng),
                })
                .to_string()
            }
            Ty::Array(e, Len::N(n)) => {
                let items: Vec<String> = (0..*n).map(|_| self.value(prog, e)).collect();
                format!("[{}]", items.join(", "))
            }
            Ty::Struct(si) => {
                let items: Vec<String> =
                    prog.structs[*si].fields.iter().map(|(f, t)| format!("{f}: {}", self.value(prog, t))).collect();
                format!("{{ {} }}", items.join(", "))
            }
            Ty::Address => ADDRESSES[self.rng.below(ADDRESSES.len())].to_string(),
            Ty::Group => if self.rng.chance(0.4) { "0group" } else { GROUP_GEN }.to_string(),
            Ty::Scalar => match self.rng.weighted(&[3, 3, 4, 2, 4]) {
                0 => "0scalar".to_string(),
                1 => "1scalar".to_string(),
                2 => format!("{}scalar", self.rng.range(2, 1000)),
                3 => SCALAR_MAX.to_string(),
                _ => format!("{}scalar", self.rng.next_u128()),
            },
            // Mostly the signature that verifies (see `Gen::verify`).
            Ty::Signature => SIGNATURES[if self.rng.chance(0.5) { 0 } else { self.rng.below(SIGNATURES.len()) }].to_string(),
            Ty::Array(_, Len::Param) => unreachable!(),
            Ty::Optional(_) | Ty::Final | Ty::DynRecord(_) => unreachable!("entries take no optionals, `Final`s or `dyn record`s"),
        }
    }
}

/// Whether statements write a `storage` variable.
fn uses_storage(body: &[Stmt]) -> bool {
    body.iter().any(|st| match st {
        Stmt::Storage(_) => true,
        Stmt::If(_, t, o) => uses_storage(t) || o.as_deref().is_some_and(uses_storage),
        Stmt::For { body, .. } => uses_storage(body),
        _ => false,
    })
}
