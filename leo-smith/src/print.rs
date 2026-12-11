//! Prints the generator AST as Leo source, and counts which language features it uses.

use crate::ast::*;
use std::{collections::BTreeMap, fmt::Write as _};

pub struct Printer<'p> {
    prog: &'p Program,
    out: String,
    indent: usize,
    /// How many times each language feature appears in the program.
    pub features: BTreeMap<String, usize>,
    /// Printing a `final { }` block.
    in_final: bool,
    /// The module being printed (index into `Program::modules`); `None` for the program's root.
    module: Option<usize>,
    /// The program's own global consts, by name.
    consts: BTreeMap<String, usize>,
}

impl<'p> Printer<'p> {
    pub fn new(prog: &'p Program) -> Self {
        let consts = prog.consts.iter().enumerate().filter(|(_, c)| !c.0.contains("::")).map(|(i, c)| (c.0.clone(), i)).collect();
        Printer {
            prog,
            out: String::new(),
            indent: 0,
            features: BTreeMap::new(),
            in_final: false,
            module: None,
            consts,
        }
    }

    fn count(&mut self, f: impl Into<String>) {
        *self.features.entry(f.into()).or_default() += 1;
    }

    fn line(&mut self, s: &str) {
        for _ in 0..if s.is_empty() { 0 } else { self.indent } {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    pub fn ty(&mut self, t: &Ty) -> String {
        match t {
            Ty::Bool => "bool".into(),
            Ty::Int(i) => i.name().into(),
            Ty::Field => "field".into(),
            Ty::Array(e, Len::N(n)) => format!("[{}; {n}]", self.ty(e)),
            Ty::Array(e, Len::Param) => format!("[{}; N]", self.ty(e)),
            Ty::Struct(i) => match &self.prog.structs[*i].external {
                Some(p) => format!("{p}::{}", self.prog.structs[*i].name),
                None => self.struct_name(*i),
            },
            Ty::Final => "Final".into(),
            Ty::Address => "address".into(),
            Ty::Group => "group".into(),
            Ty::Scalar => "scalar".into(),
            Ty::Signature => "signature".into(),
            Ty::DynRecord(_) => "dyn record".into(),
            Ty::Optional(t) => format!("{}?", self.ty(t)),
        }
    }

    fn mode(m: Mode) -> &'static str {
        match m {
            Mode::None => "",
            Mode::Public => "public ",
            Mode::Private => "private ",
        }
    }

    fn map_name(&mut self, m: usize) -> String {
        let m = &self.prog.mappings[m];
        if is_dynamic(&m.external) {
            self.count("expr.dyn_read");
        }
        match &m.external {
            Some(p) => format!("{}::{}", self.owner(p), m.name),
            None if self.module.is_some() => format!("{}::{}", self.prog.name, m.name),
            None => m.name.clone(),
        }
    }

    /// An imported program's name, or an access through an interface (`J0@('p')`). In a
    /// module, an interface that this program declares is named by path (`p.aleo::J0`).
    fn owner(&self, p: &str) -> String {
        let iface = p.split('@').next().unwrap_or(p);
        if self.module.is_some() && is_dynamic(&Some(p.to_string())) && self.prog.interfaces.iter().any(|i| i.name == iface) {
            format!("{}::{p}", self.prog.name)
        } else {
            p.to_string()
        }
    }

    fn storage_name(&self, s: usize) -> String {
        let s = &self.prog.storage[s];
        match &s.external {
            Some(p) => format!("{}::{}", self.owner(p), s.name),
            None => s.name.clone(),
        }
    }

    /// How the code being printed names one of the program's own items: by its name in its own
    /// module, by its path from the root (`m0::f`) at the root, and by its path from the
    /// program (`p.aleo::m0::f`, `p.aleo::f`) in another module.
    fn item_path(&mut self, item: Item, name: &str) -> String {
        if Self::lib_name(self.prog, name).is_some() {
            return name.to_string();
        }
        let m = self.prog.placed.get(&item).copied();
        match (self.module, m) {
            (None, None) => name.to_string(),
            (None, Some(m)) => {
                self.count("expr.module_path");
                format!("{}::{name}", self.prog.modules[m])
            }
            (Some(cur), Some(m)) if cur == m => name.to_string(),
            (Some(_), Some(m)) => {
                self.count("expr.module_path_absolute");
                format!("{}::{}::{name}", self.prog.name, self.prog.modules[m])
            }
            (Some(_), None) => {
                self.count("expr.module_path_absolute");
                format!("{}::{name}", self.prog.name)
            }
        }
    }

    /// `export ` for an item that other modules can name: every item, once the program has modules.
    fn export(&self) -> &'static str {
        if self.prog.modules.is_empty() { "" } else { "export " }
    }

    /// A library item's unqualified name, or `None` for the program's own items.
    fn lib_name<'n>(p: &Program, name: &'n str) -> Option<&'n str> {
        let lib = p.library.as_ref()?;
        name.strip_prefix(lib.as_str())?.strip_prefix("::")
    }

    /// A struct's name; an instantiation of a generic struct is `W::[n]`.
    fn struct_name(&mut self, i: usize) -> String {
        let s = &self.prog.structs[i];
        match s.generic {
            Generic::Inst(t, n) => format!("{}::[{n}]", self.item_path(Item::Struct(t), &s.name)),
            _ => self.item_path(Item::Struct(i), &s.name),
        }
    }

    fn struct_def(&mut self, s: &StructDef) {
        self.count("struct");
        if s.generic == Generic::Template {
            self.count("struct.generic");
        }
        if s.fields.iter().any(|(_, t)| matches!(t, Ty::Optional(_)) || matches!(t, Ty::Array(e, _) if matches!(**e, Ty::Optional(_)))) {
            self.count("struct.optional_field");
        }
        let header = match Self::lib_name(self.prog, &s.name) {
            Some(n) => format!("export struct {n} {{"),
            None if s.generic == Generic::Template => format!("{}struct {}::[N: u32] {{", self.export(), s.name),
            None => format!("{}struct {} {{", self.export(), s.name),
        };
        self.line(&header);
        self.indent += 1;
        for (f, t) in &s.fields {
            let l = format!("{f}: {},", self.ty(t));
            self.line(&l);
        }
        self.indent -= 1;
        self.line("}");
        self.line("");
    }

    pub fn program(mut self) -> (String, BTreeMap<String, usize>) {
        let p = self.prog;
        // The library, a section of its own before the program.
        if let Some(lib) = &p.library {
            self.line(&format!("// --- library: {lib} --- //"));
            self.line("");
            for (name, ty, e) in &p.consts {
                let Some(n) = Self::lib_name(self.prog, name) else { continue };
                self.count("const");
                self.count("decl.const_library");
                let l = format!("export const {n}: {} = {};", self.ty(ty), self.expr(e));
                self.line(&l);
            }
            for s in &p.structs {
                if Self::lib_name(self.prog, &s.name).is_some() {
                    self.count("struct.library");
                    self.struct_def(s);
                }
            }
            for f in &p.helpers {
                if Self::lib_name(self.prog, &f.name).is_none() {
                    continue;
                }
                self.count(if f.generic { "fn.generic_library" } else { "fn.library" });
                self.func(f);
                self.line("");
            }
            self.line("// --- Next Program --- //");
            self.line("");
        }
        for i in &p.imports {
            self.count("import");
            self.line(&format!("import {};", i.name));
        }
        if !p.imports.is_empty() {
            self.line("");
        }
        for i in &p.interfaces {
            self.count(if i.export { "interface" } else { "interface.local" });
            let export = if i.export { "export " } else { self.export() };
            self.line(&format!("{export}interface {} {{", i.name));
            self.indent += 1;
            for r in &i.records {
                self.line(&format!("record {r};"));
            }
            for (name, k, v) in &i.mappings {
                let l = format!("mapping {name}: {} => {};", self.ty(k), self.ty(v));
                self.line(&l);
            }
            for (name, t, vector) in &i.storage {
                let l = if *vector { format!("storage {name}: [{}];", self.ty(t)) } else { format!("storage {name}: {};", self.ty(t)) };
                self.line(&l);
            }
            for f in &i.fns {
                let params: Vec<String> =
                    f.params.iter().map(|p| format!("{}{}: {}", Self::mode(p.mode), p.name, self.ty(&p.ty))).collect();
                let mut rets: Vec<String> = f.rets.iter().map(|(t, m)| format!("{}{}", Self::mode(*m), self.ty(t))).collect();
                if f.is_final {
                    rets.push("Final".into());
                }
                let ret = match rets.len() {
                    0 => String::new(),
                    1 => format!(" -> {}", rets[0]),
                    _ => format!(" -> ({})", rets.join(", ")),
                };
                self.line(&format!("fn {}({}){ret};", f.name, params.join(", ")));
            }
            self.indent -= 1;
            self.line("}");
            self.line("");
        }
        self.items(None);
        if p.implements.is_empty() {
            self.line(&format!("program {} {{", p.name));
        } else {
            self.line(&format!("program {}: {} {{", p.name, p.implements.join(" + ")));
        }
        self.indent += 1;
        for s in p.structs.iter().filter(|s| s.is_record && s.external.is_none()) {
            self.count("record");
            self.line(&format!("record {} {{", s.name));
            self.indent += 1;
            for (f, t) in &s.fields {
                let l = format!("{f}: {},", self.ty(t));
                self.line(&l);
            }
            self.indent -= 1;
            self.line("}");
            self.line("");
        }
        for s in p.storage.iter().filter(|s| s.external.is_none()) {
            self.count("storage");
            let l = if s.vector {
                self.count("storage.vector");
                format!("storage {}: [{}];", s.name, self.ty(&s.ty))
            } else {
                format!("storage {}: {};", s.name, self.ty(&s.ty))
            };
            self.line(&l);
        }
        if p.storage.iter().any(|s| s.external.is_none()) {
            self.line("");
        }
        for m in p.mappings.iter().filter(|m| m.external.is_none()) {
            self.count("mapping");
            if !m.key.is_scalar() {
                self.count("mapping.aggregate_key");
            }
            let l = format!("mapping {}: {} => {};", m.name, self.ty(&m.key), self.ty(&m.value));
            self.line(&l);
        }
        if p.mappings.iter().any(|m| m.external.is_none()) {
            self.line("");
        }
        // `final fn`s, in the program block (where the mappings and storage are in scope).
        for (i, f) in p.helpers.iter().enumerate() {
            if f.kind == FnKind::Regular || p.placed.contains_key(&Item::Helper(i)) {
                continue;
            }
            self.count("fn.final");
            self.func(f);
            self.line("");
        }
        for f in &p.entries {
            self.count(if f.final_block.is_some() { "fn.entry_with_final" } else { "fn.entry" });
            if f.final_block.is_none() && f.rets.is_empty() {
                self.count("fn.entry_void");
            }
            self.func(f);
            self.line("");
        }
        for f in &p.views {
            self.count("fn.view");
            self.func(f);
            self.line("");
        }
        match &p.constructor {
            Constructor::NoUpgrade => {
                self.line("@noupgrade");
                self.line("constructor() {}");
            }
            Constructor::Admin(a) => {
                self.count("constructor.admin");
                self.line(&format!("@admin(address = \"{}\")", ADDRESSES[*a as usize]));
                self.line("constructor() {}");
            }
            Constructor::Checksum { mapping, key } => {
                self.count("constructor.checksum");
                self.line(&format!("@checksum(mapping = \"{mapping}\", key = \"{key}\")"));
                self.line("constructor() {}");
            }
            Constructor::Custom(body) => {
                self.count("constructor.custom");
                self.line("@custom");
                self.line("constructor() {");
                self.indent += 1;
                for s in body {
                    self.stmt(s);
                }
                self.indent -= 1;
                self.line("}");
            }
        }
        self.indent -= 1;
        self.line("}");
        self.modules();
        (self.out, self.features)
    }

    /// The consts, structs and helpers declared in a module (`Some`) or at the program's root
    /// (`None`; its `final fn`s are printed in the program block).
    fn items(&mut self, module: Option<usize>) {
        let p = self.prog;
        let here = |item: Item| p.placed.get(&item).copied() == module;
        let consts: Vec<usize> = (0..p.consts.len()).filter(|&i| Self::lib_name(p, &p.consts[i].0).is_none() && here(Item::Const(i))).collect();
        for &i in &consts {
            let (name, ty, e) = &p.consts[i];
            self.count("const");
            self.count("decl.const_global");
            let l = format!("{}const {name}: {} = {};", self.export(), self.ty(ty), self.expr(e));
            self.line(&l);
        }
        if !consts.is_empty() {
            self.line("");
        }
        for (i, s) in p.structs.iter().enumerate() {
            if !s.is_record && Self::lib_name(p, &s.name).is_none() && !matches!(s.generic, Generic::Inst(..)) && here(Item::Struct(i)) {
                self.struct_def(s);
            }
        }
        for (i, f) in p.helpers.iter().enumerate() {
            if Self::lib_name(p, &f.name).is_some() || !here(Item::Helper(i)) {
                continue;
            }
            match f.kind {
                FnKind::Regular => self.count(if f.generic { "fn.generic_helper" } else { "fn.helper" }),
                FnKind::Final { .. } if module.is_some() => self.count("fn.final"),
                _ => continue,
            }
            self.func(f);
            self.line("");
        }
    }

    /// The module files, after the program: `// --- Next Module: m0/sub.leo --- //`.
    fn modules(&mut self) {
        for m in 0..self.prog.modules.len() {
            if !self.prog.placed.values().any(|&k| k == m) {
                continue;
            }
            self.count("decl.module");
            if self.prog.modules[m].contains("::") {
                self.count("decl.module_nested");
            }
            self.line("");
            self.line(&format!("// --- Next Module: {}.leo --- //", self.prog.modules[m].replace("::", "/")));
            self.line("");
            self.module = Some(m);
            self.items(Some(m));
            self.module = None;
        }
    }

    fn func(&mut self, f: &Func) {
        if let Some(a) = self.prog.annotations.get(&f.name) {
            self.count(if *a == "@no_inline" { "fn.no_inline" } else { "fn.inline" });
            self.line(a);
        }
        let params: Vec<String> =
            f.params.iter().map(|p| format!("{}{}: {}", Self::mode(p.mode), p.name, self.ty(&p.ty))).collect();
        let mut rets: Vec<String> = f.rets.iter().map(|(t, m)| format!("{}{}", Self::mode(*m), self.ty(t))).collect();
        if f.final_block.is_some() {
            rets.push("Final".into());
        }
        let ret = match rets.len() {
            0 => String::new(),
            1 => format!(" -> {}", rets[0]),
            _ => format!(" -> ({})", rets.join(", ")),
        };
        let generic = match &f.cparam {
            Some(t) => format!("::[C: {}]", self.ty(t)),
            None if f.generic => "::[N: u32]".to_string(),
            None => String::new(),
        };
        let kind = match f.kind {
            FnKind::Regular => "",
            FnKind::Final { .. } => "final ",
            FnKind::View => "view ",
        };
        let (export, name) = match Self::lib_name(self.prog, &f.name) {
            Some(n) => ("export ", n),
            // Root `final fn`s are printed in the program block; the rest can be exported.
            None if (f.kind == FnKind::Regular && !f.is_entry) || self.module.is_some() => (self.export(), f.name.as_str()),
            None => ("", f.name.as_str()),
        };
        self.line(&format!("{export}{kind}fn {name}{generic}({}){ret} {{", params.join(", ")));
        self.indent += 1;
        let last = f.body.len().saturating_sub(1);
        for (i, s) in f.body.iter().enumerate() {
            match (&f.final_block, s) {
                (Some(fb), Stmt::Return(vals)) if i == last => self.final_return(vals, fb),
                _ => self.stmt(s),
            }
        }
        self.indent -= 1;
        self.line("}");
    }

    fn final_return(&mut self, vals: &[Expr], fb: &FinalBlock) {
        let mut items: Vec<String> = vals.iter().map(|e| self.expr(e)).collect();
        items.push("final {".into());
        let head = if items.len() == 1 { "return final {".to_string() } else { format!("return ({}", items.join(", ")) };
        self.line(&head);
        self.indent += 1;
        self.in_final = true;
        for s in &fb.body {
            self.stmt(s);
        }
        self.in_final = false;
        self.indent -= 1;
        self.line(if vals.is_empty() { "};" } else { "});" });
    }

    fn place(&mut self, p: &Place) -> String {
        let mut s = p.var.clone();
        for a in &p.path {
            match a {
                Access::Index(e) => {
                    let i = self.expr(e);
                    write!(s, "[{i}]").unwrap();
                }
                Access::Field(f) => write!(s, ".{f}").unwrap(),
            }
        }
        s
    }

    fn block(&mut self, stmts: &[Stmt]) {
        self.indent += 1;
        for s in stmts {
            self.stmt(s);
        }
        self.indent -= 1;
    }

    fn stmt(&mut self, s: &Stmt) {
        match s {
            Stmt::Let(n, t, e) => {
                self.count("stmt.let");
                let l = if self.prog.inferred.contains(n) {
                    self.count("stmt.let_inferred");
                    format!("let {n} = {};", self.expr(e))
                } else {
                    format!("let {n}: {} = {};", self.ty(t), self.expr(e))
                };
                self.line(&l);
            }
            Stmt::Const(n, t, e) => {
                self.count("const");
                self.count("stmt.const");
                let l = format!("const {n}: {} = {};", self.ty(t), self.expr(e));
                self.line(&l);
            }
            Stmt::LetTuple(names, e) => {
                self.count("stmt.let_tuple");
                // A tuple bound whole: its elements are named `t.0`, `t.1`, ...
                let l = match names[0].0.split_once('.') {
                    Some((t, _)) => {
                        self.count("stmt.let_tuple_whole");
                        if self.prog.inferred.contains(t) {
                            format!("let {t} = {};", self.expr(e))
                        } else {
                            let tys: Vec<String> = names.iter().map(|(_, ty)| self.ty(ty)).collect();
                            format!("let {t}: ({}) = {};", tys.join(", "), self.expr(e))
                        }
                    }
                    None => {
                        let ns: Vec<&str> = names.iter().map(|(n, _)| n.as_str()).collect();
                        format!("let ({}) = {};", ns.join(", "), self.expr(e))
                    }
                };
                self.line(&l);
            }
            Stmt::Assign(p, None, e) => {
                self.count(if p.path.is_empty() { "stmt.assign" } else { "stmt.assign_partial" });
                let l = format!("{} = {};", self.place(p), self.expr(e));
                self.line(&l);
            }
            Stmt::Assign(p, Some((op, ty)), e) => {
                let place = self.place(p);
                let rhs = self.expr(e);
                match op.compound() {
                    Some(tok) => {
                        self.count("stmt.assign_compound");
                        match ty {
                            Ty::Bool => self.count("stmt.assign_compound_bool"),
                            Ty::Field if matches!(op, BinOp::Div | BinOp::Pow) => self.count("stmt.assign_compound_field_div_pow"),
                            _ => {}
                        }
                        self.count(format!("op.{op:?}"));
                        self.line(&format!("{place} {tok} {rhs};"));
                    }
                    None => {
                        self.count("stmt.assign");
                        let v = self.bin_text(*op, Style::Method, ty, place.clone(), rhs);
                        self.line(&format!("{place} = {v};"));
                    }
                }
            }
            Stmt::If(c, then, otherwise) => {
                self.count("stmt.if");
                let c = self.expr(c);
                self.line(&format!("if {c} {{"));
                self.block(then);
                let mut otherwise = otherwise.as_ref();
                while let Some(o) = otherwise {
                    if let [Stmt::If(c2, t2, o2)] = o.as_slice() {
                        self.count("stmt.else_if");
                        let c2 = self.expr(c2);
                        self.line(&format!("}} else if {c2} {{"));
                        self.block(t2);
                        otherwise = o2.as_ref();
                    } else {
                        self.count("stmt.else");
                        self.line("} else {");
                        self.block(o);
                        otherwise = None;
                    }
                }
                self.line("}");
            }
            Stmt::For { var, ty, lo, hi, body } => {
                self.count("stmt.for");
                if *lo < 0 {
                    self.count("stmt.for_negative");
                }
                let t = ty.name();
                let hi = match hi {
                    Bound::N(h) => format!("{h}{t}"),
                    Bound::Param => "N".into(),
                };
                self.line(&format!("for {var}: {t} in {lo}{t}..{hi} {{"));
                self.block(body);
                self.line("}");
            }
            Stmt::Assert(e) => {
                self.count("stmt.assert");
                let l = format!("assert({});", self.expr(e));
                self.line(&l);
            }
            Stmt::AssertEq(a, b) | Stmt::AssertNeq(a, b) => {
                let name = if matches!(s, Stmt::AssertEq(..)) { "assert_eq" } else { "assert_neq" };
                self.count(format!("stmt.{name}"));
                let l = format!("{name}({}, {});", self.expr(a), self.expr(b));
                self.line(&l);
            }
            Stmt::Return(vals) => {
                self.count("stmt.return");
                let l = match vals.len() {
                    0 => "return;".to_string(),
                    1 => format!("return {};", self.expr(&vals[0])),
                    _ => {
                        let vs: Vec<String> = vals.iter().map(|e| self.expr(e)).collect();
                        format!("return ({});", vs.join(", "))
                    }
                };
                self.line(&l);
            }
            Stmt::MapSet(m, k, v) => {
                self.count("stmt.mapping_set");
                let l = format!("{}.set({}, {});", self.map_name(*m), self.expr(k), self.expr(v));
                self.line(&l);
            }
            Stmt::MapRemove(m, k) => {
                self.count("stmt.mapping_remove");
                let l = format!("{}.remove({});", self.map_name(*m), self.expr(k));
                self.line(&l);
            }
            Stmt::RunFinal(f) => {
                self.count("stmt.run_final");
                self.line(&format!("{f}.run();"));
            }
            Stmt::Call(e) => {
                self.count("stmt.call");
                let l = format!("{};", self.expr(e));
                self.line(&l);
            }
            Stmt::Storage(op) => {
                let name = |i: &usize| self.storage_name(*i);
                let l = match op {
                    StorageOp::Assign(s, e) => format!("{} = {};", name(s), self.expr(e)),
                    StorageOp::Clear(s) if self.prog.storage[*s].vector => format!("{}.clear();", name(s)),
                    StorageOp::Clear(s) => format!("{} = none;", name(s)),
                    StorageOp::Push(s, e) => format!("{}.push({});", name(s), self.expr(e)),
                    StorageOp::Set(s, i, e) => format!("{}.set({}, {});", name(s), self.expr(i), self.expr(e)),
                    StorageOp::Pop(x, s) => {
                        {
                            let n = name(s);
                            format!("let {x}: {}? = {n}.pop();", self.ty(&self.prog.storage[*s].ty))
                        }
                    }
                    StorageOp::SwapRemove(x, s, i) => {
                        {
                            let n = name(s);
                            format!("let {x}: {} = {n}.swap_remove({});", self.ty(&self.prog.storage[*s].ty), self.expr(i))
                        }
                    }
                };
                self.count(format!(
                    "stmt.storage_{}",
                    match op {
                        StorageOp::Assign(..) => "assign",
                        StorageOp::Clear(..) => "clear",
                        StorageOp::Push(..) => "push",
                        StorageOp::Set(..) => "set",
                        StorageOp::Pop(..) => "pop",
                        StorageOp::SwapRemove(..) => "swap_remove",
                    }
                ));
                self.line(&l);
            }
            Stmt::Nop => {}
        }
    }

    /// Wrap anything but a variable, access or non-negative literal in parentheses.
    fn atom(e: &Expr, s: String) -> String {
        match e {
            Expr::Var(_) | Expr::Index(..) | Expr::Member(..) => s,
            _ if s.starts_with('(') => s,
            _ => format!("({s})"),
        }
    }

    fn bin_text(&mut self, op: BinOp, style: Style, ty: &Ty, l: String, r: String) -> String {
        // The total division family divides by `r | 1`, which is never zero.
        let r = match op {
            BinOp::SafeDiv | BinOp::SafeRem | BinOp::SafeMod => {
                let one = match ty {
                    Ty::Int(t) => format!("1{}", t.name()),
                    _ => unreachable!(),
                };
                format!("({r} | {one})")
            }
            _ => r,
        };
        match (style, op.infix(), op.method()) {
            (Style::Infix, Some(tok), _) | (_, Some(tok), None) => format!("({l} {tok} {r})"),
            (_, _, Some(m)) => format!("{l}.{m}({r})"),
            _ => unreachable!(),
        }
    }

    pub fn expr(&mut self, e: &Expr) -> String {
        match e {
            Expr::Lit(l) => {
                if matches!(l, Lit::Field(FieldLit::Big(_))) {
                    self.count("lit.field_wide");
                }
                if matches!(l, Lit::Address(_)) {
                    self.count("lit.address");
                }
                if matches!(l, Lit::Group(_)) {
                    self.count("lit.group");
                }
                if matches!(l, Lit::Scalar(_)) {
                    self.count("lit.scalar");
                }
                if matches!(l, Lit::Signature(_)) {
                    self.count("lit.signature");
                }
                let s = l.to_string();
                if s.starts_with('-') { format!("({s})") } else { s }
            }
            Expr::Var(v) => {
                if v.contains('.') {
                    self.count("expr.tuple_access");
                }
                match self.consts.get(v) {
                    Some(&c) => self.item_path(Item::Const(c), v),
                    None => v.clone(),
                }
            }
            Expr::Untyped(l) => {
                self.count("lit.untyped");
                let s = l.unsuffixed().expect("only numeric literals are unsuffixed");
                if s.starts_with('-') { format!("({s})") } else { s }
            }
            Expr::Std(f, args) => {
                self.count("expr.std");
                self.count(format!("expr.std.{}", f.kind()));
                let parts: Vec<String> = args.iter().map(|x| self.expr(x)).collect();
                format!("{}({})", f.path(), parts.join(", "))
            }
            Expr::ViewCall(imp, v, args) => {
                self.count("expr.view_call");
                let parts: Vec<String> = args.iter().map(|x| self.expr(x)).collect();
                let name = match imp {
                    None if self.module.is_some() => format!("{}::{}", self.prog.name, self.prog.views[*v].name),
                    None => self.prog.views[*v].name.clone(),
                    Some(i) => {
                        self.count("expr.view_call_external");
                        let ext = &self.prog.imports[*i];
                        format!("{}::{}", ext.name, ext.views[*v].name)
                    }
                };
                format!("{name}({})", parts.join(", "))
            }
            Expr::Index(b, i) => {
                self.count("expr.index");
                let (b, i) = (self.expr(b), self.expr(i));
                format!("{b}[{i}]")
            }
            Expr::Member(b, f) => {
                self.count("expr.member");
                if f.parse::<usize>().is_ok() {
                    self.count("expr.tuple_access");
                }
                format!("{}.{f}", self.expr(b))
            }
            Expr::Bin(op, style, ty, l, r) => {
                self.count(format!("op.{op:?}"));
                match ty {
                    Ty::Group => self.count("op.group"),
                    Ty::Scalar => self.count("op.scalar"),
                    _ => {}
                }
                if *style == Style::Method {
                    self.count("op.method_syntax");
                }
                let ls = self.expr(l);
                let method = *style == Style::Method || op.infix().is_none();
                let ls = if method { Self::atom(l, ls) } else { ls };
                let rs = self.expr(r);
                self.bin_text(*op, *style, ty, ls, rs)
            }
            Expr::Un(op, ty, x) => {
                self.count(format!("op.{op:?}"));
                let xs = self.expr(x);
                let xa = Self::atom(x, xs.clone());
                match op {
                    UnOp::Neg => format!("(-{xa})"),
                    UnOp::Not => format!("(!{xa})"),
                    UnOp::NegW => match ty {
                        Ty::Int(t) => format!("(0{}).sub_wrapped({xs})", t.name()),
                        _ => unreachable!(),
                    },
                    UnOp::Abs => format!("{xa}.abs()"),
                    UnOp::AbsW => format!("{xa}.abs_wrapped()"),
                    UnOp::Square => format!("{xa}.square()"),
                    UnOp::Double => format!("{xa}.double()"),
                    UnOp::Inv => format!("{xa}.inv()"),
                    UnOp::SquareRoot => format!("{xa}.square_root()"),
                    UnOp::ToX => format!("{xa}.to_x_coordinate()"),
                    UnOp::ToY => format!("{xa}.to_y_coordinate()"),
                }
            }
            Expr::Cast(x, _, to) => {
                self.count("expr.cast");
                format!("({} as {})", self.expr(x), self.ty(to))
            }
            Expr::Ternary(c, t, f) => {
                self.count("expr.ternary");
                format!("({} ? {} : {})", self.expr(c), self.expr(t), self.expr(f))
            }
            Expr::StructInit(si, inits, base) => {
                self.count(if base.is_some() { "expr.struct_init_base" } else { "expr.struct_init" });
                let decl = &self.prog.structs[*si].fields;
                let in_order = inits.iter().zip(decl).all(|((f, _), (g, _))| f == g);
                if !in_order {
                    self.count("expr.struct_init_reordered");
                }
                let mut parts: Vec<String> = inits.iter().map(|(f, x)| format!("{f}: {}", self.expr(x))).collect();
                if let Some(b) = base {
                    parts.push(format!("..{b}"));
                }
                if matches!(self.prog.structs[*si].generic, Generic::Inst(..)) {
                    self.count("expr.generic_struct");
                }
                format!("{} {{ {} }}", self.struct_name(*si), parts.join(", "))
            }
            Expr::ArrayLit(xs) => {
                self.count("expr.array");
                let parts: Vec<String> = xs.iter().map(|x| self.expr(x)).collect();
                format!("[{}]", parts.join(", "))
            }
            Expr::Repeat(x, n) => {
                self.count("expr.repeat");
                format!("[{}; {n}]", self.expr(x))
            }
            Expr::Call(h, n, args) => {
                self.count(if n.is_some() { "expr.call_generic" } else { "expr.call" });
                if self.in_final {
                    self.count("expr.call_in_final");
                }
                let parts: Vec<String> = args.iter().map(|x| self.expr(x)).collect();
                let generic = match n {
                    None => String::new(),
                    Some(CArg::N(n)) => format!("::[{n}u32]"),
                    Some(CArg::Val(c)) => {
                        self.count("expr.call_const_generic");
                        format!("::[{}]", self.expr(c))
                    }
                };
                let name = self.item_path(Item::Helper(*h), &self.prog.helpers[*h].name);
                format!("{name}{generic}({})", parts.join(", "))
            }
            Expr::MapGet(m, k) => {
                self.count("expr.mapping_get");
                format!("{}.get({})", self.map_name(*m), self.expr(k))
            }
            Expr::MapGetOrUse(m, k, d) => {
                self.count("expr.mapping_get_or_use");
                format!("{}.get_or_use({}, {})", self.map_name(*m), self.expr(k), self.expr(d))
            }
            Expr::MapContains(m, k) => {
                self.count("expr.mapping_contains");
                format!("{}.contains({})", self.map_name(*m), self.expr(k))
            }
            Expr::Ctx(c) => {
                self.count("expr.ctx");
                self.count(format!("expr.ctx.{}", c.name()));
                format!("std::ctx::{}()", c.name())
            }
            Expr::Hash(h, x) => {
                let (alg, alg_lower) = HASH_ALGS[h.alg];
                self.count("expr.hash");
                self.count(format!("expr.hash.{alg}"));
                let (out, input, xs) = (self.ty(&h.output), self.ty(&h.input), self.expr(x));
                match h.form {
                    HashForm::Generic => format!("{alg}::hash_to_{out}({xs})"),
                    HashForm::Raw => {
                        self.count("expr.hash_raw");
                        format!("{alg}::hash_to_{out}_raw({xs})")
                    }
                    HashForm::Std => {
                        self.count("expr.hash_std");
                        format!("std::hash::{alg_lower}::hash_{input}_to_{out}({xs})")
                    }
                }
            }
            Expr::StorageRead(s) => {
                self.count("expr.storage_read");
                if is_dynamic(&self.prog.storage[*s].external) {
                    self.count("expr.dyn_read");
                }
                if self.prog.storage[*s].external.is_some() {
                    self.count("expr.ext_storage_read");
                }
                self.storage_name(*s)
            }
            Expr::VecLen(s) => {
                self.count("expr.vec_len");
                if is_dynamic(&self.prog.storage[*s].external) {
                    self.count("expr.dyn_read");
                }
                format!("{}.len()", self.storage_name(*s))
            }
            Expr::VecGet(s, i) => {
                self.count("expr.vec_get");
                if is_dynamic(&self.prog.storage[*s].external) {
                    self.count("expr.dyn_read");
                }
                format!("{}.get({})", self.storage_name(*s), self.expr(i))
            }
            Expr::ExtCall(i, f, args) => {
                let imp = &self.prog.imports[*i];
                let callee = match &imp.entries[*f].path {
                    Some(path) => {
                        self.count("expr.dyn_call");
                        path.clone()
                    }
                    None => {
                        self.count("expr.ext_call");
                        format!("{}::{}", imp.name, imp.entries[*f].name)
                    }
                };
                let a: Vec<String> = args.iter().map(|e| self.expr(e)).collect();
                format!("{callee}({})", a.join(", "))
            }
            Expr::DynCast(e) => {
                self.count("expr.dyn_cast");
                format!("({} as dyn record)", self.expr(e))
            }
            Expr::DynField(e, f) => {
                self.count("expr.dyn_field");
                format!("{}.{f}", self.expr(e))
            }
            Expr::NoneLit => {
                self.count("expr.none");
                "none".into()
            }
            Expr::Wrap(x) => self.expr(x),
            Expr::Unwrap(x) => {
                self.count("expr.unwrap");
                let xs = self.expr(x);
                format!("{}.unwrap()", Self::atom(x, xs))
            }
            Expr::UnwrapOr(x, d) => {
                self.count("expr.unwrap_or");
                let (xs, ds) = (self.expr(x), self.expr(d));
                format!("{}.unwrap_or({ds})", Self::atom(x, xs))
            }
            Expr::Commit(h, x, r) => {
                let (alg, alg_lower) = HASH_ALGS[h.alg];
                self.count("expr.commit");
                let (out, input, xs, rs) = (self.ty(&h.output), self.ty(&h.input), self.expr(x), self.expr(r));
                match h.form {
                    HashForm::Std => {
                        self.count("expr.commit_std");
                        format!("std::commit::{alg_lower}::commit_{input}_to_{out}({xs}, {rs})")
                    }
                    _ => format!("{alg}::commit_to_{out}({xs}, {rs})"),
                }
            }
            Expr::Prog(f, p) => {
                self.count("expr.prog_info");
                match (f, p) {
                    (ProgFn::Checksum, None) => "std::ctx::checksum()".to_string(),
                    (_, None) => unreachable!("only the checksum has a `std::ctx` form here"),
                    (f, Some(p)) => {
                        let name = match f {
                            ProgFn::Checksum => "checksum",
                            ProgFn::Edition => "edition",
                            ProgFn::Owner => "program_owner",
                        };
                        format!("std::prog::{name}::[{p}]()")
                    }
                }
            }
            Expr::Verify(std, s, a, m) => {
                self.count("expr.verify");
                let (s, a, m) = (self.expr(s), self.expr(a), self.expr(m));
                if *std { format!("signature::verify({s}, {a}, {m})") } else { format!("{s}.verify({a}, {m})") }
            }
        }
    }
}
