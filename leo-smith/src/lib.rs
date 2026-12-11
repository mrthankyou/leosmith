//! `leo-smith`: a Csmith-style random program generator for Leo (Aleo).
//!
//! ```
//! let g = leo_smith::generate(42, &leo_smith::Config::default());
//! assert!(g.source.contains("program smith_42.aleo"));
//! // `g.cases` holds inputs for each entry function, as Aleo literals.
//! ```
//!
//! Every generated program
//! - is well-typed (types are chosen first and every
//!   expression is generated for its type, and `safety` removes compile-time halts);
//! - is deterministic for a given `(seed, Config, generator version)`;
//! - comes with input cases, in the same header format as Leo's own execution tests
//!   (`tests/tests/execution/*.leo`), so it runs unchanged in the Leo test harness;
//! - can still halt at run time: checked arithmetic, division, shifts, `pow`, lossy casts,
//!   `inv`, `square_root`, `assert`s and `mapping.get` are kept whenever their outcome
//!   depends on the inputs (or on chain state).
//!
//! It is std-only and shares no code with the compiler, so it can be used by any verifier.

pub mod ast;
mod builder;
pub mod int;
mod print;
pub mod rng;
mod safety;

pub use builder::input_value;

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
};

pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// Language features that can be switched off one by one with `--set disable=a,b`, grouped by
/// the phase that added them.
pub const FEATURES: &[&str] = &[
    // Phase 1: more forms of features already generated.
    "bool_compound",  // `&&=`, `||=`, `&=`, `|=`, `^=` on `bool`
    "field_compound", // `/=` and `**=` on `field`
    "struct_shuffle", // struct literals in any field order; `..base` overriding any subset
    "neg_loops",      // signed loops over negative ranges
    "void_entries",   // entry functions without a return value
    "final_calls",    // helper calls inside `final { }`
    "wide_fields",    // `field` literals and inputs up to 2^252
    "aggregate_keys", // structs and arrays as mapping keys
    // Phase 2: chain context, addresses, hashes, constants.
    "address",    // the `address` type: literals, inputs, `==`, `as field`, mapping keys and values
    "ctx_values", // `std::ctx::caller()`, `block_height()`, ...
    "hashes",     // `BHP256::hash_to_field(x)`, `_raw` forms, `std::hash::alg::hash_T_to_U(x)`
    "consts",     // global and local `const` declarations
    // Phase 3: elliptic-curve types and commitments.
    "group_scalar", // `group` and `scalar`: literals, inputs, arithmetic, coordinates, casts, keys
    "optional_fields", // struct fields of type `T?` (such structs only where optionals go)
    "views",     // `view fn`s: read-only queries, with cases of their own
    "program_info", // `std::ctx::checksum()`, `std::prog::{checksum,edition,program_owner}::[p]()`
    "final_fns", // `final fn`s: on-chain functions called from `final { }` blocks and each other
    "signatures", // the `signature` type: literals, inputs, `verify` (sometimes true), `==`, storage
    "commitments",  // `BHP256::commit_to_field(x, r)`, `std::commit::alg::commit_T_to_U(x, r)`
    "optionals",    // `T?` locals and helper signatures, `none`, `unwrap`, `unwrap_or`, `==`
    // Phase 4: on-chain program features.
    "upgrades", // `@admin(address = ...)` and `@custom` constructors (else `@noupgrade`)
    "storage",  // `storage s: T;` and `storage v: [T];` with their reads and writes in `final { }`
    "records",  // `record R { owner: address, ... }`: built, updated and output by entries
    "chains",   // a third program, imported by the imported one (and maybe by the main one)
    "interfaces", // the imported program implements an interface; dynamic calls and reads
    "dyn_records", // `dyn record` casts and field reads, and records in dynamic calls
    "imports",  // a second, imported program: calls of its entries (passing its records back,
                // running its `Final`s), reads of its mappings and storage
    "libraries", // a library of consts, structs and functions, used as `lib::name`
    // Phase 6: the rest of the standard library, inference, and call forms.
    "std_lib",      // `std::grp`, `std::serialize` (round trips, raw reinterpretation), and on-chain `std::rand` and `std::sig`
    "inference",    // `let x = e;` and literals without a suffix where the type is known (`let a: u8 = 3;`)
    "tuple_access", // `let t = h(x);` read as `t.0`, and `h(x).1`
    "no_inline",    // `@no_inline` (and the no-op `@inline`) on helpers
    "view_calls",   // `final { }` blocks and `final fn`s call this program's and imported programs' views
    "generic_structs", // `struct W::[N: u32] { ... }` and its instantiations `W::[n]`
    "const_generics",  // helpers `c::[C: T](...)` with a const parameter of a primitive type
    "modules",         // consts, structs and helpers in module files (`m0::f`, `p.aleo::m1::S`)
];

/// Knobs for the generator. All have defaults; see `Config::set` for the names.
#[derive(Clone, Debug)]
pub struct Config {
    pub max_structs: usize,
    pub max_helpers: usize,
    pub max_entries: usize,
    /// Probability that a helper is generic (`fn g::[N: u32](xs: [T; N], a: T) -> T`).
    pub generic_prob: f64,
    /// Generate on-chain code (mappings and `final { }` blocks).
    pub onchain: bool,
    /// Probability that a program declares mappings (when `onchain`).
    pub mapping_prob: f64,
    /// Probability that an entry function has a `final { }` block (when there are mappings).
    pub final_prob: f64,
    /// Probability that an operation that can halt is emitted in its halting form
    /// (`a + b` rather than `a.add_wrapped(b)`, ...). Controls how often runs halt.
    pub raw_prob: f64,
    /// Relative weight of `assert` statements among statements.
    pub assert_weight: u32,
    pub max_expr_depth: u32,
    pub max_block_depth: u32,
    /// Upper bound on statements per function body.
    pub max_stmts: u32,
    /// Upper bound on the product of the trip counts of nested loops.
    pub max_loop_iterations: u32,
    /// Bound on a program's estimated size in AVM instructions, after loop unrolling and
    /// inlining (`ast::Program::estimated_size`); a larger program is set aside and the next one
    /// drawn from the same stream. 0: no bound.
    pub max_size: u64,
    /// Input cases generated per entry function.
    pub cases_per_entry: usize,
    /// Features from `FEATURES` that are not generated.
    pub disabled: BTreeSet<String>,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            max_structs: 3,
            max_helpers: 4,
            max_entries: 3,
            generic_prob: 0.3,
            onchain: true,
            mapping_prob: 0.4,
            final_prob: 0.6,
            raw_prob: 0.15,
            assert_weight: 4,
            max_expr_depth: 3,
            max_block_depth: 3,
            max_stmts: 10,
            max_loop_iterations: 16,
            max_size: 50_000,
            cases_per_entry: 4,
            disabled: BTreeSet::new(),
        }
    }
}

impl Config {
    /// Sets a field by name, e.g. `set("raw_prob", "0.5")`.
    pub fn set(&mut self, key: &str, value: &str) -> Result<(), String> {
        fn p<T: std::str::FromStr>(v: &str) -> Result<T, String> {
            v.parse().map_err(|_| format!("bad value `{v}`"))
        }
        match key {
            "max_structs" => self.max_structs = p(value)?,
            "max_helpers" => self.max_helpers = p(value)?,
            "max_entries" => self.max_entries = p::<usize>(value)?.max(1),
            "generic_prob" => self.generic_prob = p(value)?,
            "onchain" => self.onchain = p(value)?,
            "mapping_prob" => self.mapping_prob = p(value)?,
            "final_prob" => self.final_prob = p(value)?,
            "raw_prob" => self.raw_prob = p(value)?,
            "assert_weight" => self.assert_weight = p(value)?,
            "max_expr_depth" => self.max_expr_depth = p::<u32>(value)?.max(1),
            "max_block_depth" => self.max_block_depth = p(value)?,
            "max_stmts" => self.max_stmts = p::<u32>(value)?.max(2),
            "max_loop_iterations" => self.max_loop_iterations = p::<u32>(value)?.max(1),
            "max_size" => self.max_size = p(value)?,
            "cases_per_entry" => self.cases_per_entry = p(value)?,
            "disable" => {
                for f in value.split(',').map(str::trim).filter(|f| !f.is_empty()) {
                    if !FEATURES.contains(&f) {
                        return Err(format!("unknown feature `{f}` (features: {})", FEATURES.join(", ")));
                    }
                    self.disabled.insert(f.to_string());
                }
            }
            _ => return Err(format!("unknown config key `{key}`")),
        }
        Ok(())
    }

    /// A compact `key=value` description, recorded in every generated file.
    pub fn describe(&self) -> String {
        let d = Config::default();
        let mut s = Vec::new();
        macro_rules! diff {
            ($($f:ident),*) => {$(
                if format!("{:?}", self.$f) != format!("{:?}", d.$f) {
                    s.push(format!("{}={:?}", stringify!($f), self.$f));
                }
            )*};
        }
        diff!(
            max_structs,
            max_helpers,
            max_entries,
            generic_prob,
            onchain,
            mapping_prob,
            final_prob,
            raw_prob,
            assert_weight,
            max_expr_depth,
            max_block_depth,
            max_stmts,
            max_loop_iterations,
            max_size,
            cases_per_entry
        );
        if !self.disabled.is_empty() {
            s.push(format!("disable={}", self.disabled.iter().cloned().collect::<Vec<_>>().join(",")));
        }
        if s.is_empty() { "default".into() } else { s.join(" ") }
    }

    /// Whether a feature from `FEATURES` is generated.
    pub fn on(&self, feature: &str) -> bool {
        debug_assert!(FEATURES.contains(&feature), "unknown feature {feature}");
        !self.disabled.contains(feature)
    }
}

/// One input case: a call of an entry function.
#[derive(Clone, Debug)]
pub struct Case {
    /// E.g. `smith_42.aleo`.
    pub program: String,
    pub function: String,
    /// Inputs as Aleo literals (`"5u8"`, `"[true, false]"`, `"{ f0: 1field }"`).
    pub inputs: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct Stats {
    /// Halting operations rewritten to total ones by the safety pass.
    pub repairs: usize,
    pub safety_passes: usize,
    pub lines: usize,
    /// Number of occurrences of each language feature (`stmt.if`, `op.Shl`, ...).
    pub features: BTreeMap<String, usize>,
}

#[derive(Clone, Debug)]
pub struct Generated {
    pub seed: u64,
    /// E.g. `smith_42.aleo`.
    pub program_name: String,
    /// The whole test file: header with the cases, then the program.
    pub source: String,
    /// The program alone, without the header.
    pub program: String,
    pub cases: Vec<Case>,
    /// Whether the program has `final { }` blocks (so it needs a ledger to run them).
    pub has_finalize: bool,
    pub stats: Stats,
}

/// Separates the programs of a multi-program file (as in Leo's own test files).
pub const PROGRAM_DELIMITER: &str = "// --- Next Program --- //";

/// Generates the program ASTs for a seed (after the safety pass): sometimes a program that the
/// main one imports, then the main program, which is always last.
pub fn generate_ast(seed: u64, cfg: &Config) -> (Vec<ast::Program>, usize, usize) {
    let (mut repairs, mut passes) = (0, 0);
    // The imported program comes from streams of its own, so the choice does not disturb the
    // main program's stream.
    let imports = cfg.onchain && cfg.on("imports") && rng::Rng::new(seed ^ 0x1A70_D1CE_5EED_0001).chance(0.3);
    // Sometimes a chain of three: the imported program imports a third one, which the main
    // program may import too.
    let mut chain_rng = rng::Rng::new(seed ^ 0xC4A1_45EE_D000_0004);
    let chain = imports && cfg.on("chains") && chain_rng.chance(0.4);
    let mut dep_program = |rng_seed: u64, name: String, base: Option<&ast::Program>| {
        let mut drng = rng::Rng::new(rng_seed);
        let mut dcfg = cfg.clone();
        dcfg.disabled.insert("imports".to_string());
        let interface = cfg.on("interfaces") && rng::Rng::new(rng_seed ^ 0x1F7E_5EED_0008_0009).chance(0.5);
        let mut d = draw(cfg, || {
            let mut g = builder::Gen::new(&mut drng, &dcfg, name.clone());
            g.record_inputs = true;
            g.interface = interface;
            if let Some(b) = base {
                g.import(b);
            }
            g.program()
        });
        let s = safety::make_safe(&mut d);
        repairs += s.repairs;
        passes += s.passes;
        d
    };
    let base = chain.then(|| dep_program(seed ^ 0xBA5E_5EED_0005_0006, format!("smith_base_{seed}.aleo"), None));
    let dep = imports.then(|| dep_program(seed ^ 0x0DE9_5EED_0002_0003, format!("smith_dep_{seed}.aleo"), base.as_ref()));
    let mut rng = rng::Rng::new(seed);
    let library = cfg.on("libraries") && rng::Rng::new(seed ^ 0x11B4_A41E_5EED_0007).chance(0.3);
    let import_base = base.is_some() && chain_rng.chance(0.5);
    let mut prog = draw(cfg, || {
        let mut g = builder::Gen::new(&mut rng, cfg, format!("smith_{seed}.aleo"));
        if library {
            g.library = Some(format!("smith_lib_{seed}"));
        }
        if import_base && let Some(b) = &base {
            g.import(b);
        }
        if let Some(d) = &dep {
            g.import(d);
        }
        g.program()
    });
    if std::env::var_os("SMITH_SIZE").is_some() {
        eprintln!("estimated size: {}", prog.estimated_size());
    }
    let s = safety::make_safe(&mut prog);
    let mut progs: Vec<ast::Program> = base.into_iter().chain(dep).collect();
    progs.push(prog);
    (progs, repairs + s.repairs, passes + s.passes)
}

/// Builds programs from `build` (which continues one random stream) until one is within
/// `cfg.max_size`, so the result stays a function of the seed. After 50 tries, the smallest.
fn draw(cfg: &Config, mut build: impl FnMut() -> ast::Program) -> ast::Program {
    let mut best: Option<(u64, ast::Program)> = None;
    for _ in 0..50 {
        let p = build();
        let size = p.estimated_size();
        if cfg.max_size == 0 || size <= cfg.max_size {
            return p;
        }
        if best.as_ref().is_none_or(|(b, _)| size < *b) {
            best = Some((size, p));
        }
    }
    best.expect("at least one try").1
}

/// Generates a program and its input cases for a seed.
pub fn generate(seed: u64, cfg: &Config) -> Generated {
    let (progs, repairs, passes) = generate_ast(seed, cfg);
    let prog = progs.last().expect("the main program");
    let mut texts = Vec::new();
    let mut features = BTreeMap::new();
    for p in &progs {
        let (text, f) = print::Printer::new(p).program();
        for (k, v) in f {
            *features.entry(k).or_insert(0) += v;
        }
        texts.push(text);
    }
    if progs.len() > 2 {
        features.insert("import.chain".to_string(), 1);
    }
    let program = texts.join(&format!("\n{PROGRAM_DELIMITER}\n\n"));

    // Inputs come from their own stream so that changing `cases_per_entry` does not change
    // the program. The main program's cases come first; an imported program's have a stream
    // of their own. Entries with record inputs get no cases (another program calls them).
    let mut cases = Vec::new();
    for (i, p) in progs.iter().rev().enumerate() {
        let mut irng = rng::Rng::new(seed ^ 0x5EED_1A9E_C0DE_CA5E ^ (i as u64));
        for f in p.entries.iter().chain(&p.views) {
            if f.params.iter().any(|q| matches!(q.ty, ast::Ty::Struct(si) if p.structs[si].is_record)) {
                continue;
            }
            for _ in 0..cfg.cases_per_entry {
                let inputs = f.params.iter().map(|q| input_value(&mut irng, cfg, p, &q.ty)).collect();
                cases.push(Case { program: p.name.clone(), function: f.name.clone(), inputs });
            }
        }
    }
    let has_finalize = progs.iter().flat_map(|p| &p.entries).any(|f| f.final_block.is_some());

    let mut source = String::new();
    source.push_str("/*\nseed = 123456789\n\n");
    for c in &cases {
        let inputs: Vec<String> = c.inputs.iter().map(|i| format!("\"{i}\"")).collect();
        let _ = write!(
            source,
            "[case]\nprogram = \"{}\"\nfunction = \"{}\"\ninput = [{}]\n",
            c.program,
            c.function,
            inputs.join(", ")
        );
    }
    let _ = writeln!(source, "*/\n");
    let _ = writeln!(
        source,
        "// Generated by leo-smith {VERSION}: seed {seed}, config {}.\n// Regenerate with: leo-smith --seed {seed}{}\n",
        cfg.describe(),
        if cfg.describe() == "default" {
            String::new()
        } else {
            cfg.describe().split(' ').map(|kv| format!(" --set {kv}")).collect::<String>()
        }
    );
    source.push_str(&program);

    Generated {
        seed,
        program_name: prog.name.clone(),
        stats: Stats { repairs, safety_passes: passes, lines: program.lines().count(), features },
        source,
        program,
        cases,
        has_finalize,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deterministic() {
        let cfg = Config::default();
        for seed in 0..50 {
            assert_eq!(generate(seed, &cfg).source, generate(seed, &cfg).source, "seed {seed}");
        }
    }

    #[test]
    fn seeds_differ() {
        let cfg = Config::default();
        assert_ne!(generate(1, &cfg).program, generate(2, &cfg).program);
    }

    #[test]
    fn cases_do_not_change_the_program() {
        let mut more = Config::default();
        more.cases_per_entry = 9;
        for seed in 0..20 {
            let (a, b) = (generate(seed, &Config::default()), generate(seed, &more));
            assert_eq!(a.program, b.program);
            assert_eq!(b.cases.len(), 9 * a.cases.len() / Config::default().cases_per_entry);
        }
    }

    #[test]
    fn well_formed() {
        let cfg = Config::default();
        for seed in 0..300 {
            let g = generate(seed, &cfg);
            let opens = g.program.matches('{').count();
            assert_eq!(opens, g.program.matches('}').count(), "seed {seed}: unbalanced braces");
            assert_eq!(g.program.matches('(').count(), g.program.matches(')').count(), "seed {seed}: parens");
            assert!(g.program.contains(&format!("program {} {{", g.program_name)));
            assert!(g.program.contains("constructor() {"));
            for c in &g.cases {
                assert!(g.program.contains(&format!("fn {}(", c.function)), "seed {seed}: case for missing {}", c.function);
            }
            // The header must parse as Leo's execution-test header.
            assert!(g.source.starts_with("/*\nseed = "));
            assert_eq!(g.source.matches("[case]").count(), g.cases.len());
        }
    }

    #[test]
    fn write_limit_respected() {
        let onchain = Config { max_structs: 6, mapping_prob: 1.0, final_prob: 1.0, ..Config::default() };
        for (seed, cfg) in (0..500).map(|s| (s, Config::default())).chain((50_000..50_500).map(|s| (s, onchain.clone()))) {
            let (progs, _, _) = generate_ast(seed, &cfg);
            for p in &progs {
                // Writes of statements, including those of the `final fn`s they call (inlined).
                fn calls(p: &ast::Program, e: &ast::Expr, mult: u32) -> u32 {
                    let mut n = 0;
                    e.visit(&mut |e| {
                        if let ast::Expr::Call(h, _, _) = e
                            && matches!(p.helpers[*h].kind, ast::FnKind::Final { .. })
                        {
                            n += writes(p, &p.helpers[*h].body, mult);
                        }
                    });
                    n
                }
                fn writes(p: &ast::Program, stmts: &[ast::Stmt], mult: u32) -> u32 {
                    stmts
                        .iter()
                        .map(|s| match s {
                            ast::Stmt::If(c, t, o) => {
                                calls(p, c, mult) + writes(p, t, mult) + o.as_deref().map_or(0, |o| writes(p, o, mult))
                            }
                            ast::Stmt::For { lo, hi: ast::Bound::N(hi), body, .. } => writes(p, body, mult * (hi - lo) as u32),
                            ast::Stmt::For { .. } => 0,
                            s => {
                                let mut n = match s {
                                    ast::Stmt::MapSet(..) | ast::Stmt::MapRemove(..) => mult,
                                    ast::Stmt::Storage(op) => mult * op.writes(),
                                    _ => 0,
                                };
                                // Not an `if` or a loop: `visit_exprs` sees its own expressions only.
                                s.visit_exprs(&mut |e| {
                                    if let ast::Expr::Call(h, _, _) = e
                                        && matches!(p.helpers[*h].kind, ast::FnKind::Final { .. })
                                    {
                                        n += writes(p, &p.helpers[*h].body, mult);
                                    }
                                });
                                n
                            }
                        })
                        .sum()
                }
                // `if`s, each two finalize branch positions (snarkVM allows 255), including those
                // of the `final fn`s called.
                fn ifs(p: &ast::Program, stmts: &[ast::Stmt], mult: u32) -> u32 {
                    let calls = |e: &ast::Expr| {
                        let mut n = 0;
                        e.visit(&mut |e| {
                            if let ast::Expr::Call(h, _, _) = e
                                && matches!(p.helpers[*h].kind, ast::FnKind::Final { .. })
                            {
                                n += ifs(p, &p.helpers[*h].body, mult);
                            }
                        });
                        n
                    };
                    stmts
                        .iter()
                        .map(|s| match s {
                            ast::Stmt::If(c, t, o) => {
                                mult + calls(c) + ifs(p, t, mult) + o.as_deref().map_or(0, |o| ifs(p, o, mult))
                            }
                            ast::Stmt::For { lo, hi: ast::Bound::N(hi), body, .. } => ifs(p, body, mult * (hi - lo) as u32),
                            ast::Stmt::For { .. } => 0,
                            // Not an `if` or a loop: `visit_exprs` sees every subexpression.
                            s => {
                                let mut n = 0;
                                s.visit_exprs(&mut |e| {
                                    if let ast::Expr::Call(h, _, _) = e
                                        && matches!(p.helpers[*h].kind, ast::FnKind::Final { .. })
                                    {
                                        n += ifs(p, &p.helpers[*h].body, mult);
                                    }
                                });
                                n
                            }
                        })
                        .sum()
                }
                for f in &p.entries {
                    let Some(fb) = &f.final_block else { continue };
                    assert!(writes(p, &fb.body, 1) <= 32, "seed {seed}: too many writes in {}", f.name);
                    assert!(2 * ifs(p, &fb.body, 1) <= 255, "seed {seed}: too many branches in {}", f.name);
                }
            }
        }
    }

    /// The feature counters of each switchable feature (see `print.rs`).
    const FEATURE_COUNTERS: &[(&str, &str)] = &[
        ("bool_compound", "stmt.assign_compound_bool"),
        ("field_compound", "stmt.assign_compound_field_div_pow"),
        ("struct_shuffle", "expr.struct_init_reordered"),
        ("neg_loops", "stmt.for_negative"),
        ("void_entries", "fn.entry_void"),
        ("final_calls", "expr.call_in_final"),
        ("wide_fields", "lit.field_wide"),
        ("aggregate_keys", "mapping.aggregate_key"),
        ("address", "lit.address"),
        ("ctx_values", "expr.ctx"),
        ("hashes", "expr.hash"),
        ("consts", "const"),
        ("group_scalar", "lit.group"),
        ("signatures", "expr.verify"),
        ("final_fns", "fn.final"),
        ("views", "fn.view"),
        ("program_info", "expr.prog_info"),
        ("optional_fields", "struct.optional_field"),
        ("commitments", "expr.commit"),
        ("optionals", "expr.unwrap_or"),
        ("upgrades", "constructor.custom"),
        ("storage", "storage"),
        ("records", "record"),
        ("imports", "expr.ext_call"),
        ("chains", "import.chain"),
        ("libraries", "fn.library"),
        ("interfaces", "expr.dyn_call"),
        ("dyn_records", "expr.dyn_cast"),
        ("std_lib", "expr.std"),
        ("inference", "lit.untyped"),
        ("tuple_access", "expr.tuple_access"),
        ("no_inline", "fn.no_inline"),
        ("view_calls", "expr.view_call"),
        ("generic_structs", "expr.generic_struct"),
        ("const_generics", "expr.call_const_generic"),
        ("modules", "decl.module"),
    ];

    #[test]
    fn features_are_generated_and_can_be_disabled() {
        assert_eq!(FEATURE_COUNTERS.len(), FEATURES.len(), "every feature needs a counter");
        let on = Config::default();
        let mut off = Config::default();
        off.set("disable", &FEATURES.join(",")).unwrap();
        assert!(off.set("disable", "no_such_feature").is_err());
        let mut seen = BTreeMap::new();
        for seed in 0..400 {
            for (f, k) in generate(seed, &on).stats.features {
                *seen.entry(f).or_insert(0) += k;
            }
            let g = generate(seed, &off);
            for (feature, counter) in FEATURE_COUNTERS {
                assert!(!g.stats.features.contains_key(*counter), "seed {seed}: {feature} is disabled but generated");
            }
        }
        for (feature, counter) in FEATURE_COUNTERS {
            assert!(seen.get(*counter).copied().unwrap_or(0) > 0, "{feature} never generated in 400 programs");
        }
    }

    #[test]
    fn regenerate_line_has_the_config() {
        let mut cfg = Config::default();
        cfg.set("raw_prob", "0.5").unwrap();
        cfg.set("disable", "neg_loops").unwrap();
        assert!(generate(3, &cfg).source.contains("leo-smith --seed 3 --set raw_prob=0.5 --set disable=neg_loops"));
    }

    #[test]
    fn config_set() {
        let mut cfg = Config::default();
        cfg.set("raw_prob", "0.5").unwrap();
        cfg.set("onchain", "false").unwrap();
        assert!(cfg.set("nope", "1").is_err());
        assert_eq!(cfg.describe(), "onchain=false raw_prob=0.5");
        for seed in 0..50 {
            assert!(!generate(seed, &cfg).has_finalize);
        }
    }
}
