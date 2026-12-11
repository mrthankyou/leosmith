//! leo-smith-check: validates the generator against the real toolchain.
//!
//! For each seed: generate (twice, to check determinism), compile with `leo-compiler`, and
//! run every case in snarkVM (`run_without_ledger`, or `run_with_ledger` when the program has
//! `final { }` blocks). Reports how many programs the compiler accepts (should be all), any
//! compiler panics, how often runs halt, and which language features the corpus covers.
//!
//!   leo-smith-check [--seed S] [--count N] [--jobs J] [--no-run] [--keep DIR] [--set key=value]...

mod int_model;

use leo_ast::{NetworkName, NodeBuilder, Stub};
use leo_compiler::{Compiler, run};
use leo_errors::{BufferEmitter, Handler};
use leo_span::{Symbol, create_session_if_not_set_then, source_map::FileName};

use indexmap::IndexMap;
use std::{
    cell::RefCell,
    collections::BTreeMap,
    path::PathBuf,
    rc::Rc,
    sync::{
        Mutex,
        atomic::{AtomicU64, Ordering},
    },
    time::Instant,
};

thread_local! {
    static LAST_PANIC: RefCell<String> = const { RefCell::new(String::new()) };
    /// Messages of snarkVM halts on this thread, oldest first, recorded by the panic hook for
    /// the halt report.
    static HALTS: RefCell<std::collections::VecDeque<String>> = const { RefCell::new(std::collections::VecDeque::new()) };
}

/// The panic hook: remembers the message (and the halt message of snarkVM halts).
fn install_hook() {
    std::panic::set_hook(Box::new(|info| {
        if let Some(halt) = info.payload().downcast_ref::<snarkvm::utilities::VmHalt>() {
            if std::env::var_os("SMITH_DEBUG").is_some() {
                eprintln!("halt on {:?}: {}", std::thread::current().name(), halt.message());
            }
            HALTS.with(|h| h.borrow_mut().push_back(halt.message().to_string()));
            return;
        }
        let loc = info.location().map(|l| format!(" (at {}:{})", l.file(), l.line())).unwrap_or_default();
        let msg = snarkvm::utilities::panic_message(info.payload()).unwrap_or_default();
        // Circuit constraint failures (e.g. `bits_are_zero assertion failed`) are halts too.
        HALTS.with(|h| h.borrow_mut().push_back(msg.to_string()));
        if std::env::var_os("SMITH_DEBUG").is_some() {
            eprintln!("panic: {msg}{loc}");
        }
        LAST_PANIC.with(|p| *p.borrow_mut() = format!("{msg}{loc}"));
    }));
}

/// A tracing subscriber that enables and drops everything, so that snarkVM logs halts rather
/// than printing them to stderr.
struct Quiet;

impl tracing::Subscriber for Quiet {
    fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
        true
    }
    fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
        tracing::span::Id::from_u64(1)
    }
    fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
    fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
    fn event(&self, _: &tracing::Event<'_>) {}
    fn enter(&self, _: &tracing::span::Id) {}
    fn exit(&self, _: &tracing::span::Id) {}
}

fn take_halt() -> String {
    HALTS.with(|h| h.borrow_mut().pop_front()).unwrap_or_else(|| "VM halt (message raised on another thread; rerun serially to classify)".into())
}

#[derive(Debug)]
enum Outcome {
    /// Two generations of the same seed differed.
    Nondeterministic,
    GeneratorPanic(String),
    CompileRejected(String),
    CompilerPanic(String),
    /// `compile()` returned `Ok`, but errors were emitted to the handler.
    OkWithErrors(String),
    RunPanic(String),
    /// Compiled; per-case results ("ok" or a halt reason).
    Ran { cases: Vec<String>, ledger: bool },
    Compiled,
    /// Compiled, but over one of snarkVM's deployment limits (the program's size, or a view's
    /// cost), so it cannot be run. The generator does not predict bytecode size or cost; this
    /// is counted, not treated as a failure.
    TooLarge,
}

struct Result1 {
    seed: u64,
    outcome: Outcome,
    features: BTreeMap<String, usize>,
    repairs: usize,
    lines: usize,
    source: String,
    millis: u128,
}

fn strip_ansi(s: &str) -> String {
    let mut out = String::new();
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\u{1b}' {
            for d in chars.by_ref() {
                if d.is_ascii_alphabetic() {
                    break;
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn first_error(s: &str) -> String {
    let s = strip_ansi(s);
    let mut lines = s.lines().filter(|l| !l.trim().is_empty());
    let head = lines.next().unwrap_or("").trim().to_string();
    // Include the source line the error points at, if any.
    let src = s.lines().find(|l| l.contains("│ ") && l.trim_start().chars().next().is_some_and(|c| c.is_ascii_digit()));
    match src {
        Some(l) => format!("{head}  ⟶  {}", l.trim()),
        None => head,
    }
}

fn panic_message(p: Box<dyn std::any::Any + Send>) -> String {
    let msg = p
        .downcast_ref::<&str>()
        .map(|s| s.to_string())
        .or_else(|| p.downcast_ref::<String>().cloned())
        .unwrap_or_default();
    let loc = LAST_PANIC.with(|l| l.borrow().clone());
    if loc.is_empty() { msg } else { loc }
}

/// Separates the programs of a multi-program source (as in Leo's own test files).
const PROGRAM_DELIMITER: &str = "// --- Next Program --- //";

/// Separates a program's (or library's) module files, as in Leo's own test files:
/// `// --- Next Module: path/to/name.leo --- //`. A section's modules follow its main source.
const MODULE_DELIMITER: &str = "// --- Next Module:";

/// Splits a section into its main source and its modules, `(source, path)`.
fn split_modules(section: &str) -> (String, Vec<(String, String)>) {
    let mut main = String::new();
    let mut modules: Vec<(String, String)> = Vec::new();
    for line in section.lines() {
        if let Some(rest) = line.strip_prefix(MODULE_DELIMITER) {
            let path = rest.trim().trim_end_matches("--- //").trim().to_string();
            modules.push((String::new(), path));
            continue;
        }
        let buf = match modules.last_mut() {
            Some((src, _)) => src,
            None => &mut main,
        };
        buf.push_str(line);
        buf.push('\n');
    }
    (main, modules)
}

/// The compiler's view of a section's modules.
fn module_refs(modules: &[(String, String)]) -> Vec<(&str, FileName)> {
    modules.iter().map(|(src, path)| (src.as_str(), FileName::Custom(path.clone()))).collect()
}

/// A compiled program: `(bytecode, name)`.
type Bytecode = (String, String);

/// Compiles a source of one or more programs (separated by `PROGRAM_DELIMITER`; each may
/// import the ones before it). Returns the bytecode of every program, imports first.
fn compile(source: &str) -> Result<Vec<Bytecode>, Outcome> {
    let buf = BufferEmitter::new();
    let handler = Handler::new(buf.clone());
    let nb = Rc::new(NodeBuilder::default());
    let sections: Vec<&str> = source.split(PROGRAM_DELIMITER).collect();
    let (last, deps) = sections.split_last().expect("split yields at least one section");
    let (main_src, main_modules) = split_modules(last);
    let new_compiler = |stubs: IndexMap<Symbol, Stub>| {
        Compiler::new(None, false, handler.clone(), nb.clone(), None, stubs, NetworkName::TestnetV0)
    };
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> leo_errors::Result<_> {
        // Dependencies (libraries and programs) are parsed into stubs, as in Leo's own
        // `test_execution.rs`; the last program is compiled with them, and its compilation
        // includes theirs.
        let mut stubs: IndexMap<Symbol, Stub> = IndexMap::new();
        for dep in deps {
            if let Some((name, src)) = library_header(dep) {
                let (src, modules) = split_modules(src);
                let mut c = new_compiler(IndexMap::new());
                let lib = c.parse_and_return_library(&name, &src, FileName::Custom("smith-lib".into()), &module_refs(&modules))?;
                stubs.insert(Symbol::intern(&name), lib.into());
                continue;
            }
            let mut c = new_compiler(stubs.clone());
            let (src, modules) = split_modules(dep);
            let program = c.parse_and_return_program(&src, FileName::Custom("smith-dep".into()), &module_refs(&modules))?;
            let name = c.unit_name.clone().expect("a parsed program has a name");
            stubs.insert(Symbol::intern(&name), program.into());
        }
        // A library's parents: every unit after it, and the program being compiled.
        let main = {
            let mut c = new_compiler(stubs.clone());
            c.parse_and_return_program(&main_src, FileName::Custom("smith".into()), &module_refs(&main_modules))?;
            Symbol::intern(&c.unit_name.clone().expect("a parsed program has a name"))
        };
        let symbols: Vec<Symbol> = stubs.keys().copied().collect();
        for (i, s) in symbols.iter().enumerate() {
            if let Some(Stub::FromLibrary { parents, .. }) = stubs.get_mut(s) {
                parents.extend(symbols[i + 1..].iter().copied());
                parents.insert(main);
            }
        }
        new_compiler(stubs).compile(&main_src, FileName::Custom("smith".into()), &module_refs(&main_modules))
    })) {
        Ok(Ok(c)) => {
            let errs = buf.extract_errs().to_string();
            if errs.trim().is_empty() {
                let mut out: Vec<Bytecode> = c.imports.into_iter().map(|p| (p.bytecode, p.name)).collect();
                out.push((c.primary.bytecode, c.primary.name));
                Ok(out)
            } else {
                Err(Outcome::OkWithErrors(first_error(&errs)))
            }
        }
        Ok(Err(e)) => {
            let errs = buf.extract_errs().to_string();
            let msg = if errs.trim().is_empty() { e.to_string() } else { errs };
            Err(Outcome::CompileRejected(first_error(&msg)))
        }
        Err(p) => Err(Outcome::CompilerPanic(panic_message(p))),
    }
}

/// Reduces a halt message to its kind, so that halts can be counted by kind.
fn halt_reason(s: &str) -> String {
    let s = strip_ansi(s);
    // A failed instruction: name it by its opcode.
    if let Some(i) = s.find("Instruction (") {
        let op = s[i + 13..].split_whitespace().next().unwrap_or("?");
        let detail = if op == "cast" { " (lossy cast)" } else { "" };
        return format!("instruction `{op}` failed{detail}");
    }
    // A failed command of a view (evaluated like a finalize block).
    if let Some(i) = s.find("command (") {
        let op = s[i + 9..].split_whitespace().next().unwrap_or("?");
        let detail = if op == "cast" { " (lossy cast)" } else { "" };
        return format!("instruction `{op}` failed{detail}");
    }
    let s = s.trim_start_matches("ledger: ");
    // snarkVM's arithmetic halts: "Integer power failed on: 5u8 and 5u32".
    let kind = s.split(" on: ").next().unwrap_or(s);
    let kind = kind.split(": ").next().unwrap_or(kind);
    let kind: String = kind.chars().map(|c| if c.is_ascii_digit() { '#' } else { c }).collect();
    kind.chars().take(90).collect()
}

fn check_one(seed: u64, cfg: &leo_smith::Config, run_cases: bool) -> Result1 {
    let start = Instant::now();
    let mut r = Result1 {
        seed,
        outcome: Outcome::Compiled,
        features: BTreeMap::new(),
        repairs: 0,
        lines: 0,
        source: String::new(),
        millis: 0,
    };
    let g = match std::panic::catch_unwind(|| leo_smith::generate(seed, cfg)) {
        Ok(g) => g,
        Err(p) => {
            r.outcome = Outcome::GeneratorPanic(panic_message(p));
            return r;
        }
    };
    r.features = g.stats.features.clone();
    r.repairs = g.stats.repairs;
    r.lines = g.stats.lines;
    r.source = g.source.clone();
    if leo_smith::generate(seed, cfg).source != g.source {
        r.outcome = Outcome::Nondeterministic;
        return r;
    }
    r.outcome = create_session_if_not_set_then(|_| {
        let programs = match compile(&g.program) {
            Ok(x) => x,
            Err(o) => return o,
        };
        if !run_cases {
            // Without running, still check that snarkVM can parse the bytecode.
            use std::str::FromStr as _;
            for (bytecode, _) in &programs {
                if let Err(e) = snarkvm::prelude::Program::<snarkvm::prelude::TestnetV0>::from_str(bytecode) {
                    if e.to_string().contains("MAX_PROGRAM_SIZE") {
                        return Outcome::TooLarge;
                    }
                    return Outcome::RunPanic(format!("bytecode does not parse: {}", first_error(&e.to_string())));
                }
            }
            return Outcome::Compiled;
        }
        run_compiled(programs, &g.cases)
    });
    r.millis = start.elapsed().as_millis();
    r
}

/// Runs the cases of compiled programs in snarkVM (with a ledger when any has `final` blocks).
fn run_compiled(programs: Vec<Bytecode>, cases: &[leo_smith::Case]) -> Outcome {
    let ledger = programs.iter().any(|(bc, _)| bc.contains("\nfinalize ") || bc.contains("async "));
    let config = run::Config {
        seed: 123456789,
        start_height: None,
        programs: programs.into_iter().map(|(bytecode, name)| run::Program { bytecode, name }).collect(),
        skip_proving: true,
    };
    let cases: Vec<run::Case> = cases
        .iter()
        .map(|c| run::Case {
            program_name: c.program.clone(),
            function: c.function.clone(),
            private_key: None,
            input: c.inputs.clone(),
            seed_mapping: vec![],
        })
        .collect();
    // View cases always take the path without a ledger: only it evaluates views (against the
    // deployed programs' in-memory state).
    let is_view = |c: &run::Case| {
        config.programs.iter().any(|p| p.name == c.program_name && p.bytecode.contains(&format!("\nview {}:", c.function)))
    };
    let (view_idx, call_idx): (Vec<usize>, Vec<usize>) = (0..cases.len()).partition(|&i| is_view(&cases[i]));
    let views: Vec<run::Case> = view_idx.iter().map(|&i| cases[i].clone()).collect();
    let cases: Vec<run::Case> = call_idx.iter().map(|&i| cases[i].clone()).collect();
    let n_all = view_idx.len() + call_idx.len();
    HALTS.with(|h| h.borrow_mut().clear());
    let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<Vec<String>, String> {
        let view_outs = if views.is_empty() { vec![] } else { evaluate(&config, &views)? };
        let call_outs = if !ledger { evaluate(&config, &cases)? } else {
            let outs = run::run_with_ledger(&config, std::slice::from_ref(&cases), |_, _| {}).map_err(|e| e.to_string())?;
            outs
                .into_iter()
                .flatten()
                .map(|o| match o.status {
                    run::ExecutionStatus::Accepted => "ok".to_string(),
                    run::ExecutionStatus::Halted(m) if m == "Unknown panic payload" => halt_reason(&take_halt()),
                    run::ExecutionStatus::Halted(m) => halt_reason(&m),
                    // Finalize failed: the transaction is rejected on chain.
                    run::ExecutionStatus::Rejected => "finalize failed (transaction rejected)".into(),
                    // Off-chain execution returned an error; the output holds it.
                    run::ExecutionStatus::None => halt_reason(&o.outcome.output.to_string()),
                    run::ExecutionStatus::Aborted(m) => format!("aborted: {}", m.unwrap_or_default()),
                })
                .collect::<Vec<_>>()
        };
        // Back in the cases' order.
        let mut all = vec![String::new(); n_all];
        for (i, o) in view_idx.iter().zip(view_outs).chain(call_idx.iter().zip(call_outs)) {
            all[*i] = o;
        }
        Ok(all)
    }));
    match ran {
        Ok(Ok(cases)) => Outcome::Ran { cases, ledger: ledger },
        Ok(Err(e)) if e.contains("MAX_PROGRAM_SIZE") || e.contains("exceeds the transaction spend limit") => Outcome::TooLarge,
        Ok(Err(e)) => Outcome::RunPanic(format!("runner error: {}", first_error(&e))),
        Err(p) => Outcome::RunPanic(panic_message(p)),
    }
}

/// A library section: `// --- library: NAME --- //`, then its source.
fn library_header(section: &str) -> Option<(String, &str)> {
    let mut offset = 0;
    for line in section.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("// --- library:") {
            let name = rest.trim_end_matches("--- //").trim().to_string();
            return Some((name, section[offset + line.len()..].trim_start_matches('\n')));
        }
        offset += line.len() + 1;
    }
    None
}

/// Runs cases without a ledger (`final { }` blocks are not run; views are evaluated).
fn evaluate(config: &run::Config, cases: &[run::Case]) -> Result<Vec<String>, String> {
    let outs = run::run_without_ledger(config, cases).map_err(|e| e.to_string())?;
    Ok(outs
        .into_iter()
        .map(|o| match o.status {
            run::EvaluationStatus::Success => "ok".to_string(),
            run::EvaluationStatus::Failed(e) if e == "Any { .. }" => halt_reason(&take_halt()),
            run::EvaluationStatus::Failed(e) => halt_reason(&e),
        })
        .collect())
}

/// The `[case]`s of a Leo execution-test header: `function = "f"` and `input = ["a", "b"]`.
fn header_cases(src: &str) -> Vec<leo_smith::Case> {
    let Some(header) = src.strip_prefix("/*").and_then(|s| s.split("*/").next()) else { return vec![] };
    let mut cases = Vec::new();
    for block in header.split("[case]").skip(1) {
        let field = |key: &str| block.lines().find_map(|l| l.trim().strip_prefix(key).map(|v| v.trim().trim_start_matches('=').trim().to_string()));
        let Some(function) = field("function") else { continue };
        let program = field("program").unwrap_or_default().trim_matches('"').to_string();
        let inputs = field("input").unwrap_or_default();
        // The inputs are quoted strings; the text between the quotes never contains quotes.
        let inputs = inputs.split('"').skip(1).step_by(2).map(str::to_string).collect();
        cases.push(leo_smith::Case { program, function: function.trim_matches('"').to_string(), inputs });
    }
    cases
}

fn main() {
    let mut cfg = leo_smith::Config::default();
    let (mut seed, mut count) = (0u64, 200u64);
    let mut jobs = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let mut run_cases = true;
    let mut keep: Option<PathBuf> = None;
    install_hook();
    let _ = tracing::subscriber::set_global_default(Quiet);
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let mut val = || args.next().expect("missing value");
        match a.as_str() {
            "--seed" => seed = val().parse().expect("--seed N"),
            "--count" => count = val().parse().expect("--count N"),
            "--jobs" | "-j" => jobs = val().parse().expect("--jobs N"),
            "--no-run" => run_cases = false,
            "--keep" => keep = Some(PathBuf::from(val())),
            "--int-model" => {
                // Differential test of the generator's integer model against snarkVM.
                let n: usize = val().parse().expect("--int-model N");
                let rep = int_model::run(seed, n);
                println!(
                    "integer model vs snarkVM console: {} checks ({} halting), {} operations disagree",
                    rep.checks,
                    rep.halts,
                    rep.mismatches.len()
                );
                for (op, (k, ex)) in &rep.mismatches {
                    println!("  {op}: {k} mismatches, e.g. {ex}");
                }
                std::process::exit(i32::from(!rep.mismatches.is_empty()));
            }
            "--reduce" => {
                // Shrink a program while the compiler's outcome still contains the given text.
                let path = PathBuf::from(val());
                let pattern = val();
                let src = std::fs::read_to_string(&path).expect("readable file");
                let small = reduce(&src, &pattern);
                let out = path.with_extension("min.leo");
                std::fs::write(&out, &small).unwrap();
                println!("{} -> {} lines: {}", src.lines().count(), small.lines().count(), out.display());
                return;
            }
            "--file" => {
                // Compile one Leo file (a program, optionally preceded by a header comment) and print
                // the result; then run the `[case]`s of the header, if any.
                let src = std::fs::read_to_string(val()).expect("readable file");
                let cases = header_cases(&src);
                let out = create_session_if_not_set_then(|_| match compile(&src) {
                    Ok(programs) if !cases.is_empty() => {
                        let bc = programs.iter().map(|(b, _)| b.as_str()).collect::<Vec<_>>().join("\n");
                        let ran = run_compiled(programs, &cases);
                        let results = match ran {
                            Outcome::Ran { cases: results, .. } => cases
                                .iter()
                                .zip(results)
                                .map(|(c, r)| format!("  {}({}): {r}", c.function, c.inputs.join(", ")))
                                .collect::<Vec<_>>()
                                .join("\n"),
                            other => format!("  {other:?}"),
                        };
                        format!("OK\n{bc}\ncases:\n{results}")
                    }
                    Ok(programs) => format!("OK\n{}", programs.iter().map(|(b, _)| b.as_str()).collect::<Vec<_>>().join("\n")),
                    Err(o) => format!("{o:?}"),
                });
                println!("{out}");
                return;
            }
            "--set" => {
                let kv = val();
                let (k, v) = kv.split_once('=').expect("--set key=value");
                cfg.set(k, v).unwrap_or_else(|e| panic!("{e}"));
            }
            other => panic!("unknown argument {other}"),
        }
    }

    let start = Instant::now();
    let next = AtomicU64::new(seed);
    let results = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..jobs {
            s.spawn(|| {
                loop {
                    let sd = next.fetch_add(1, Ordering::SeqCst);
                    if sd >= seed + count {
                        break;
                    }
                    let cfg = cfg.clone();
                    let r = std::thread::Builder::new()
                        .stack_size(256 << 20)
                        .spawn(move || check_one(sd, &cfg, run_cases))
                        .unwrap()
                        .join()
                        .unwrap_or_else(|_| Result1 {
                            seed: sd,
                            outcome: Outcome::RunPanic("thread died".into()),
                            features: BTreeMap::new(),
                            repairs: 0,
                            lines: 0,
                            source: String::new(),
                            millis: 0,
                        });
                    results.lock().unwrap().push(r);
                }
            });
        }
    });
    let mut results = results.into_inner().unwrap();
    results.sort_by_key(|r| r.seed);
    report(&results, &cfg, start.elapsed().as_secs_f64(), run_cases);

    if let Some(dir) = keep {
        std::fs::create_dir_all(&dir).unwrap();
        for r in &results {
            if !matches!(r.outcome, Outcome::Ran { .. } | Outcome::Compiled | Outcome::TooLarge) {
                std::fs::write(dir.join(format!("smith_{}.leo", r.seed)), &r.source).unwrap();
            }
        }
        println!("\nPrograms with problems written to {}", dir.display());
    }
    let bad = results.iter().any(|r| !matches!(r.outcome, Outcome::Ran { .. } | Outcome::Compiled | Outcome::TooLarge));
    std::process::exit(i32::from(bad));
}

fn report(results: &[Result1], cfg: &leo_smith::Config, secs: f64, ran: bool) {
    let n = results.len();
    let count = |f: &dyn Fn(&Outcome) -> bool| results.iter().filter(|r| f(&r.outcome)).count();
    let accepted = count(&|o| matches!(o, Outcome::Ran { .. } | Outcome::Compiled | Outcome::RunPanic(_) | Outcome::TooLarge));
    println!("leo-smith {} check: {n} programs (config: {}) in {secs:.1}s", leo_smith::VERSION, cfg.describe());
    println!("  accepted by the compiler: {accepted}/{n} ({:.1}%)", 100.0 * accepted as f64 / n.max(1) as f64);
    for (label, f) in [
        ("nondeterministic", &(|o: &Outcome| matches!(o, Outcome::Nondeterministic)) as &dyn Fn(&Outcome) -> bool),
        ("generator panics", &|o| matches!(o, Outcome::GeneratorPanic(_))),
        ("compile rejections", &|o| matches!(o, Outcome::CompileRejected(_))),
        ("COMPILER PANICS", &|o| matches!(o, Outcome::CompilerPanic(_))),
        ("COMPILE RETURNED OK DESPITE ERRORS", &|o| matches!(o, Outcome::OkWithErrors(_))),
        ("runner errors/panics", &|o| matches!(o, Outcome::RunPanic(_))),
        ("over snarkVM's program size or view cost limit (not run, not a failure)", &|o| matches!(o, Outcome::TooLarge)),
    ] {
        let k = count(f);
        if k > 0 {
            println!("  {label}: {k}");
            for r in results.iter().filter(|r| f(&r.outcome)).take(8) {
                let msg = match &r.outcome {
                    Outcome::GeneratorPanic(m)
                    | Outcome::CompileRejected(m)
                    | Outcome::CompilerPanic(m)
                    | Outcome::OkWithErrors(m)
                    | Outcome::RunPanic(m) => m.clone(),
                    _ => String::new(),
                };
                println!("      seed {}: {}", r.seed, msg.chars().take(260).collect::<String>());
            }
        }
    }

    let lines: usize = results.iter().map(|r| r.lines).sum();
    let repairs: usize = results.iter().map(|r| r.repairs).sum();
    println!("  average program: {:.0} lines, {:.1} safety rewrites", lines as f64 / n as f64, repairs as f64 / n as f64);

    if ran {
        let mut total = 0;
        let mut ok = 0;
        let mut reasons: BTreeMap<String, (usize, u64)> = BTreeMap::new();
        let (mut ledger_progs, mut always_halt, mut never_halt, mut mixed) = (0, 0, 0, 0);
        let mut slowest = 0u128;
        for r in results {
            if let Outcome::Ran { cases, ledger } = &r.outcome {
                ledger_progs += usize::from(*ledger);
                slowest = slowest.max(r.millis);
                let k = cases.iter().filter(|c| *c == "ok").count();
                total += cases.len();
                ok += k;
                match (k, cases.len()) {
                    (0, l) if l > 0 => always_halt += 1,
                    (k, l) if k == l => never_halt += 1,
                    _ => mixed += 1,
                }
                for c in cases.iter().filter(|c| *c != "ok") {
                    reasons.entry(c.clone()).or_insert((0, r.seed)).0 += 1;
                }
            }
        }
        println!(
            "  executed {total} cases: {ok} completed, {} halted ({:.0}%); {ledger_progs} programs needed a ledger (finalize)",
            total - ok,
            100.0 * (total - ok) as f64 / total.max(1) as f64
        );
        println!(
            "  per program: {never_halt} never halt, {mixed} halt on some inputs, {always_halt} halt on every input; slowest {slowest} ms"
        );
        let mut reasons: Vec<_> = reasons.into_iter().collect();
        reasons.sort_by_key(|r| std::cmp::Reverse(r.1.0));
        println!("  halts by kind (count, example seed):");
        for (m, (k, seed)) in reasons.iter().take(20) {
            println!("      {k:5}  {m:<70} seed {seed}");
        }
    }

    let mut features: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for r in results {
        for (f, k) in &r.features {
            let e = features.entry(f.clone()).or_default();
            e.0 += k;
            e.1 += 1;
        }
    }
    println!("  feature coverage (occurrences / programs using it):");
    let items: Vec<String> = features.iter().map(|(f, (k, p))| format!("{f} {k}/{p}")).collect();
    for chunk in items.chunks(5) {
        println!("      {}", chunk.join("   "));
    }
}

/// The compiler's outcome as text, with panics caught and silenced.
fn outcome_text(src: &str) -> String {
    use std::str::FromStr as _;
    create_session_if_not_set_then(|_| match compile(src) {
        // Bytecode that snarkVM cannot parse is an outcome of its own.
        Ok(programs) => programs
            .iter()
            .find_map(|(bc, _)| snarkvm::prelude::Program::<snarkvm::prelude::TestnetV0>::from_str(bc).err())
            .map_or("OK".to_string(), |e| format!("BytecodeUnparsable({e})")),
        Err(o) => format!("{o:?}"),
    })
}

/// A simple delta-debugging reducer over lines: tries deleting brace-balanced blocks, then
/// chunks of lines of decreasing size, until no deletion keeps the outcome interesting.
fn reduce(src: &str, pattern: &str) -> String {
    install_hook();
    let interesting = |lines: &[String]| outcome_text(&lines.join("\n")).contains(pattern);
    let mut lines: Vec<String> = src.lines().map(str::to_string).collect();
    if !interesting(&lines) {
        eprintln!("the input is not interesting: {}", outcome_text(src));
        std::process::exit(2);
    }
    // Drop the header comment and blank lines first.
    let trimmed: Vec<String> = {
        let body = src.find("*/").map(|i| &src[i + 2..]).unwrap_or(src);
        body.lines().filter(|l| !l.trim().is_empty() && !l.trim_start().starts_with("//")).map(str::to_string).collect()
    };
    if interesting(&trimmed) {
        lines = trimmed;
    }
    loop {
        let before = lines.len();
        // 1. Brace-balanced blocks, largest first.
        let mut i = 0;
        while i < lines.len() {
            if lines[i].trim_end().ends_with('{') {
                let mut depth = 0i32;
                let mut end = None;
                for (j, l) in lines.iter().enumerate().skip(i) {
                    depth += l.matches('{').count() as i32 - l.matches('}').count() as i32;
                    if depth <= 0 {
                        end = Some(j);
                        break;
                    }
                }
                if let Some(end) = end.filter(|&e| e > i) {
                    let mut cand = lines.clone();
                    // If the closing line continues (`} else {`), keep it balanced by deleting
                    // only the body.
                    let closing = cand[end].trim().to_string();
                    if closing == "}" || closing == "};" || closing == "});" {
                        cand.drain(i..=end);
                    } else {
                        cand.drain(i + 1..end);
                    }
                    if cand.len() < lines.len() && interesting(&cand) {
                        lines = cand;
                        continue;
                    }
                }
            }
            i += 1;
        }
        // 2. Chunks of lines.
        let mut chunk = (lines.len() / 2).max(1);
        while chunk >= 1 {
            let mut start = 0;
            while start < lines.len() {
                let mut cand = lines.clone();
                cand.drain(start..(start + chunk).min(lines.len()));
                if interesting(&cand) {
                    lines = cand;
                } else {
                    start += chunk;
                }
            }
            if chunk == 1 {
                break;
            }
            chunk /= 2;
        }
        if lines.len() == before {
            break;
        }
    }
    lines.join("\n") + "\n"
}
