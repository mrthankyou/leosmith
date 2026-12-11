//! leo-smith CLI.
//!
//!   leo-smith [--seed N] [--count K] [--out DIR] [--set key=value]...
//!
//! Without `--out`, prints the program for `--seed` to stdout. With `--out`, writes
//! `DIR/smith_<seed>.leo` for seeds `N..N+K`.

use std::path::PathBuf;

fn main() {
    let mut cfg = leo_smith::Config::default();
    let mut seed = 0u64;
    let mut count = 1u64;
    let mut out: Option<PathBuf> = None;
    let mut args = std::env::args().skip(1);
    let usage = "usage: leo-smith [--seed N] [--count K] [--out DIR] [--set key=value]...";
    while let Some(a) = args.next() {
        let mut val = || args.next().unwrap_or_else(|| fail(usage));
        match a.as_str() {
            "--seed" => seed = val().parse().unwrap_or_else(|_| fail("--seed takes a number")),
            "--count" => count = val().parse().unwrap_or_else(|_| fail("--count takes a number")),
            "--out" => out = Some(PathBuf::from(val())),
            "--set" => {
                let kv = val();
                let (k, v) = kv.split_once('=').unwrap_or_else(|| fail("--set takes key=value"));
                cfg.set(k, v).unwrap_or_else(|e| fail(&e));
            }
            "--help" | "-h" => {
                println!("{usage}\n\nConfig keys (defaults):\n{:#?}", leo_smith::Config::default());
                return;
            }
            _ => fail(usage),
        }
    }
    match out {
        None => {
            for s in seed..seed + count {
                print!("{}", leo_smith::generate(s, &cfg).source);
            }
        }
        Some(dir) => {
            std::fs::create_dir_all(&dir).unwrap_or_else(|e| fail(&format!("{}: {e}", dir.display())));
            for s in seed..seed + count {
                let g = leo_smith::generate(s, &cfg);
                let path = dir.join(format!("smith_{s}.leo"));
                std::fs::write(&path, &g.source).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
            }
            eprintln!("wrote {count} programs to {}", dir.display());
        }
    }
}

fn fail(msg: &str) -> ! {
    eprintln!("{msg}");
    std::process::exit(2)
}
