# leo-smith

A Csmith-style random program generator for [Leo](https://github.com/aleo-labs-protocol/leo), and a checker that compiles the programs with the Leo compiler and runs them in snarkVM.

| crate | what it is | depends on |
|---|---|---|
| `leo-smith/` | the generator: random, well-typed Leo programs with input cases | the Rust standard library only |
| `leo-smith-check/` | compiles each program, runs its cases in snarkVM, reduces failures | the Leo compiler (pinned by git commit) and snarkVM 5.0.0 |

```sh
cargo build
./target/debug/leo-smith --seed 42                              # print one program with its cases
./target/debug/leo-smith-check --seed 0 --count 200 --jobs 12   # generate, compile and run 200 programs
./target/debug/leo-smith-check --file prog.leo                  # compile and run one file
./target/debug/leo-smith-check --reduce prog.leo 'error text'   # shrink a failing file
cargo test
```

The first build compiles Leo and snarkVM from source and takes a few minutes.

A file holds one or more programs in Leo's own test format: programs (or libraries) separated by `// --- Next Program --- //`, each importing the ones before it and followed by its module files (`// --- Next Module: m0/sub.leo --- //`). The last program is the one compiled. A comment block at the top lists its `[case]`s.

## Choosing the compiler under test

The root `Cargo.toml` pins Leo 4.5.0 (commit `593acddc4d`). To test another commit, change `rev` there. To test a local checkout, for example one with a fix applied, replace each Leo dependency's `git` and `rev` with `path = "../leo/crates/<crate>"`. The generated programs use Leo 4.5 syntax.

See `leo-smith/README.md` for language coverage, configuration and results.

## License

MIT; see `LICENSE`. `leo-smith` depends only on the Rust standard library. `leo-smith-check` links the Leo compiler crates (GPL-3.0) and snarkVM (Apache-2.0), so a distributed `leo-smith-check` binary is subject to the GPL-3.0 as well.
