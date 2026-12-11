# leo-smith: a Csmith-style random program generator for Leo

`leo-smith` generates random, valid Leo programs together with input cases. They can halt at run time like real code. It is the shared program source for three Aleo compiler verifiers:
- **#1, pass invariants** (`leo-verify`): more varied programs than Leo's own tests.
- **#2, differential execution:** run each program under several compiler configurations and compare outputs case by case.
- **#3, SMT translation validation:** small, loop-bounded functions over integers, bools and fields.

The crate is std-only and shares no code with the compiler, so its view of the language is independent of the implementation under test.

```sh
cargo build                                         # from the repository root
./target/debug/leo-smith --seed 42                     # one program (with its cases) to stdout
./target/debug/leo-smith --seed 0 --count 500 --out corpus/
./target/debug/leo-smith --seed 7 --set raw_prob=0.5 --set onchain=false
./target/debug/leo-smith --help                        # all config keys and defaults
```

```rust
let g = leo_smith::generate(seed, &leo_smith::Config::default());
g.program        // the Leo source
g.source         // header with the [case]s, then the program (a Leo execution-test file)
g.cases          // Vec<Case { function, inputs: Vec<String> }>, inputs as Aleo literals
g.has_finalize   // needs a ledger (run_with_ledger) to run the `final { }` blocks
g.stats.features // occurrences of each language feature, e.g. "op.Shl", "stmt.else_if"
```

The header format is that of Leo's execution tests (`tests/tests/execution/*.leo` in the Leo repository), so a generated file runs unchanged in Leo's test harness and in `leo-verify`.

## What every program guarantees

- **Well-typed by construction.** A type is chosen first, then an expression of that type, so there is no generate-and-filter step.
- **No compile-time halts.** Leo rejects a program in which a halting operation has compile-time-constant operands (`[ECEV0378000] ... failed at compile time`). The safety pass (below) finds every such operation and replaces it with a total one.
- **Halts preserved at run time.** Checked `+ - * / % ** << >>`, `mod`, lossy `as`, `-`/`abs()` of signed values, `inv()`, `square_root()`, `assert*`, and `mapping.get` all stay whenever their outcome depends on the inputs or on chain state. With the defaults, about 30% of cases halt.
- **Deterministic.** The same `(seed, Config, leo-smith version)` always gives the same file. Inputs come from a separate random stream, so changing `cases_per_entry` does not change the program.
- **Within Aleo's limits.** At most 32 `set`/`remove` commands per `final` block, counted per loop iteration and over both branches, and at most 100 `if`s per on-chain block (snarkVM allows 255 branch positions per finalize), both including inlined `final fn`s. Inputs are in range for their types.

## Language coverage

- **Types:** all ten integer types, `bool`, `field` (small values, `p-1`, and values up to 2^252), `address`, `group` (`0group`, `group::GEN` and their multiples), `scalar`, `signature` (valid and invalid ones), optionals `T?` (in locals, arrays, helper signatures and struct fields), arrays (nested), structs (nested, used in arrays and mappings), tuples (multiple returns), `dyn record`, generic structs `struct W::[N: u32] { ... }` with one to three instantiations `W::[n]` (as `let`s, helper and entry parameters, helper results, struct updates, element writes and `==`).
- **Operators:**
  - every binary operator, in infix form and as method calls (`add`, `add_wrapped`, `sub_wrapped`, `mul_wrapped`, `div_wrapped`, `rem_wrapped`, `mod`, `pow`, `pow_wrapped`, `shl[_wrapped]`, `shr[_wrapped]`, `and`, `or`, `xor`, `nand`, `nor`, comparisons);
  - unary `-`, `!`, `abs[_wrapped]`, `square`, `double`, `inv`, `square_root`, `to_x_coordinate`, `to_y_coordinate`;
  - `group` arithmetic (`+`, `-`, negation, `double`, scalar multiplication `g * s`) and `scalar` addition and comparisons;
  - casts between integers, from `bool`, to `field` (negative integers, addresses, groups and scalars included), between `address` and `group`, and to `scalar`; lossy casts (to and from `group` and `scalar` too) in raw form; ternaries;
  - optionals: `none`, values where a `T?` is expected, `unwrap_or`, `unwrap` (raw form), `==` / `!=` between optionals;
  - hashes with all fifteen algorithms (BHP, Pedersen, Poseidon, Keccak, SHA3) to `field`, `address`, `group`, `scalar` and integers, in the forms `BHP256::hash_to_field(x)`, `BHP256::hash_to_field_raw(x)` and `std::hash::bhp256::hash_u8_to_field(x)`, over inputs of any type each form accepts;
  - commitments with the BHP and Pedersen algorithms to `field`, `group` and `address`, as `BHP256::commit_to_field(x, r)` and `std::commit::bhp256::commit_u8_to_field(x, r)`;
  - chain and program context: `std::ctx::caller()`, `signer()`, `addr()` and `id()` off-chain; `block_height()`, `block_timestamp()`, `network_id()`, `edition()`, `program_owner()`, `addr()`, `id()` and `checksum()` in `final { }` blocks, `final fn`s and views;
  - other programs' (and this one's) `std::prog::checksum::[p.aleo]()`, `edition` and `program_owner` in `final` code; checksums compared, hashed and stored whole;
  - signature verification, `s.verify(addr, msg)` and `signature::verify(s, addr, msg)`, with messages of any type (some signatures verify, most do not);
  - `std::grp`: `generator()`, `aleo_generator()`, elements of `aleo_generator_powers()`, `to_x_coordinate` and `to_y_coordinate`;
  - `std::serialize`: `to_bits_T` and `to_bits_raw_T` (single bits read from the result), and `from_bits_T` / `from_bits_raw_T` as round trips, as same-width reinterpretations (`u8` bits as `i8`, `address` bits as `field`) and, in raw form, from bits that do not decode;
  - `std::rand::chacha_T()` for every primitive type in on-chain code;
  - `std::sig::verify_schnorr`, `verify_ecdsa_digest` and `verify_ecdsa_digest_eth` in on-chain code, with valid and invalid signatures (malformed ones in raw form);
  - type inference: unsuffixed literals wherever a type is expected (annotated `let`s, call arguments, struct fields, returns, assignments, `unwrap_or` defaults) or given by the other operand (`x + 3`, `x < 4`), and `let x = e;` without a type;
  - tuple access: `t.0` on a tuple bound whole (`let t = h(x);`) and `h(x).1` on a call.
- **Statements:**
  - `let`, global and local `const` declarations, tuple destructuring, assignment to variables, array elements and struct fields (nested), and every compound operator (on integers, `field` and `bool`, including `&&=` and `||=`);
  - `if` / `else if` / `else`, `for` loops (nested, signed ones over negative ranges, with indices taken from loop variables), `assert`, `assert_eq`, `assert_neq`, early `return`.
- **Functions and on-chain code:**
  - helper `fn`s, which are inlined or become closures, some annotated `@no_inline` or `@inline`;
  - `final fn`s (generic ones too), called from `final { }` blocks and from each other, as statements or for their results;
  - `view fn`s that read mappings, storage and chain context (also another program's), evaluated with their own cases, and called from `final { }` blocks and `final fn`s (this program's views and an imported program's, `p.aleo::v(k)`);
  - modules (about 30% of programs): consts, structs (generic ones too), helpers and `final fn`s declared in module files (`// --- Next Module: m0.leo --- //`, also nested ones such as `m0/sub.leo`), all `export`ed. The program names them by path from its root (`m0::f`, `m0::sub::S`), and module code names the program's other items by path from the program (`p.aleo::m1::K`, `p.aleo::f`), including its mappings, views and the interfaces it declares for dynamic reads (`p.aleo::J0@('q')::m`);
  - libraries (`// --- library: NAME --- //` sections, about 30% of seeds): exported consts, structs, functions and generic functions, used as `lib::name` from entries, helpers, `final` code and views;
  - const-generic helpers `fn g::[N: u32](xs: [T; N], a: T)`, called with several `N`, and helpers `fn c::[C: T](...)` with a const parameter of any primitive type (`bool`, integers, `field`, `group`, `scalar`, `address`), called with literals (suffixed or not) and global constants;
  - entry functions with `public` / `private` modes, with or without return values;
  - mappings with `get`, `get_or_use`, `contains`, `set` and `remove`, keyed by scalars, structs or arrays;
  - `final { }` blocks that capture off-chain values and call helpers;
  - `storage` variables and vectors: `s = e`, `s = none`, reads as optionals; `push`, `pop`, `get`, `set`, `swap_remove`, `len`, `clear` (all counted toward the write limit);
  - records: `record R { owner: address, ... }` built (with `..base` too), updated and output by entries, read field by field;
  - constructors: `@noupgrade`, `@admin(address = ...)`, `@custom` ones that initialize mappings and storage at deployment and check the owner on upgrade, and `@checksum(mapping = ..., key = ...)` governed by a `[u8; 32]` mapping of this program (which its `final` code fills with checksums) or of an imported one;
  - imports: about 30% of on-chain seeds generate a second program that the main one imports. The main program calls its entries (outside conditions, as the language requires), passes back the records they output (each spent once), runs the `Final`s they return in its own `final { }` block, and reads the imported program's mappings and storage there. The imported program's entries also have cases of their own;
  - chains: in 40% of those, the imported program imports a third one, which the main program may import too;
  - interfaces: half of the imported programs implement an exported `interface` (entries, `record`s, mappings and storage). The importer makes dynamic calls `p.aleo::I@(target)::f(...)`, with an identifier (`'p'`) or field target, sometimes through an interface it declares itself, and reads `I@(target)::m` and `I@(target)::s` in `final` code;
  - `dyn record`: casts of records (another program's, or new ones of this program), typed field reads (`let v: T = d.f;`), and records passed to and returned from dynamic calls;
  - struct literals with fields in any order, and struct update syntax `S { f: e, ..base }` overriding any subset of the fields, in any order.

Per-feature counts over 2000 programs are printed by `leo-smith-check`; every feature above appears in hundreds of programs.

Not in the language (Leo 4.5): strings, `constant` inputs, and `mod` on signed integers (`%` on signed integers is generated).

Not generated yet: generic structs in mappings, storage, records and other structs, generic structs with several parameters or as parameters of generic helpers (`fn g::[M: u32](w: W::[M])`), modules in libraries, an imported program's structs (in modules or not) named by the importer, `std::prog::function_checksum::[p.aleo, 'f']()`, interface inheritance, `identifier` values other than dynamic call targets (as entry inputs, for example), `dyn record` in helper signatures and entry outputs, dynamic calls to a program that does not implement the interface, and records as case inputs (records only reach entries from another program).

## How it works

`builder.rs` generates the AST. It keeps scopes, mutability, the loop variables usable as indices (with their ranges), and a budget for expression depth, statements, loop iterations and mapping writes. Every operation that can halt is emitted in its halting form with probability `raw_prob`, and otherwise in a total form:
- `add_wrapped` and friends;
- `a.div_wrapped(b | 1)` for division, remainder and `mod`;
- `& (bits-1)` on shift amounts and `& 3` on exponents, most of the time.

`safety.rs` then decides which halting operations the compiler would see with constant operands. It abstractly interprets the program the way Leo's constant folding sees it:
- Each value is `Known(lit)`, `Const` (a compile-time constant whose value the model doesn't know), or `Dyn` (depends on the inputs), and arrays and structs are tracked element-wise.
- Loops are unrolled.
- Helpers are interpreted at each call site, as inlining does. Uncalled helpers and generic templates are interpreted too, because they are compiled as well.
- Both branches of every `if` are visited.
- Early returns are combined under their path conditions. A return reached through constant conditions only may be the one the compiler keeps, so the result is constant wherever that return's value is.

It mirrors SsaConstPropagation's algebraic rules:
- `x+0`, `x*1`, `x*0`, `x&&false`, `x||true`, `x&0`, `x|0`, `x^0`, `x==x`;
- the ternary and phi rules (known condition; `c?true:false`; identical bool arms; identical variables);
- absorbing elements: a constant the model cannot evaluate may be `0`, `false` or `true`, so `c * x`, `c && x`, `c || x` and `c & x` count as constant even when `x` is dynamic;
- exact integer semantics (`int.rs`), and field arithmetic on small values and `p-1`;
- context values the compiler might know (`addr()`, `id()`, `edition()`, `network_id()`, `program_owner()`) and hashes of constant inputs count as constants; `caller()`, `signer()`, `block_height()` and `block_timestamp()` are runtime values. Hashes never halt: Pedersen inputs are kept within the type checker's size limits (and, in raw form, within the hash's bit limit), and raw Keccak/SHA3 inputs are whole bytes. Commitments are treated the same way;
- `group` and `scalar` operations never halt (only their lossy casts can), and are constant when their operands are. As in the compiler, `x*0` is not folded for them;
- storage reads, results of external calls and records passed in are runtime values;
- an optional is modelled as the pair the compiler lowers it to, `(is_some, val)`: `none` is `(false, some constant)`, `unwrap_or` is a ternary on `is_some`, and `unwrap` is `val` (its assertion stays a run-time halt).

A halting operation whose operands are constant, and which halts or might halt, is rewritten to its total form. So is one that always halts (`x / 0`, `x << 200u8`). A lossy constant cast is replaced by a literal. The pass repeats until nothing changes. Whenever it is unsure, the model leans toward "constant": an unneeded rewrite only loses a little runtime halting, while a missed one makes the program fail to compile.

`print.rs` prints fully parenthesized source and counts features. `builder::input_value` produces inputs biased toward edge cases (`0`, `1`, `-1`, `MIN`, `MAX`, `MAX-1`, `p-1`).

## Configuration

| key | default | meaning |
|-----|---------|---------|
| `raw_prob` | 0.15 | probability that a halting-capable operation is emitted in halting form (controls the halt rate) |
| `assert_weight` | 4 | relative weight of assertion statements (most are built to hold: `c \|\| !c`, `assert_eq(e, e)`) |
| `max_expr_depth` / `max_block_depth` / `max_stmts` | 3 / 3 / 10 | size of the program |
| `max_loop_iterations` | 16 | bound on the product of nested loop trip counts |
| `max_size` | 50000 | bound on a program's estimated size in AVM instructions after loop unrolling and inlining; a larger program is set aside and the next one drawn from the same stream (deterministic per seed). Keeps programs under snarkVM's size limit and compile times short. `SMITH_SIZE=1` prints the estimate. 0: no bound |
| `max_structs` / `max_helpers` / `max_entries` | 3 / 4 / 3 | number of declarations |
| `generic_prob` | 0.3 | probability that a helper is const-generic |
| `onchain`, `mapping_prob`, `final_prob` | true, 0.4, 0.6 | mappings and `final { }` blocks |
| `cases_per_entry` | 4 | input cases per entry function |
| `disable` | (none) | comma-separated features not to generate, e.g. `disable=final_calls,wide_fields`; the list is `leo_smith::FEATURES` |

## Validation: `leo-smith-check`

```sh
./target/debug/leo-smith-check [--seed S] [--count N] [--jobs J] [--no-run] [--keep DIR] [--set k=v]...
./target/debug/leo-smith-check --int-model 2000      # int.rs vs snarkVM console integers
./target/debug/leo-smith-check --file prog.leo       # compile one file, print bytecode or error, run its header's [case]s
./target/debug/leo-smith-check --reduce prog.leo 'error text'   # shrink while the outcome contains the text
```

For each seed it:
1. generates the program twice, to check determinism;
2. compiles it with `leo_compiler::Compiler`;
3. runs every case in snarkVM, using `run_without_ledger`, or `run_with_ledger` when there are `final` blocks. A file with two programs is compiled the way Leo's own test runner does it: the imported program is parsed into a stub, the main one is compiled with it, and both are deployed in order. With `--no-run`, it only checks that snarkVM can parse the bytecode.

It reports acceptance, compiler panics, `compile()` calls that returned `Ok` although errors were emitted, runner errors, halts by kind, and feature coverage, and writes problem programs to `--keep`. The reducer is a line- and block-level delta debugger; its outcome text includes `BytecodeUnparsable(...)` when the program compiles to bytecode that snarkVM cannot parse. Use an exact error text as the pattern: a loose one drifts to a different failure.

## Using it from a verifier

- **Differential execution (#2):** for each program, compile with different pass configurations, e.g. without `SsaConstPropagation`, CSE or DCE, or before and after a compiler change. Run `g.cases` against each and compare outputs and halt/no-halt case by case. snarkVM is the reference executor; there is no separate interpreter in this crate yet. `leo-smith-check` already shows how to compile and run a `Generated`.
- **Pass invariants (#1):** `leo-smith --count N --out DIR`, then `leo-verify DIR`.
- **SMT validation (#3):** generate with `onchain=false`, small `max_loop_iterations` and `max_stmts`, then translate each pass's input and output functions.

Debug aids: `SMITH_SAFETY_DEBUG=1 leo-smith ...` prints the abstract value of every `let`, and the operations on known operands that the model cannot evaluate exactly (mostly large field values). `SMITH_SAFETY_TRACE=v42 leo-smith ...` prints every subexpression of `let v42` with its abstract value. `SMITH_DEBUG=1 leo-smith-check ...` prints every panic and VM halt. `leo-verify --dump <Pass>` prints the program as a pass receives it.

## License

MIT; see `../LICENSE`.
