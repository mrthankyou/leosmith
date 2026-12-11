//! Differential test of `leo_smith::int` (the generator's model of Aleo integer semantics,
//! which the safety pass relies on) against snarkVM's console integers, the reference
//! semantics of the VM.
//!
//! For random edge-biased operands of every integer type, each operation is computed by both;
//! they must agree on whether it halts and, if not, on the result.

use leo_smith::{
    ast::{IntTy, Lit},
    int::{self, Int},
    rng::Rng,
};
use snarkvm::{
    console::{
        network::{TestnetV0, environment::Console},
        prelude::*,
        program::{Literal, LiteralType},
        types::integers::Integer,
    },
};
use std::{collections::BTreeMap, panic::AssertUnwindSafe, str::FromStr};

fn edge(rng: &mut Rng, t: IntTy) -> Int {
    match rng.below(10) {
        0 => Int::ZERO,
        1 => Int::ONE,
        2 if t.signed() => Int::new(true, 1),
        3 => Int::max(t),
        4 => Int::min(t),
        5 => Int::new(false, Int::max(t).mag - 1),
        6 if t.signed() => Int::new(true, Int::min(t).mag - 1),
        7 => Int::new(rng.chance(0.5) && t.signed(), rng.range(2, 16) as u128),
        _ => Int::from_bits(t, rng.next_u128()),
    }
}

fn magnitude(rng: &mut Rng) -> u128 {
    *rng.pick(&[0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 4294967295])
}

fn lit(t: IntTy, v: Int) -> String {
    Lit::Int(t, v).to_string()
}

fn model(r: Result<Int, ()>, t: IntTy) -> Option<String> {
    r.ok().map(|v| lit(t, v))
}

/// Runs `f`, turning a VM halt (a panic) into `None`.
fn vm(f: impl FnOnce() -> String) -> Option<String> {
    std::panic::catch_unwind(AssertUnwindSafe(f)).ok()
}

#[derive(Default)]
pub struct Report {
    pub checks: usize,
    pub halts: usize,
    /// Operation name -> (count, first example).
    pub mismatches: BTreeMap<String, (usize, String)>,
}

impl Report {
    fn record(&mut self, op: &str, operands: String, model: Option<String>, vm: Option<String>) {
        self.checks += 1;
        self.halts += usize::from(vm.is_none());
        if model != vm {
            let e = self.mismatches.entry(op.to_string()).or_insert((0, String::new()));
            e.0 += 1;
            if e.1.is_empty() {
                e.1 = format!("{operands}: model {model:?}, snarkVM {vm:?}");
            }
        }
    }
}

macro_rules! check_type {
    ($prim:ty, $t:expr, $rng:expr, $n:expr, $rep:expr) => {{
        type T = Integer<Console, $prim>;
        type M = Integer<Console, u32>;
        let t: IntTy = $t;
        let parse = |v: Int| T::from_str(&lit(t, v)).unwrap();
        for _ in 0..$n {
            let (a, b) = (edge($rng, t), edge($rng, t));
            let s = magnitude($rng);
            let (x, y) = (parse(a), parse(b));
            let m = M::from_str(&format!("{s}u32")).unwrap();
            let ab = format!("{} {}", lit(t, a), lit(t, b));
            let am = format!("{} {s}u32", lit(t, a));
            macro_rules! bin {
                ($name:literal, $model:expr, $vm:expr) => {
                    $rep.record($name, ab.clone(), model($model, t), vm(|| $vm.to_string()))
                };
            }
            macro_rules! mag {
                ($name:literal, $model:expr, $vm:expr) => {
                    $rep.record($name, am.clone(), model($model, t), vm(|| $vm.to_string()))
                };
            }
            bin!("add", int::add(t, a, b), x + y);
            bin!("add_wrapped", Ok(int::add_w(t, a, b)), x.add_wrapped(&y));
            bin!("sub", int::sub(t, a, b), x - y);
            bin!("sub_wrapped", Ok(int::sub_w(t, a, b)), x.sub_wrapped(&y));
            bin!("mul", int::mul(t, a, b), x * y);
            bin!("mul_wrapped", Ok(int::mul_w(t, a, b)), x.mul_wrapped(&y));
            bin!("div", int::div(t, a, b), x / y);
            bin!("div_wrapped", int::div_w(t, a, b), x.div_wrapped(&y));
            bin!("rem", int::rem(t, a, b), x % y);
            bin!("rem_wrapped", int::rem_w(t, a, b), x.rem_wrapped(&y));
            if !t.signed() {
                bin!("mod", int::modulo(t, a, b), x.modulo(&y));
            }
            bin!("and", Ok(int::bitand(t, a, b)), x & y);
            bin!("or", Ok(int::bitor(t, a, b)), x | y);
            bin!("xor", Ok(int::bitxor(t, a, b)), x ^ y);
            mag!("pow", int::pow(t, a, s), x.pow(m));
            mag!("pow_wrapped", Ok(int::pow_w(t, a, s)), x.pow_wrapped(&m));
            mag!("shl", int::shl(t, a, s), x << m);
            mag!("shl_wrapped", Ok(int::shl_w(t, a, s)), x.shl_wrapped(&m));
            mag!("shr", int::shr(t, a, s), x >> m);
            mag!("shr_wrapped", Ok(int::shr_w(t, a, s)), x.shr_wrapped(&m));
            let a1 = lit(t, a);
            $rep.record("not", a1.clone(), model(Ok(int::bitnot(t, a)), t), vm(|| (!x).to_string()));
            if t.signed() {
                $rep.record("neg", a1.clone(), model(int::neg(t, a), t), vm(|| (-x).to_string()));
                $rep.record("abs", a1.clone(), model(int::abs(t, a), t), vm(|| x.abs_checked().to_string()));
                $rep.record("abs_wrapped", a1.clone(), model(Ok(int::abs_w(t, a)), t), vm(|| x.abs_wrapped().to_string()));
            }
            // `(0T).sub_wrapped(x)` is how the generator spells wrapping negation.
            $rep.record("neg_wrapped", a1.clone(), model(Ok(int::neg_w(t, a)), t), vm(|| {
                parse(Int::ZERO).sub_wrapped(&x).to_string()
            }));
            // `as` is Aleo's checked `cast`.
            for to in IntTy::ALL {
                let reference = Literal::<TestnetV0>::from_str(&a1)
                    .unwrap()
                    .cast(LiteralType::from_str(to.name()).unwrap())
                    .ok()
                    .map(|l| l.to_string());
                $rep.record(
                    &format!("cast to {}", to.name()),
                    a1.clone(),
                    model(int::cast(to, a), to),
                    reference,
                );
            }
        }
    }};
}

pub fn run(seed: u64, n: usize) -> Report {
    let mut rng = Rng::new(seed);
    let mut rep = Report::default();
    check_type!(u8, IntTy::U8, &mut rng, n, rep);
    check_type!(u16, IntTy::U16, &mut rng, n, rep);
    check_type!(u32, IntTy::U32, &mut rng, n, rep);
    check_type!(u64, IntTy::U64, &mut rng, n, rep);
    check_type!(u128, IntTy::U128, &mut rng, n, rep);
    check_type!(i8, IntTy::I8, &mut rng, n, rep);
    check_type!(i16, IntTy::I16, &mut rng, n, rep);
    check_type!(i32, IntTy::I32, &mut rng, n, rep);
    check_type!(i64, IntTy::I64, &mut rng, n, rep);
    check_type!(i128, IntTy::I128, &mut rng, n, rep);
    rep
}
