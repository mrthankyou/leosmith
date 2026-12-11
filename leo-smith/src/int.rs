//! Exact semantics of Leo/Aleo integer operations, used to decide at generation time
//! whether a compile-time-constant operation would halt (the compiler rejects those).
//!
//! Values are kept as sign + magnitude so every integer type up to `u128`/`i128` fits.
//! When in doubt the functions report a halt: a false "halts" only makes the generator
//! use a total operation, while a false "doesn't halt" would make the program fail to compile.

// `Err(())` means "the VM halts"; there is nothing more to say about the error.
#![allow(clippy::result_unit_err)]

use crate::ast::IntTy;
use std::cmp::Ordering;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub struct Int {
    pub neg: bool,
    pub mag: u128,
}

pub type R = Result<Int, ()>; // Err(()) = the operation halts.

fn mask(bits: u32) -> u128 {
    if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 }
}

impl Int {
    pub const ZERO: Int = Int { neg: false, mag: 0 };
    pub const ONE: Int = Int { neg: false, mag: 1 };

    pub fn new(neg: bool, mag: u128) -> Int {
        Int { neg: neg && mag != 0, mag }
    }

    pub fn from_i128(v: i128) -> Int {
        Int::new(v < 0, v.unsigned_abs())
    }

    pub fn is_zero(self) -> bool {
        self.mag == 0
    }

    pub fn max(t: IntTy) -> Int {
        if t.signed() { Int::new(false, (1u128 << (t.bits() - 1)) - 1) } else { Int::new(false, mask(t.bits())) }
    }

    pub fn min(t: IntTy) -> Int {
        if t.signed() { Int::new(true, 1u128 << (t.bits() - 1)) } else { Int::ZERO }
    }

    pub fn in_range(self, t: IntTy) -> bool {
        self.cmp_val(Int::min(t)) != Ordering::Less && self.cmp_val(Int::max(t)) != Ordering::Greater
    }

    pub fn cmp_val(self, o: Int) -> Ordering {
        match (self.neg, o.neg) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => self.mag.cmp(&o.mag),
            (true, true) => o.mag.cmp(&self.mag),
        }
    }

    pub fn to_bits(self, t: IntTy) -> u128 {
        let m = mask(t.bits());
        if self.neg { self.mag.wrapping_neg() & m } else { self.mag & m }
    }

    pub fn from_bits(t: IntTy, bits: u128) -> Int {
        let m = mask(t.bits());
        let b = bits & m;
        if t.signed() && (b >> (t.bits() - 1)) & 1 == 1 { Int::new(true, ((!b) & m) + 1) } else { Int::new(false, b) }
    }

    fn neg_exact(self) -> Int {
        Int::new(!self.neg, self.mag)
    }

    fn add_exact(self, o: Int) -> Option<Int> {
        if self.neg == o.neg {
            Some(Int::new(self.neg, self.mag.checked_add(o.mag)?))
        } else if self.mag >= o.mag {
            Some(Int::new(self.neg, self.mag - o.mag))
        } else {
            Some(Int::new(o.neg, o.mag - self.mag))
        }
    }

    fn mul_exact(self, o: Int) -> Option<Int> {
        Some(Int::new(self.neg != o.neg, self.mag.checked_mul(o.mag)?))
    }

    /// floor(self / 2^s), s < 128.
    fn floor_shr(self, s: u32) -> Int {
        if !self.neg {
            Int::new(false, self.mag >> s)
        } else {
            let d = 1u128 << s;
            Int::new(true, self.mag / d + u128::from(!self.mag.is_multiple_of(d)))
        }
    }
}

fn checked(t: IntTy, v: Option<Int>) -> R {
    match v {
        Some(v) if v.in_range(t) => Ok(v),
        _ => Err(()),
    }
}

fn wrap(t: IntTy, bits: u128) -> Int {
    Int::from_bits(t, bits)
}

pub fn add(t: IntTy, a: Int, b: Int) -> R {
    checked(t, a.add_exact(b))
}
pub fn sub(t: IntTy, a: Int, b: Int) -> R {
    checked(t, a.add_exact(b.neg_exact()))
}
pub fn mul(t: IntTy, a: Int, b: Int) -> R {
    checked(t, a.mul_exact(b))
}
pub fn add_w(t: IntTy, a: Int, b: Int) -> Int {
    wrap(t, a.to_bits(t).wrapping_add(b.to_bits(t)))
}
pub fn sub_w(t: IntTy, a: Int, b: Int) -> Int {
    wrap(t, a.to_bits(t).wrapping_sub(b.to_bits(t)))
}
pub fn mul_w(t: IntTy, a: Int, b: Int) -> Int {
    wrap(t, a.to_bits(t).wrapping_mul(b.to_bits(t)))
}

/// Checked division: halts on zero and on MIN / -1.
pub fn div(t: IntTy, a: Int, b: Int) -> R {
    if b.is_zero() {
        return Err(());
    }
    checked(t, Some(Int::new(a.neg != b.neg, a.mag / b.mag)))
}
/// Wrapping division: halts on zero only.
pub fn div_w(t: IntTy, a: Int, b: Int) -> R {
    if b.is_zero() {
        return Err(());
    }
    Ok(wrap(t, Int::new(a.neg != b.neg, a.mag / b.mag).to_bits(t)))
}
/// Checked remainder (sign of the dividend): halts on zero and, conservatively, on MIN % -1.
pub fn rem(t: IntTy, a: Int, b: Int) -> R {
    if b.is_zero() || (t.signed() && a == Int::min(t) && b == Int::new(true, 1)) {
        return Err(());
    }
    Ok(Int::new(a.neg, a.mag % b.mag))
}
pub fn rem_w(_t: IntTy, a: Int, b: Int) -> R {
    if b.is_zero() {
        return Err(());
    }
    Ok(Int::new(a.neg, a.mag % b.mag))
}
/// `mod` (unsigned types only).
pub fn modulo(t: IntTy, a: Int, b: Int) -> R {
    if b.is_zero() || t.signed() {
        return Err(());
    }
    Ok(Int::new(false, a.mag % b.mag))
}

pub fn pow(t: IntTy, a: Int, e: u128) -> R {
    let (mut result, mut base, mut e) = (Int::ONE, a, e);
    while e > 0 {
        if e & 1 == 1 {
            result = checked(t, result.mul_exact(base))?;
        }
        e >>= 1;
        if e > 0 {
            base = checked(t, base.mul_exact(base))?;
        }
    }
    Ok(result)
}
pub fn pow_w(t: IntTy, a: Int, e: u128) -> Int {
    let m = mask(t.bits());
    let (mut result, mut base, mut e) = (1u128, a.to_bits(t), e);
    while e > 0 {
        if e & 1 == 1 {
            result = result.wrapping_mul(base) & m;
        }
        e >>= 1;
        base = base.wrapping_mul(base) & m;
    }
    wrap(t, result)
}

pub fn shl(t: IntTy, a: Int, s: u128) -> R {
    if s >= t.bits() as u128 {
        return Err(());
    }
    let r = wrap(t, a.to_bits(t) << s);
    // Halts if bits are lost (shifting back does not restore the value).
    if r.floor_shr(s as u32) != a { Err(()) } else { Ok(r) }
}
pub fn shl_w(t: IntTy, a: Int, s: u128) -> Int {
    let s = (s % t.bits() as u128) as u32;
    wrap(t, if s == 0 { a.to_bits(t) } else { a.to_bits(t) << s })
}
pub fn shr(t: IntTy, a: Int, s: u128) -> R {
    if s >= t.bits() as u128 {
        return Err(());
    }
    Ok(shr_value(t, a, s as u32))
}
pub fn shr_w(t: IntTy, a: Int, s: u128) -> Int {
    shr_value(t, a, (s % t.bits() as u128) as u32)
}
fn shr_value(t: IntTy, a: Int, s: u32) -> Int {
    if t.signed() { a.floor_shr(s) } else { Int::new(false, a.mag >> s) }
}

pub fn bitand(t: IntTy, a: Int, b: Int) -> Int {
    wrap(t, a.to_bits(t) & b.to_bits(t))
}
pub fn bitor(t: IntTy, a: Int, b: Int) -> Int {
    wrap(t, a.to_bits(t) | b.to_bits(t))
}
pub fn bitxor(t: IntTy, a: Int, b: Int) -> Int {
    wrap(t, a.to_bits(t) ^ b.to_bits(t))
}
pub fn bitnot(t: IntTy, a: Int) -> Int {
    wrap(t, !a.to_bits(t))
}
pub fn neg(t: IntTy, a: Int) -> R {
    checked(t, Some(a.neg_exact()))
}
pub fn neg_w(t: IntTy, a: Int) -> Int {
    sub_w(t, Int::ZERO, a)
}
pub fn abs(t: IntTy, a: Int) -> R {
    checked(t, Some(Int::new(false, a.mag)))
}
pub fn abs_w(t: IntTy, a: Int) -> Int {
    wrap(t, Int::new(false, a.mag).to_bits(t))
}
pub fn cast(to: IntTy, a: Int) -> R {
    checked(to, Some(a))
}

#[cfg(test)]
mod tests {
    use super::*;
    use IntTy::*;
    fn i(v: i128) -> Int {
        Int::from_i128(v)
    }

    #[test]
    fn checked_vs_wrapped() {
        assert!(add(U8, i(255), i(1)).is_err());
        assert_eq!(add_w(U8, i(255), i(1)), i(0));
        assert!(sub(U8, i(0), i(1)).is_err());
        assert_eq!(sub_w(U8, i(0), i(1)), i(255));
        assert_eq!(sub_w(I8, i(-128), i(1)), i(127));
        assert!(div(I8, i(-128), i(-1)).is_err());
        assert_eq!(div_w(I8, i(-128), i(-1)), Ok(i(-128)));
        assert_eq!(rem_w(I8, i(-128), i(-1)), Ok(i(0)));
        assert_eq!(div(I8, i(-7), i(2)), Ok(i(-3)));
        assert_eq!(rem(I8, i(-7), i(2)), Ok(i(-1)));
        assert!(neg(I8, i(-128)).is_err());
        assert_eq!(abs_w(I8, i(-128)), i(-128));
        assert_eq!(pow(I8, i(-2), 7), Ok(i(-128)));
        assert!(pow(I8, i(2), 7).is_err());
        assert_eq!(pow_w(U8, i(16), 2), i(0));
        assert!(shl(U8, i(128), 1).is_err());
        assert_eq!(shl_w(U8, i(128), 1), i(0));
        assert_eq!(shl_w(I8, i(64), 2), i(0));
        assert_eq!(shl(I8, i(-64), 1), Ok(i(-128)));
        assert!(shl(I8, i(64), 1).is_err());
        assert_eq!(shr(I8, i(-7), 1), Ok(i(-4)));
        assert_eq!(shr_w(U8, i(128), 15), i(1));
        assert!(shr(U8, i(1), 8).is_err());
        assert_eq!(bitnot(U8, i(0)), i(255));
        assert_eq!(bitnot(I8, i(0)), i(-1));
        assert!(cast(U8, i(-1)).is_err());
        assert!(add(U128, Int::max(U128), i(1)).is_err());
        assert_eq!(add_w(U128, Int::max(U128), i(1)), i(0));
        assert_eq!(Int::from_bits(I128, 1u128 << 127), Int::min(I128));
        assert!(mul(I128, Int::min(I128), i(-1)).is_err());
        assert_eq!(mul_w(I128, Int::min(I128), i(-1)), Int::min(I128));
    }
}
