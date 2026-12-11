//! The generator's own small, typed AST for the subset of Leo it emits.
//!
//! It is independent of `leo-ast` on purpose: the generator must not share code (and so
//! mistakes) with the compiler it tests, and it must stay usable outside this workspace.

use crate::int::Int;
use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum IntTy {
    U8,
    U16,
    U32,
    U64,
    U128,
    I8,
    I16,
    I32,
    I64,
    I128,
}

impl IntTy {
    pub const ALL: [IntTy; 10] = [
        IntTy::U8,
        IntTy::U16,
        IntTy::U32,
        IntTy::U64,
        IntTy::U128,
        IntTy::I8,
        IntTy::I16,
        IntTy::I32,
        IntTy::I64,
        IntTy::I128,
    ];
    /// Types allowed as an exponent or shift amount ("Magnitude").
    pub const MAGNITUDE: [IntTy; 3] = [IntTy::U8, IntTy::U16, IntTy::U32];

    pub fn bits(self) -> u32 {
        use IntTy::*;
        match self {
            U8 | I8 => 8,
            U16 | I16 => 16,
            U32 | I32 => 32,
            U64 | I64 => 64,
            U128 | I128 => 128,
        }
    }

    pub fn signed(self) -> bool {
        matches!(self, IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128)
    }

    pub fn name(self) -> &'static str {
        use IntTy::*;
        match self {
            U8 => "u8",
            U16 => "u16",
            U32 => "u32",
            U64 => "u64",
            U128 => "u128",
            I8 => "i8",
            I16 => "i16",
            I32 => "i32",
            I64 => "i64",
            I128 => "i128",
        }
    }
}

/// Length of an array type: a number, or the const parameter `N` of a generic helper.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Len {
    N(u32),
    Param,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Ty {
    Bool,
    Int(IntTy),
    Field,
    Array(Box<Ty>, Len),
    /// Index into `Program::structs`.
    Struct(usize),
    Address,
    Group,
    Scalar,
    Signature,
    /// `dyn record`: a record of any program, whose type is only checked at run time. The
    /// index is the record (in `Program::structs`) that the value really is.
    DynRecord(usize),
    /// `T?`. Only in locals and helper signatures: entries, mappings, structs and constants
    /// cannot hold optionals.
    Optional(Box<Ty>),
    /// The `Final` returned by an external entry with a `final { }` block (to be run).
    Final,
}

impl Ty {
    pub fn is_scalar(&self) -> bool {
        matches!(self, Ty::Bool | Ty::Int(_) | Ty::Field | Ty::Address | Ty::Group | Ty::Scalar | Ty::Signature)
    }

    /// Supports `<`, `<=`, `>`, `>=`.
    pub fn is_ordered(&self) -> bool {
        matches!(self, Ty::Int(_) | Ty::Field | Ty::Scalar)
    }
}

/// Valid signatures (from Leo's own tests), all by the deployer (`ADDRESSES[DEPLOYER]`):
/// `SIGNATURES[0]` signs `5field`; `SIGNATURES[1]` signs a struct `{ a: 5u8, b: 0scalar }`.
pub const SIGNATURES: [&str; 3] = [
    "sign1vck9vl9w0w9xh3z9dph5qmyqacqapyuve7jfqvgfyslglx92auqmr6965sdn7wp4n9nahysxps633j9d2g4rgs2zhxlz75sxm8af7qvr22qjwn4zc0pzv87twjygsz9m7ekljmuw4jpzf68rwuq99r0tp735vs6220q7tp60nr7llkwstcvu49wdhydx5x2s3sftjskzawhqvqcj6tl",
    "sign13ppv2557dkltpjnks7sxqu7lm0wnnlz8vw4m5we2c54synkj75qe2c6a7u4kpz5myc8dr77a205lvrkwymuyjvg6z3k5xmwfel8v2qur22qjwn4zc0pzv87twjygsz9m7ekljmuw4jpzf68rwuq99r0tp735vs6220q7tp60nr7llkwstcvu49wdhydx5x2s3sftjskzawhqvcudqf8",
    "sign1fmqr4tj252phr3az3c0cwe0w7n28ctxm3c03dq9j0em9s6zfksqp576zqqx3676qtv8nt5yyy2ad9wnxgw5kh6tnmu6x4gf55w3mwqvr22qjwn4zc0pzv87twjygsz9m7ekljmuw4jpzf68rwuq99r0tp735vs6220q7tp60nr7llkwstcvu49wdhydx5x2s3sftjskzawhqvmjn8nz",
];

/// The x-coordinate literal of the group generator (`group::GEN`), for inputs.
pub const GROUP_GEN: &str = "1540945439182663264862696551825005342995406165131907382295858612069623286213group";

/// The largest `scalar` value.
pub const SCALAR_MAX: &str = "2111115437357092606062206234695386632838870926408408195193685246394721360382scalar";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GroupLit {
    /// `0group`, the identity.
    Zero,
    /// `group::GEN`.
    Gen,
}

/// Valid addresses, used as literals and inputs.
/// The index in `ADDRESSES` of the address that deploys programs (the test private key's).
pub const DEPLOYER: u8 = 3;

pub const ADDRESSES: [&str; 4] = [
    "aleo1az8p9vlllyqwtj0c2g9svkd0e5v0p3zzdflwwrpa7kpe8xrfxgfqqpru7m",
    "aleo10qerras5799u6k7rjtc9y3hcwxuykr45qra7x7dp6jgnc0923czqm0lgta",
    "aleo1qnr4dkkvkgfqph0vzc3y6z2eu975wnpz2925ntjccd5cfqxtyu8s7pyjh9",
    "aleo1rhgdu77hgyqd3xjj8ucu3jj9r2krwz6mnzyd80gncr5fxcwlh5rsvzp9px",
];

/// `std::ctx::*()` values.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CtxFn {
    Caller,
    Signer,
    Addr,
    Id,
    ProgramOwner,
    BlockHeight,
    BlockTimestamp,
    NetworkId,
    Edition,
}

impl CtxFn {
    pub const ALL: [CtxFn; 9] = [
        CtxFn::Caller,
        CtxFn::Signer,
        CtxFn::Addr,
        CtxFn::Id,
        CtxFn::ProgramOwner,
        CtxFn::BlockHeight,
        CtxFn::BlockTimestamp,
        CtxFn::NetworkId,
        CtxFn::Edition,
    ];

    pub fn name(self) -> &'static str {
        match self {
            CtxFn::Caller => "caller",
            CtxFn::Signer => "signer",
            CtxFn::Addr => "addr",
            CtxFn::Id => "id",
            CtxFn::ProgramOwner => "program_owner",
            CtxFn::BlockHeight => "block_height",
            CtxFn::BlockTimestamp => "block_timestamp",
            CtxFn::NetworkId => "network_id",
            CtxFn::Edition => "edition",
        }
    }

    pub fn ty(self) -> Ty {
        match self {
            CtxFn::Caller | CtxFn::Signer | CtxFn::Addr | CtxFn::Id | CtxFn::ProgramOwner => Ty::Address,
            CtxFn::BlockHeight => Ty::Int(IntTy::U32),
            CtxFn::BlockTimestamp => Ty::Int(IntTy::I64),
            CtxFn::NetworkId | CtxFn::Edition => Ty::Int(IntTy::U16),
        }
    }

    /// Readable in off-chain code (entry bodies; `in_helper`: helpers, which may also be
    /// inlined into `final` blocks).
    pub fn off_chain(self, in_helper: bool) -> bool {
        match self {
            CtxFn::Caller | CtxFn::Signer => !in_helper,
            CtxFn::Addr | CtxFn::Id => true,
            _ => false,
        }
    }

    /// Readable in `final { }` blocks.
    pub fn on_chain(self) -> bool {
        !matches!(self, CtxFn::Caller | CtxFn::Signer)
    }

    /// Varies between executions (otherwise the compiler may know it).
    pub fn is_runtime(self) -> bool {
        matches!(self, CtxFn::Caller | CtxFn::Signer | CtxFn::BlockHeight | CtxFn::BlockTimestamp)
    }
}

/// A function of the standard library's `std::grp`, `std::serialize`, `std::rand` and `std::sig`
/// modules.
#[derive(Clone, PartialEq, Debug)]
pub enum StdFn {
    /// `std::grp::generator()`.
    Generator,
    /// `std::grp::aleo_generator()` (resolved at run time).
    AleoGenerator,
    /// `std::grp::aleo_generator_powers()`: `[group; 251]` (resolved at run time).
    AleoGeneratorPowers,
    /// `std::grp::to_x_coordinate(g)`.
    ToX,
    /// `std::grp::to_y_coordinate(g)`.
    ToY,
    /// `std::serialize::to_bits_T(x)` (tagged) or `to_bits_raw_T(x)` (raw).
    ToBits(Ty, bool),
    /// `std::serialize::from_bits_T(bits)` or `from_bits_raw_T(bits)`.
    FromBits(Ty, bool),
    /// `std::rand::chacha_T()` (on-chain only).
    Rand(Ty),
    /// `std::sig::verify_schnorr(sig, signer, message)` (on-chain only).
    Schnorr,
    /// `std::sig::verify_ecdsa_digest(sig, verifying_key, prehash)` (on-chain only).
    Ecdsa,
    /// `std::sig::verify_ecdsa_digest_eth(sig, eth_address, prehash)` (on-chain only).
    EcdsaEth,
}

/// The name of a primitive type in standard library function names.
pub fn prim_name(t: &Ty) -> &'static str {
    match t {
        Ty::Bool => "bool",
        Ty::Int(i) => i.name(),
        Ty::Field => "field",
        Ty::Group => "group",
        Ty::Scalar => "scalar",
        Ty::Address => "address",
        _ => unreachable!("not a primitive: {t:?}"),
    }
}

/// The bits of `std::serialize::to_bits_T` (tagged: 26 more) or `to_bits_raw_T`.
pub fn serialized_bits(t: &Ty, raw: bool) -> u32 {
    let native = match t {
        Ty::Bool => 1,
        Ty::Int(i) => i.bits(),
        Ty::Field | Ty::Group | Ty::Address => 253,
        Ty::Scalar => 251,
        _ => unreachable!("not a primitive: {t:?}"),
    };
    if raw { native } else { native + 26 }
}

impl StdFn {
    pub fn path(&self) -> String {
        match self {
            StdFn::Generator => "std::grp::generator".into(),
            StdFn::AleoGenerator => "std::grp::aleo_generator".into(),
            StdFn::AleoGeneratorPowers => "std::grp::aleo_generator_powers".into(),
            StdFn::ToX => "std::grp::to_x_coordinate".into(),
            StdFn::ToY => "std::grp::to_y_coordinate".into(),
            StdFn::ToBits(t, raw) => format!("std::serialize::to_bits_{}{}", if *raw { "raw_" } else { "" }, prim_name(t)),
            StdFn::FromBits(t, raw) => format!("std::serialize::from_bits_{}{}", if *raw { "raw_" } else { "" }, prim_name(t)),
            StdFn::Rand(t) => format!("std::rand::chacha_{}", prim_name(t)),
            StdFn::Schnorr => "std::sig::verify_schnorr".into(),
            StdFn::Ecdsa => "std::sig::verify_ecdsa_digest".into(),
            StdFn::EcdsaEth => "std::sig::verify_ecdsa_digest_eth".into(),
        }
    }

    /// A short name for feature counters.
    pub fn kind(&self) -> &'static str {
        match self {
            StdFn::Generator | StdFn::AleoGenerator | StdFn::AleoGeneratorPowers | StdFn::ToX | StdFn::ToY => "grp",
            StdFn::ToBits(..) | StdFn::FromBits(..) => "serialize",
            StdFn::Rand(_) => "rand",
            StdFn::Schnorr | StdFn::Ecdsa | StdFn::EcdsaEth => "sig",
        }
    }

    pub fn ret_ty(&self) -> Ty {
        match self {
            StdFn::Generator | StdFn::AleoGenerator => Ty::Group,
            StdFn::AleoGeneratorPowers => Ty::Array(Box::new(Ty::Group), Len::N(251)),
            StdFn::ToX | StdFn::ToY => Ty::Field,
            StdFn::ToBits(t, raw) => Ty::Array(Box::new(Ty::Bool), Len::N(serialized_bits(t, *raw))),
            StdFn::FromBits(t, _) | StdFn::Rand(t) => t.clone(),
            StdFn::Schnorr | StdFn::Ecdsa | StdFn::EcdsaEth => Ty::Bool,
        }
    }

    /// `final fn`s of the standard library: callable from on-chain code only.
    pub fn on_chain(&self) -> bool {
        matches!(self, StdFn::Rand(_) | StdFn::Schnorr | StdFn::Ecdsa | StdFn::EcdsaEth)
    }
}

/// Queries about a deployed program (on-chain code only).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProgFn {
    /// `[u8; 32]`.
    Checksum,
    /// `u16`.
    Edition,
    /// `address`.
    Owner,
}

impl ProgFn {
    pub fn ty(self) -> Ty {
        match self {
            ProgFn::Checksum => Ty::Array(Box::new(Ty::Int(IntTy::U8)), Len::N(32)),
            ProgFn::Edition => Ty::Int(IntTy::U16),
            ProgFn::Owner => Ty::Address,
        }
    }
}

/// Hash algorithms: the name in `Alg::hash_to_*` and in `std::hash::alg::*`.
pub const HASH_ALGS: [(&str, &str); 15] = [
    ("BHP256", "bhp256"),
    ("BHP512", "bhp512"),
    ("BHP768", "bhp768"),
    ("BHP1024", "bhp1024"),
    ("Pedersen64", "pedersen64"),
    ("Pedersen128", "pedersen128"),
    ("Poseidon2", "poseidon2"),
    ("Poseidon4", "poseidon4"),
    ("Poseidon8", "poseidon8"),
    ("Keccak256", "keccak256"),
    ("Keccak384", "keccak384"),
    ("Keccak512", "keccak512"),
    ("SHA3_256", "sha3_256"),
    ("SHA3_384", "sha3_384"),
    ("SHA3_512", "sha3_512"),
];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HashForm {
    /// `Alg::hash_to_T(x)`, for any input type the algorithm accepts.
    Generic,
    /// `Alg::hash_to_T_raw(x)`: hashes the bits of `x` without type tags.
    Raw,
    /// `std::hash::alg::hash_I_to_T(x)`, for a scalar input type `I`.
    Std,
}

#[derive(Clone, Debug)]
pub struct Hash {
    /// Index into `HASH_ALGS`.
    pub alg: usize,
    pub form: HashForm,
    pub input: Ty,
    pub output: Ty,
}

/// The BLS12-377 scalar field modulus minus one: the largest `field` value.
pub const FIELD_MAX: &str = "8444461749428370424248824938781546531375899335154063827935233455917409239040";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FieldLit {
    Small(u128),
    /// A value in `2^128..2^252` (little-endian 64-bit limbs; the top two are not both zero).
    /// Always below `p - 1`, so `Small < Big < Max`.
    Big([u64; 4]),
    Max,
}

impl FieldLit {
    /// A field value from four random limbs: below 2^252 (so below `p - 1`), and `Small` when
    /// it fits in 128 bits, so that every value has one representation.
    pub fn from_limbs(mut l: [u64; 4]) -> FieldLit {
        l[3] &= (1 << 60) - 1;
        if l[2] == 0 && l[3] == 0 { FieldLit::Small((l[1] as u128) << 64 | l[0] as u128) } else { FieldLit::Big(l) }
    }
}

/// Decimal digits of a little-endian 256-bit number.
fn limbs_to_decimal(mut x: [u64; 4]) -> String {
    let mut digits = Vec::new();
    while x != [0; 4] {
        let mut rem = 0u128;
        for limb in x.iter_mut().rev() {
            let cur = (rem << 64) | *limb as u128;
            *limb = (cur / 10) as u64;
            rem = cur % 10;
        }
        digits.push(b'0' + rem as u8);
    }
    if digits.is_empty() {
        digits.push(b'0');
    }
    digits.reverse();
    String::from_utf8(digits).unwrap()
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lit {
    Bool(bool),
    Int(IntTy, Int),
    Field(FieldLit),
    /// Index into `ADDRESSES`.
    Address(u8),
    Group(GroupLit),
    Scalar(u128),
    /// Index into `SIGNATURES`.
    Signature(u8),
}

impl Lit {
    pub fn is_zero(&self) -> bool {
        match self {
            Lit::Int(_, v) => v.is_zero(),
            Lit::Field(FieldLit::Small(0)) | Lit::Group(GroupLit::Zero) | Lit::Scalar(0) => true,
            Lit::Bool(false) => true,
            _ => false,
        }
    }

    pub fn is_one(&self) -> bool {
        matches!(self, Lit::Int(_, v) if *v == Int::ONE) || matches!(self, Lit::Field(FieldLit::Small(1)) | Lit::Scalar(1))
    }

    /// The literal without its type suffix (`5u8` -> `5`), for integers, fields and scalars.
    pub fn unsuffixed(&self) -> Option<String> {
        let s = self.to_string();
        let suffix = match self {
            Lit::Int(t, _) => t.name(),
            Lit::Field(_) => "field",
            Lit::Scalar(_) => "scalar",
            _ => return None,
        };
        s.strip_suffix(suffix).map(str::to_string)
    }

    pub fn zero_of(ty: &Ty) -> Option<Lit> {
        Some(match ty {
            Ty::Bool => Lit::Bool(false),
            Ty::Int(t) => Lit::Int(*t, Int::ZERO),
            Ty::Field => Lit::Field(FieldLit::Small(0)),
            Ty::Group => Lit::Group(GroupLit::Zero),
            Ty::Scalar => Lit::Scalar(0),
            _ => return None,
        })
    }
}

impl fmt::Display for Lit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Lit::Bool(b) => write!(f, "{b}"),
            Lit::Int(t, v) => write!(f, "{}{}{}", if v.neg { "-" } else { "" }, v.mag, t.name()),
            Lit::Field(FieldLit::Small(v)) => write!(f, "{v}field"),
            Lit::Field(FieldLit::Big(l)) => write!(f, "{}field", limbs_to_decimal(*l)),
            Lit::Field(FieldLit::Max) => write!(f, "{FIELD_MAX}field"),
            Lit::Address(i) => write!(f, "{}", ADDRESSES[*i as usize]),
            Lit::Group(GroupLit::Zero) => write!(f, "0group"),
            Lit::Group(GroupLit::Gen) => write!(f, "group::GEN"),
            Lit::Scalar(v) => write!(f, "{v}scalar"),
            Lit::Signature(i) => write!(f, "{}", SIGNATURES[*i as usize]),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub enum BinOp {
    Add,
    AddW,
    Sub,
    SubW,
    Mul,
    MulW,
    Div,
    DivW,
    /// `a.div_wrapped(b | 1)`: total (never halts).
    SafeDiv,
    Rem,
    RemW,
    /// `a.rem_wrapped(b | 1)`: total.
    SafeRem,
    Mod,
    /// `a.mod(b | 1)`: total.
    SafeMod,
    Pow,
    PowW,
    Shl,
    ShlW,
    Shr,
    ShrW,
    BitAnd,
    BitOr,
    Xor,
    And,
    Or,
    Nand,
    Nor,
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
}

impl BinOp {
    /// The infix token, if the operation has one.
    pub fn infix(self) -> Option<&'static str> {
        use BinOp::*;
        Some(match self {
            Add => "+",
            Sub => "-",
            Mul => "*",
            Div => "/",
            Rem => "%",
            Pow => "**",
            Shl => "<<",
            Shr => ">>",
            BitAnd => "&",
            BitOr => "|",
            Xor => "^",
            And => "&&",
            Or => "||",
            Eq => "==",
            Neq => "!=",
            Lt => "<",
            Le => "<=",
            Gt => ">",
            Ge => ">=",
            _ => return None,
        })
    }

    /// The method name (`a.method(b)`), for the operations that have one.
    pub fn method(self) -> Option<&'static str> {
        use BinOp::*;
        Some(match self {
            Add => "add",
            AddW => "add_wrapped",
            Sub => "sub",
            SubW => "sub_wrapped",
            Mul => "mul",
            MulW => "mul_wrapped",
            Div => "div",
            DivW | SafeDiv => "div_wrapped",
            Rem => "rem",
            RemW | SafeRem => "rem_wrapped",
            Mod | SafeMod => "mod",
            Pow => "pow",
            PowW => "pow_wrapped",
            Shl => "shl",
            ShlW => "shl_wrapped",
            Shr => "shr",
            ShrW => "shr_wrapped",
            BitAnd | And => "and",
            BitOr | Or => "or",
            Xor => "xor",
            Nand => "nand",
            Nor => "nor",
            Eq => "eq",
            Neq => "neq",
            Lt => "lt",
            Le => "lte",
            Gt => "gt",
            Ge => "gte",
        })
    }

    /// Compound-assignment token (`+=` ...), only for operations that have one.
    pub fn compound(self) -> Option<&'static str> {
        use BinOp::*;
        Some(match self {
            Add => "+=",
            Sub => "-=",
            Mul => "*=",
            Div => "/=",
            Rem => "%=",
            Pow => "**=",
            Shl => "<<=",
            Shr => ">>=",
            BitAnd => "&=",
            BitOr => "|=",
            Xor => "^=",
            And => "&&=",
            Or => "||=",
            _ => return None,
        })
    }

    /// The right operand is a magnitude (`u8`/`u16`/`u32`), not the left operand's type.
    pub fn rhs_is_magnitude(self, operand: &Ty) -> bool {
        use BinOp::*;
        matches!(self, Shl | ShlW | Shr | ShrW) || (matches!(self, Pow | PowW) && matches!(operand, Ty::Int(_)))
    }

    pub fn is_comparison(self) -> bool {
        use BinOp::*;
        matches!(self, Eq | Neq | Lt | Le | Gt | Ge)
    }

    /// The total operation that replaces this one when it must not halt. `None` if this
    /// operation never halts.
    pub fn total_version(self, operand: &Ty) -> Option<BinOp> {
        use BinOp::*;
        let is_field = matches!(operand, Ty::Field);
        Some(match self {
            Add if !is_field => AddW,
            Sub if !is_field => SubW,
            Mul if !is_field => MulW,
            Div if is_field => Mul,
            Div | DivW => SafeDiv,
            Rem | RemW => SafeRem,
            Mod => SafeMod,
            Pow if !is_field => PowW,
            Shl => ShlW,
            Shr => ShrW,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub enum UnOp {
    Neg,
    /// `0.sub_wrapped(x)`: total negation.
    NegW,
    Not,
    Abs,
    AbsW,
    Square,
    Double,
    Inv,
    SquareRoot,
    /// `g.to_x_coordinate()` (group to field).
    ToX,
    /// `g.to_y_coordinate()` (group to field).
    ToY,
}

impl UnOp {
    pub fn total_version(self, operand: &Ty) -> Option<UnOp> {
        use UnOp::*;
        Some(match self {
            Neg if matches!(operand, Ty::Int(_)) => NegW,
            Abs => AbsW,
            Inv => Square,
            SquareRoot => Double,
            _ => return None,
        })
    }
}

/// Operator spelling: `a + b` or `a.add(b)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Style {
    Infix,
    Method,
}

/// The const argument of a generic call: a length for `N: u32`, or a constant (a literal or a
/// global `const`) for a value parameter `C: T`.
#[derive(Clone, Debug)]
pub enum CArg {
    N(u32),
    Val(Box<Expr>),
}

#[derive(Clone, Debug)]
pub enum Expr {
    Lit(Lit),
    Var(String),
    Index(Box<Expr>, Box<Expr>),
    Member(Box<Expr>, String),
    /// Operator, spelling, operand type (of the left operand), left, right.
    Bin(BinOp, Style, Ty, Box<Expr>, Box<Expr>),
    /// Operator, operand type, operand.
    Un(UnOp, Ty, Box<Expr>),
    /// Operand, source type, target type.
    Cast(Box<Expr>, Ty, Ty),
    Ternary(Box<Expr>, Box<Expr>, Box<Expr>),
    /// Struct index, field initializers (in declaration order), optional `..base` variable.
    StructInit(usize, Vec<(String, Expr)>, Option<String>),
    ArrayLit(Vec<Expr>),
    Repeat(Box<Expr>, u32),
    /// Helper index, const argument (generic helpers), arguments.
    Call(usize, Option<CArg>, Vec<Expr>),
    /// Mapping index, key. Halts if the key is missing.
    MapGet(usize, Box<Expr>),
    MapGetOrUse(usize, Box<Expr>, Box<Expr>),
    MapContains(usize, Box<Expr>),
    /// `std::ctx::name()`.
    Ctx(CtxFn),
    Hash(Hash, Box<Expr>),
    /// A commitment: `Alg::commit_to_T(x, r)` (`Hash::input` is the type of `x`; `r` is a scalar).
    Commit(Hash, Box<Expr>, Box<Expr>),
    /// `none`.
    NoneLit,
    /// A `T` where a `T?` is expected (printed as the value itself).
    Wrap(Box<Expr>),
    /// `x.unwrap()`.
    Unwrap(Box<Expr>),
    /// `x.unwrap_or(d)`.
    UnwrapOr(Box<Expr>, Box<Expr>),
    /// A `storage` variable, read as a `T?` (`none` until set).
    StorageRead(usize),
    /// `v.len()` (`u32`).
    VecLen(usize),
    /// `v.get(i)` (`T?`).
    VecGet(usize, Box<Expr>),
    /// `std::prog::f::[p]()` for a program `p` (this one or an imported one); with no program,
    /// `std::ctx::checksum()` (`ProgFn::Checksum` only).
    Prog(ProgFn, Option<String>),
    /// `s.verify(addr, msg)`, or `signature::verify(s, addr, msg)` when the flag is set.
    Verify(bool, Box<Expr>, Box<Expr>, Box<Expr>),
    /// `(r as dyn record)`.
    DynCast(Box<Expr>),
    /// `d.f` of a `dyn record`: only the whole value of a typed `let`.
    DynField(Box<Expr>, String),
    /// `other.aleo::f(args)`: a call of an entry of an imported program (index into
    /// `Program::imports`, then into its `entries`).
    ExtCall(usize, usize, Vec<Expr>),
    /// A literal without its type suffix (its type is inferred from the context).
    Untyped(Lit),
    /// A standard library call.
    Std(StdFn, Vec<Expr>),
    /// A call of a `view fn` (in on-chain code): this program's (`None`), or an imported
    /// program's (index into `Program::imports`); then the index into its views.
    ViewCall(Option<usize>, usize, Vec<Expr>),
}

#[derive(Clone, Debug)]
pub enum Access {
    Index(Expr),
    Field(String),
}

#[derive(Clone, Debug)]
pub struct Place {
    pub var: String,
    pub path: Vec<Access>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bound {
    N(i32),
    /// The const parameter `N` of a generic helper.
    Param,
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Let(String, Ty, Expr),
    /// `const NAME: T = e;` (a local constant).
    Const(String, Ty, Expr),
    /// `let (a, b) = helper(...)`.
    LetTuple(Vec<(String, Ty)>, Expr),
    /// Place, compound operator (operand type), value.
    Assign(Place, Option<(BinOp, Ty)>, Expr),
    If(Expr, Vec<Stmt>, Option<Vec<Stmt>>),
    For { var: String, ty: IntTy, lo: i32, hi: Bound, body: Vec<Stmt> },
    Assert(Expr),
    AssertEq(Expr, Expr),
    AssertNeq(Expr, Expr),
    Return(Vec<Expr>),
    MapSet(usize, Expr, Expr),
    MapRemove(usize, Expr),
    /// A write to a `storage` variable or vector (index into `Program::storage`).
    Storage(StorageOp),
    /// `f.run();` (in a `final { }` block, for a `Final` from an external call).
    RunFinal(String),
    /// A call as a statement (of a `final fn` that returns nothing): `f(args);`.
    Call(Expr),
    /// A statement removed by the safety pass.
    Nop,
}

#[derive(Clone, Debug)]
pub enum StorageOp {
    /// `s = e;`
    Assign(usize, Expr),
    /// `s = none;` or `v.clear();`
    Clear(usize),
    /// `v.push(e);`
    Push(usize, Expr),
    /// `v.set(i, e);` (halts when `i` is out of range)
    Set(usize, Expr, Expr),
    /// `let x: T? = v.pop();`
    Pop(String, usize),
    /// `let x: T = v.swap_remove(i);` (halts when `i` is out of range)
    SwapRemove(String, usize, Expr),
}

impl StorageOp {
    /// The `set`/`remove` commands it compiles to (each counts toward Aleo's limit of 32 per
    /// `finalize`).
    pub fn writes(&self) -> u32 {
        match self {
            StorageOp::Push(..) | StorageOp::SwapRemove(..) => 2,
            _ => 1,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Storage {
    pub name: String,
    /// The element type, for a vector.
    pub ty: Ty,
    /// `storage v: [T];` rather than `storage s: T;`.
    pub vector: bool,
    /// Declared by an imported program (read-only here): its name, or an interface access
    /// such as `p.aleo::I0@('p')` (see `is_dynamic`).
    pub external: Option<String>,
}

/// An access through an interface (`I@(target)::m`) rather than a program's name.
pub fn is_dynamic(external: &Option<String>) -> bool {
    external.as_deref().is_some_and(|e| e.contains("@("))
}

/// An `interface`: entry signatures, mappings and storage that a program declares it has.
#[derive(Clone, Debug)]
pub struct Interface {
    pub name: String,
    /// `export interface`, declared next to the program that implements it; otherwise declared
    /// by an importer, for its dynamic calls.
    pub export: bool,
    pub fns: Vec<IfaceFn>,
    pub mappings: Vec<(String, Ty, Ty)>,
    /// `record R;`: records of the implementing program that `fns` take or return.
    pub records: Vec<String>,
    /// Name, (element) type, vector.
    pub storage: Vec<(String, Ty, bool)>,
}

#[derive(Clone, Debug)]
pub struct IfaceFn {
    pub name: String,
    pub params: Vec<Param>,
    pub rets: Vec<(Ty, Mode)>,
    /// Returns a `Final` after `rets`.
    pub is_final: bool,
}

/// An imported program, as the importing program sees it.
#[derive(Clone, Debug)]
pub struct External {
    /// E.g. `smith_dep_42.aleo`.
    pub name: String,
    /// Its entries whose signatures only use types the importer can name.
    pub entries: Vec<ExtFn>,
    /// Its `view fn`s whose signatures only use types the importer can name.
    pub views: Vec<ExtFn>,
}

#[derive(Clone, Debug)]
pub struct ExtFn {
    pub name: String,
    /// For a dynamic call, the whole callee (`p.aleo::I0@('p')::f`); otherwise `p.aleo::f`.
    pub path: Option<String>,
    pub params: Vec<Ty>,
    /// The return types, followed by `Ty::Final` when the entry has a `final { }` block.
    pub rets: Vec<Ty>,
}

#[derive(Clone, Debug)]
pub enum Constructor {
    /// `@noupgrade`
    NoUpgrade,
    /// `@admin(address = "...")` (index into `ADDRESSES`)
    Admin(u8),
    /// `@custom` with a body that runs at deployment and at every upgrade.
    Custom(Vec<Stmt>),
    /// `@checksum(mapping = "p.aleo::m", key = "k")`: an upgrade must have the checksum stored
    /// at `m[k]` (a `[u8; 32]` mapping of this program or an imported one).
    Checksum { mapping: String, key: String },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    None,
    Public,
    Private,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub name: String,
    pub ty: Ty,
    pub mode: Mode,
}

#[derive(Clone, Debug)]
pub struct FinalBlock {
    pub body: Vec<Stmt>,
}

/// What kind of function: a regular `fn`, a `final fn` (on-chain code, inlined into the
/// `final { }` blocks and `final fn`s that call it), or a `view fn` (a read-only query).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FnKind {
    Regular,
    /// `writes`: the most `set`/`remove` commands one call can add, and `branches` the most
    /// `if`s (each a pair of finalize branch positions), after unrolling.
    Final { writes: u32, branches: u32, calls: u32 },
    View,
}

#[derive(Clone, Debug)]
pub struct Func {
    pub kind: FnKind,
    pub name: String,
    pub is_entry: bool,
    /// Generic helpers have one const parameter: `N: u32` (an array length), or `C: T` when
    /// `cparam` is set.
    pub generic: bool,
    /// The type of a value const parameter `C`.
    pub cparam: Option<Ty>,
    pub params: Vec<Param>,
    pub rets: Vec<(Ty, Mode)>,
    pub body: Vec<Stmt>,
    /// For entry functions that return `Final`: the `final { }` block appended to the last return.
    pub final_block: Option<FinalBlock>,
}

#[derive(Clone, Debug)]
pub struct StructDef {
    pub name: String,
    pub fields: Vec<(String, Ty)>,
    /// A `record` (declared in the program block; its first field is `owner: address`).
    pub is_record: bool,
    /// A record of an imported program (only the fields the importer can name are listed).
    pub external: Option<String>,
    pub generic: Generic,
}

/// Generic structs `struct W::[N: u32] { ... }`. The template is declared; each instantiation
/// `W::[n]` is a separate entry with concrete field types, used like any struct.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Generic {
    #[default]
    No,
    Template,
    /// The template's index and `N`.
    Inst(usize, u32),
}

#[derive(Clone, Debug)]
pub struct Mapping {
    pub name: String,
    pub key: Ty,
    pub value: Ty,
    /// Declared by an imported program (read-only here): its name, or an interface access
    /// such as `p.aleo::I0@('p')` (see `is_dynamic`).
    pub external: Option<String>,
}

#[derive(Clone, Debug)]
pub struct Program {
    pub name: String,
    /// Global `const` declarations, in order: each initializer only uses earlier ones.
    pub consts: Vec<(String, Ty, Expr)>,
    pub structs: Vec<StructDef>,
    pub helpers: Vec<Func>,
    pub mappings: Vec<Mapping>,
    pub storage: Vec<Storage>,
    pub entries: Vec<Func>,
    /// `view fn`s: read-only queries of the program's state.
    pub views: Vec<Func>,
    pub constructor: Constructor,
    pub imports: Vec<External>,
    /// A library printed before the program: the consts, structs and helpers whose names are
    /// qualified with it (`lib::name`) are its exported items.
    pub library: Option<String>,
    /// Interfaces declared before the program.
    pub interfaces: Vec<Interface>,
    /// The interfaces the program implements (`program p.aleo: I0 { }`).
    pub implements: Vec<String>,
    /// Variables declared without a type (`let x = e;`), and tuples bound whole.
    pub inferred: std::collections::BTreeSet<String>,
    /// Annotations of helpers (`@no_inline`, `@inline`), by name.
    pub annotations: std::collections::BTreeMap<String, &'static str>,
    /// Module files of the program, as paths from its root (`m0`, `m0::sub`). Each is printed
    /// as a file of its own after the program.
    pub modules: Vec<String>,
    /// The items declared in a module instead of the program's root, with the index of
    /// their module in `modules`.
    pub placed: std::collections::BTreeMap<Item, usize>,
}

/// A program item that can be declared in a module.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Item {
    Const(usize),
    Struct(usize),
    Helper(usize),
}

// ---------------------------------------------------------------------------
// Read-only traversal
// ---------------------------------------------------------------------------

impl Expr {
    /// Calls `f` on this expression and every subexpression, parents first.
    pub fn visit(&self, f: &mut impl FnMut(&Expr)) {
        f(self);
        match self {
            Expr::Lit(_) | Expr::Untyped(_) | Expr::Var(_) | Expr::Ctx(_) | Expr::NoneLit | Expr::StorageRead(_) | Expr::VecLen(_) | Expr::Prog(..) => {}
            Expr::VecGet(_, e) => e.visit(f),
            Expr::Member(e, _) | Expr::Un(_, _, e) | Expr::Cast(e, _, _) | Expr::Repeat(e, _) => e.visit(f),
            Expr::DynCast(e) | Expr::DynField(e, _) => e.visit(f),
            Expr::Wrap(e) | Expr::Unwrap(e) => e.visit(f),
            Expr::MapGet(_, e) | Expr::MapContains(_, e) | Expr::Hash(_, e) => e.visit(f),
            Expr::Index(a, b) | Expr::Bin(_, _, _, a, b) | Expr::MapGetOrUse(_, a, b) | Expr::Commit(_, a, b) | Expr::UnwrapOr(a, b) => {
                a.visit(f);
                b.visit(f);
            }
            Expr::Ternary(a, b, c) | Expr::Verify(_, a, b, c) => {
                a.visit(f);
                b.visit(f);
                c.visit(f);
            }
            Expr::StructInit(_, inits, _) => inits.iter().for_each(|(_, e)| e.visit(f)),
            Expr::Call(_, c, xs) => {
                if let Some(CArg::Val(e)) = c {
                    e.visit(f);
                }
                xs.iter().for_each(|e| e.visit(f))
            }
            Expr::ArrayLit(xs) | Expr::ExtCall(_, _, xs) => xs.iter().for_each(|e| e.visit(f)),
            Expr::Std(_, xs) | Expr::ViewCall(_, _, xs) => xs.iter().for_each(|e| e.visit(f)),
        }
    }
}

impl Stmt {
    /// Calls `f` on every expression in this statement and the statements nested in it.
    pub fn visit_exprs(&self, f: &mut impl FnMut(&Expr)) {
        match self {
            Stmt::Let(_, _, e) | Stmt::Const(_, _, e) | Stmt::LetTuple(_, e) | Stmt::Assert(e) | Stmt::MapRemove(_, e) => e.visit(f),
            Stmt::Call(e) => e.visit(f),
            Stmt::Assign(p, _, e) => {
                for a in &p.path {
                    if let Access::Index(i) = a {
                        i.visit(f);
                    }
                }
                e.visit(f);
            }
            Stmt::If(c, t, o) => {
                c.visit(f);
                t.iter().chain(o.iter().flatten()).for_each(|s| s.visit_exprs(f));
            }
            Stmt::For { body, .. } => body.iter().for_each(|s| s.visit_exprs(f)),
            Stmt::AssertEq(a, b) | Stmt::AssertNeq(a, b) | Stmt::MapSet(_, a, b) => {
                a.visit(f);
                b.visit(f);
            }
            Stmt::Return(es) => es.iter().for_each(|e| e.visit(f)),
            Stmt::Storage(op) => match op {
                StorageOp::Assign(_, e) | StorageOp::Push(_, e) | StorageOp::SwapRemove(_, _, e) => e.visit(f),
                StorageOp::Set(_, i, e) => {
                    i.visit(f);
                    e.visit(f);
                }
                StorageOp::Clear(_) | StorageOp::Pop(..) => {}
            },
            Stmt::RunFinal(_) | Stmt::Nop => {}
        }
    }
}

impl Func {
    /// Calls `f` on every expression in the function, including its `final { }` block.
    pub fn visit_exprs(&self, f: &mut impl FnMut(&Expr)) {
        for s in self.body.iter().chain(self.final_block.iter().flat_map(|b| &b.body)) {
            s.visit_exprs(f);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wide_field_literals() {
        assert_eq!(FieldLit::from_limbs([5, 0, 0, 0]), FieldLit::Small(5));
        assert_eq!(FieldLit::from_limbs([0, 1, 0, 0]), FieldLit::Small(1 << 64));
        // 2^128.
        let two_128 = Lit::Field(FieldLit::from_limbs([0, 0, 1, 0]));
        assert_eq!(two_128.to_string(), "340282366920938463463374607431768211456field");
        // The top limb keeps 60 bits, so every value is below 2^252 < p - 1.
        let top = Lit::Field(FieldLit::from_limbs([u64::MAX; 4])).to_string();
        assert_eq!(top, "7237005577332262213973186563042994240829374041602535252466099000494570602495field");
        assert!(top.len() - 5 <= FIELD_MAX.len() && top[..top.len() - 5] < *FIELD_MAX);
    }
}

impl Program {
    /// An estimate of the number of AVM instructions the program compiles to: loops are
    /// unrolled and helpers inlined, except helpers that become closures (counted once, plus one
    /// per call). It is an upper bound in spirit, used to keep programs well under snarkVM's size
    /// limit and to keep compile times short.
    pub fn estimated_size(&self) -> u64 {
        let holds_opt = |t: &Ty| -> bool {
            fn go(t: &Ty, s: &[StructDef]) -> bool {
                match t {
                    Ty::Optional(_) => true,
                    Ty::Array(e, _) => go(e, s),
                    Ty::Struct(i) => s[*i].fields.iter().any(|(_, f)| go(f, s)),
                    _ => false,
                }
            }
            go(t, &self.structs)
        };
        // Helpers the compiler may keep as closures when called from an entry's off-chain body.
        let closure: Vec<bool> = self
            .helpers
            .iter()
            .map(|f| {
                f.kind == FnKind::Regular
                    && !f.generic
                    && !f.name.contains("::")
                    && !f.params.is_empty()
                    && f.params.len() <= 16
                    && !f.params.iter().any(|p| holds_opt(&p.ty))
                    && !f.rets.iter().any(|(t, _)| holds_opt(t))
            })
            .collect();
        let mut memo: Vec<Option<u64>> = vec![None; self.helpers.len()];
        // Helpers come before their callers, so one pass in order fills the memo.
        for h in 0..self.helpers.len() {
            let f = &self.helpers[h];
            let c = Self::stmts_size(&f.body, &memo, &closure, false, 4)
                + f.final_block.as_ref().map_or(0, |b| Self::stmts_size(&b.body, &memo, &closure, false, 4));
            memo[h] = Some(c);
        }
        let mut total: u64 = 0;
        for f in self.entries.iter().chain(&self.views) {
            total += Self::stmts_size(&f.body, &memo, &closure, f.is_entry, 4);
            if let Some(b) = &f.final_block {
                total += Self::stmts_size(&b.body, &memo, &closure, false, 4);
            }
        }
        // Closure bodies, once each.
        for (h, c) in closure.iter().enumerate() {
            if *c {
                total += memo[h].unwrap_or(0);
            }
        }
        total
    }

    fn stmts_size(body: &[Stmt], memo: &[Option<u64>], closure: &[bool], entry: bool, n: u64) -> u64 {
        body.iter().map(|s| Self::stmt_size(s, memo, closure, entry, n)).fold(0u64, u64::saturating_add)
    }

    fn stmt_size(s: &Stmt, memo: &[Option<u64>], closure: &[bool], entry: bool, n: u64) -> u64 {
        let e = |x: &Expr| Self::expr_size(x, memo, closure, entry);
        match s {
            Stmt::For { lo, hi, body, .. } => {
                let hi = match hi {
                    Bound::N(h) => *h as i64,
                    Bound::Param => n as i64,
                };
                let iters = (hi - *lo as i64).max(0) as u64;
                iters.saturating_mul(Self::stmts_size(body, memo, closure, entry, n).max(1))
            }
            Stmt::If(c, t, o) => {
                e(c) + 1
                    + Self::stmts_size(t, memo, closure, entry, n)
                    + o.as_ref().map_or(0, |o| Self::stmts_size(o, memo, closure, entry, n))
            }
            s => {
                let mut c = 1u64;
                s.visit_exprs(&mut |x| c = c.saturating_add(Self::node_size(x, memo, closure, entry)));
                c
            }
        }
    }

    fn expr_size(x: &Expr, memo: &[Option<u64>], closure: &[bool], entry: bool) -> u64 {
        let mut c = 0u64;
        x.visit(&mut |y| c = c.saturating_add(Self::node_size(y, memo, closure, entry)));
        c
    }

    /// One node, without its children (`visit` reaches those).
    fn node_size(x: &Expr, memo: &[Option<u64>], closure: &[bool], entry: bool) -> u64 {
        match x {
            Expr::Lit(_) | Expr::Untyped(_) | Expr::Var(_) | Expr::NoneLit => 0,
            Expr::Call(h, _, _) if entry && closure[*h] => 1,
            Expr::Call(h, _, _) => 1 + memo[*h].unwrap_or(0),
            _ => 1,
        }
    }
}
