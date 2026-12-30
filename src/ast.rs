use crate::span::Span;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Program {
    pub items: Vec<Item>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
    Import { path: String, span: Span },
    TypeAlias(TypeAlias),
    StructDef(StructDef),
    EnumDef(EnumDef),
    TraitDef(TraitDef),
    ImplBlock(ImplBlock),
    Function(Function),
    SpecFn(SpecFn),
    ExternFn(ExternFn),
    ModelCheck(ModelCheckSpec),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumVariantDef {
    pub name: String,
    pub fields: Vec<TypeExpr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumDef {
    pub packed: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub variants: Vec<EnumVariantDef>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitMethodSig {
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitDef {
    pub name: String,
    pub type_params: Vec<String>,
    pub methods: Vec<TraitMethodSig>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplBlock {
    pub trait_name: Option<String>,
    pub target_type: String,
    pub methods: Vec<Function>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeAlias {
    pub name: String,
    pub base: TypeExpr,
    pub refinement: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructDef {
    pub layout_binary: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub fields: Vec<(String, TypeExpr, Span)>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum VerifyTier {
    L0Safe,           // Default: origin + effect safe
    L1Tested,         // #[tested] / #[model_check]
    L2Contract,       // #[contract]: SMT-discharged requires/ensures
    L3Verified,       // #[verified]: independent proof kernel
    L3VerifiedBinary, // #[verified_binary]: kernel + verified lowering target
}

impl VerifyTier {
    pub fn as_str(&self) -> &'static str {
        match self {
            VerifyTier::L0Safe => "L0",
            VerifyTier::L1Tested => "L1",
            VerifyTier::L2Contract => "L2",
            VerifyTier::L3Verified => "L3",
            VerifyTier::L3VerifiedBinary => "L3-binary",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParamMode {
    Borrow, // Default read-only borrow (no lifetime annotation needed)
    Mut,    // Explicit mutable borrow
    Move,   // Ownership transfer (linear/affine consumption)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub mode: ParamMode,
    pub name: String,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeExpr {
    Int,                                    // i64
    UInt,                                   // u64
    FixedInt { signed: bool, bits: u8 },    // u8, u16, u32, i8, i16, i32
    EndianInt { bits: u8, big_endian: bool }, // u16le, u16be, u32le, u32be, u64le, u64be
    Float(u8),                              // f32, f64
    Simd { elem: String, lanes: u8 },       // u8x16, u8x32, i64x4
    Bool,                                   // bool
    Str,                                    // str
    Unit,                                   // ()
    View(Box<TypeExpr>),                    // view T (origin-inferred borrowed view, no 'a!)
    Slice(Box<TypeExpr>),                   // [T]
    MutSlice(Box<TypeExpr>),                // mut [T] (mutable slice for in-place patching!)
    Untrusted(Box<TypeExpr>),               // Untrusted<T> (compile-time taint wrapper!)
    Generic(String, Vec<TypeExpr>),         // Vec<T>, Map<K, V>, Custom<T>
    Named(String),                          // Refinement alias, struct, enum, or type param
}

impl fmt::Display for TypeExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TypeExpr::Int => write!(f, "i64"),
            TypeExpr::UInt => write!(f, "u64"),
            TypeExpr::FixedInt { signed, bits } => {
                write!(f, "{}{}", if *signed { "i" } else { "u" }, bits)
            }
            TypeExpr::EndianInt { bits, big_endian } => {
                write!(f, "u{}{}", bits, if *big_endian { "be" } else { "le" })
            }
            TypeExpr::Float(bits) => write!(f, "f{}", bits),
            TypeExpr::Simd { elem, lanes } => write!(f, "{}x{}", elem, lanes),
            TypeExpr::Bool => write!(f, "bool"),
            TypeExpr::Str => write!(f, "str"),
            TypeExpr::Unit => write!(f, "()"),
            TypeExpr::View(inner) => write!(f, "view {}", inner),
            TypeExpr::Slice(inner) => write!(f, "[{}]", inner),
            TypeExpr::MutSlice(inner) => write!(f, "mut [{}]", inner),
            TypeExpr::Untrusted(inner) => write!(f, "Untrusted<{}>", inner),
            TypeExpr::Generic(name, args) => {
                let s: Vec<String> = args.iter().map(|a| a.to_string()).collect();
                write!(f, "{}<{}>", name, s.join(", "))
            }
            TypeExpr::Named(n) => write!(f, "{}", n),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    pub tier: VerifyTier,
    pub checkfree: bool,
    pub checked_overflow: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub params: Vec<Param>,
    pub ret_ty: TypeExpr,
    pub effects: BTreeSet<String>,
    pub forbidden_effects: BTreeSet<String>,
    pub resource_limits: BTreeMap<String, i64>,
    pub raises: Vec<String>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecFn {
    pub tier: VerifyTier,
    pub checkfree: bool,
    pub checked_overflow: bool,
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: TypeExpr,
    pub effects: BTreeSet<String>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternFn {
    pub abi: String, // e.g., "rust" or "c"
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: TypeExpr,
    pub effects: BTreeSet<String>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub span: Span,
}

/// Blood-style finite-state model checking block:
/// `model Airlock { state { inner: bool = false, outer: bool = false } action open_inner { ... } invariant { !(inner && outer) } }`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelCheckSpec {
    pub name: String,
    pub state_vars: Vec<(String, TypeExpr, Expr, Span)>,
    pub actions: Vec<ModelAction>,
    pub invariants: Vec<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelAction {
    pub name: String,
    pub guard: Option<Expr>,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stmt {
    Let {
        mutable: bool,
        name: String,
        ty: Option<TypeExpr>,
        value: Expr,
        span: Span,
    },
    Assign {
        target: String,
        value: Expr,
        span: Span,
    },
    IndexAssign {
        target: String,
        index: Expr,
        value: Expr,
        span: Span,
    },
    Match {
        scrutinee: Expr,
        arms: Vec<MatchArm>,
        span: Span,
    },
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
        span: Span,
    },
    While {
        cond: Expr,
        invariant: Option<Expr>,
        decreases: Option<Expr>,
        body: Vec<Stmt>,
        span: Span,
    },
    Arena {
        name: Option<String>,
        body: Vec<Stmt>,
        span: Span,
    },
    Return {
        value: Option<Expr>,
        span: Span,
    },
    Assert {
        cond: Expr,
        span: Span,
    },
    Assume {
        cond: Expr,
        span: Span,
    },
    ExprStmt {
        expr: Expr,
        span: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Pattern {
    Wildcard,
    IntLit(i64),
    BoolLit(bool),
    Variant {
        enum_name: String,
        variant: String,
        bindings: Vec<String>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    WrapAdd, // +%
    WrapSub, // -%
    WrapMul, // *%
    BitAnd,  // &
    BitOr,   // |
    BitXor,  // ^
    Shl,     // <<
    Shr,     // >>
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies, // ==>
}

impl BinOp {
    pub fn as_str(&self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "%",
            BinOp::WrapAdd => "+%",
            BinOp::WrapSub => "-%",
            BinOp::WrapMul => "*%",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
            BinOp::Implies => "==>",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
    BitNot, // ~
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprKind {
    IntLit(i64),
    BoolLit(bool),
    StrLit(String),
    Var(String),
    Result,
    Old(Box<Expr>),
    Move(String),
    View(Box<Expr>),
    ArrayLit(Vec<Expr>),
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
    },
    BitSlice {
        base: Box<Expr>,
        hi: u8,
        lo: u8,
    },
    EnumVariant {
        enum_name: String,
        variant: String,
        args: Vec<Expr>,
    },
    Field {
        base: Box<Expr>,
        field: String,
    },
    Unary {
        op: UnOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Call {
        callee: String,
        args: Vec<CallArg>,
    },
    EffectCall {
        effect: String, // e.g., "Net", "Clock", "Rng", "Fs"
        op: String,     // e.g., "send", "now", "next"
        args: Vec<Expr>,
    },
    IfExpr {
        cond: Box<Expr>,
        then_expr: Box<Expr>,
        else_expr: Box<Expr>,
    },
    Forall {
        var: String,
        lo: Box<Expr>,
        hi: Box<Expr>,
        body: Box<Expr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallArg {
    pub mode: ParamMode,
    pub expr: Expr,
}

impl Expr {
    pub fn pretty(&self) -> String {
        match &self.kind {
            ExprKind::IntLit(n) => n.to_string(),
            ExprKind::BoolLit(b) => b.to_string(),
            ExprKind::StrLit(s) => format!("\"{}\"", s),
            ExprKind::Var(v) => v.clone(),
            ExprKind::Result => "result".into(),
            ExprKind::Old(e) => format!("old({})", e.pretty()),
            ExprKind::Move(v) => format!("move {}", v),
            ExprKind::View(e) => format!("view {}", e.pretty()),
            ExprKind::ArrayLit(items) => {
                let parts: Vec<String> = items.iter().map(|e| e.pretty()).collect();
                format!("[{}]", parts.join(", "))
            }
            ExprKind::Index { base, index } => format!("{}[{}]", base.pretty(), index.pretty()),
            ExprKind::BitSlice { base, hi, lo } => format!("{}[{}..{}]", base.pretty(), hi, lo),
            ExprKind::Forall { var, lo, hi, body } => {
                format!("forall ({} in {}..{}) {{ {} }}", var, lo.pretty(), hi.pretty(), body.pretty())
            }
            ExprKind::EnumVariant { enum_name, variant, args } => {
                if args.is_empty() {
                    format!("{}::{}", enum_name, variant)
                } else {
                    let parts: Vec<String> = args.iter().map(|e| e.pretty()).collect();
                    format!("{}::{}({})", enum_name, variant, parts.join(", "))
                }
            }
            ExprKind::Field { base, field } => format!("{}.{}", base.pretty(), field),
            ExprKind::Unary { op, expr } => match op {
                UnOp::Neg => format!("(-{})", expr.pretty()),
                UnOp::Not => format!("(!{})", expr.pretty()),
                UnOp::BitNot => format!("(~{})", expr.pretty()),
            },
            ExprKind::Binary { op, left, right } => {
                format!("({} {} {})", left.pretty(), op.as_str(), right.pretty())
            }
            ExprKind::Call { callee, args } => {
                let parts: Vec<String> = args
                    .iter()
                    .map(|a| match a.mode {
                        ParamMode::Borrow => a.expr.pretty(),
                        ParamMode::Mut => format!("mut {}", a.expr.pretty()),
                        ParamMode::Move => format!("move {}", a.expr.pretty()),
                    })
                    .collect();
                format!("{}({})", callee, parts.join(", "))
            }
            ExprKind::EffectCall { effect, op, args } => {
                let parts: Vec<String> = args.iter().map(|e| e.pretty()).collect();
                format!("{}.{}({})", effect, op, parts.join(", "))
            }
            ExprKind::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => format!(
                "if {} {{ {} }} else {{ {} }}",
                cond.pretty(),
                then_expr.pretty(),
                else_expr.pretty()
            ),
        }
    }
}

/// Canonical serialization for content-addressed semantic hashing (ignores whitespace/comments).
pub fn canonical_fn_signature(
    name: &str,
    params: &[Param],
    ret_ty: &TypeExpr,
    effects: &BTreeSet<String>,
    requires: &[Expr],
    ensures: &[Expr],
) -> String {
    let mut s = format!("fn {}(", name);
    for (i, p) in params.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        let m = match p.mode {
            ParamMode::Borrow => "",
            ParamMode::Mut => "mut ",
            ParamMode::Move => "move ",
        };
        s.push_str(&format!("{}{}: {}", m, p.name, p.ty));
    }
    s.push_str(&format!(") -> {}", ret_ty));
    if !effects.is_empty() {
        let effs: Vec<&String> = effects.iter().collect();
        s.push_str(" needs { ");
        for (i, e) in effs.iter().enumerate() {
            if i > 0 {
                s.push_str(", ");
            }
            s.push_str(e);
        }
        s.push_str(" }");
    }
    for r in requires {
        s.push_str(&format!(" requires {{ {} }}", r.pretty()));
    }
    for e in ensures {
        s.push_str(&format!(" ensures {{ {} }}", e.pretty()));
    }
    s
}

pub fn canonical_fn_body_hash(f: &Function) -> String {
    let mut s = canonical_fn_signature(
        &f.name,
        &f.params,
        &f.ret_ty,
        &f.effects,
        &f.requires,
        &f.ensures,
    );
    s.push_str(&format!(" tier={} body={:?}", f.tier.as_str(), f.body));
    crate::hash::sha256_hex(s.as_bytes())
}

pub fn canonical_spec_hash(
    name: &str,
    params: &[Param],
    ret_ty: &TypeExpr,
    effects: &BTreeSet<String>,
    requires: &[Expr],
    ensures: &[Expr],
) -> String {
    let sig = canonical_fn_signature(name, params, ret_ty, effects, requires, ensures);
    crate::hash::sha256_hex(sig.as_bytes())
}
