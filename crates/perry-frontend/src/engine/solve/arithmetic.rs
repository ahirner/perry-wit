use crate::engine::{
    relation::Register,
    types::{Ty, TyKind},
};
use perry_hir::ir::{BinaryOp, CompareOp, UnaryOp};
use perry_mir::Primitive;

#[derive(Clone, Copy)]
pub(super) enum Expression {
    Unary(UnaryOp, Register),
    Numeric(Register),
    Narrow(perry_contract::types::Integer, Register),
    Binary(BinaryOp, Register, Register),
    Imul(Register, Register),
    Compare(CompareOp, Register, Register),
    Magnitude(crate::TypeName),
    DateNow,
    Inspect(Register),
    Print(perry_input::Stream, Register),
    Math(perry_input::Math, Option<Register>, Option<Register>),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Operand {
    Number,
    Text,
    Big,
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Binary {
    Add,
    Numeric,
    Signed,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Apply {
    Numeric,
    Signed,
    Right(Binary, Operand),
}

impl Operand {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns Self::of(k)))]
    pub(super) fn of(k: TyKind) -> Self {
        match k {
            TyKind::Scalar(Primitive::BigInt) => Self::Big,
            TyKind::Literal(_) | TyKind::Scalar(Primitive::String) => Self::Text,
            TyKind::NumberLiteral(_)
            | TyKind::BooleanLiteral(_)
            | TyKind::Scalar(_)
            | TyKind::Null
            | TyKind::Void => Self::Number,
            _ => Self::Unknown,
        }
    }
}

impl Apply {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.result(k)))]
    pub(super) fn result(self, k: TyKind) -> Ty {
        use Operand::*;
        let rhs = Operand::of(k);
        let signed = match self {
            Self::Signed | Self::Right(Binary::Signed, _) => true,
            _ => false,
        };
        let number = if signed { Ty::INT32 } else { Ty::NUMBER };
        match self {
            Self::Right(Binary::Add, _) if matches!(rhs, Text) => Ty::STRING,
            Self::Right(Binary::Add, Text) => Ty::STRING,
            Self::Right(_, Unknown) => Ty::DYNAMIC,
            Self::Right(_, lhs) if matches!(lhs, Big) != matches!(rhs, Big) => Ty::DYNAMIC,
            _ => match rhs {
                Unknown => Ty::DYNAMIC,
                Big => Ty::BIGINT,
                Number | Text => number,
            },
        }
    }
}
