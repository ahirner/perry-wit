use super::{
    body::Bound,
    property::{Property, Provenance, Value},
};
use crate::engine::types::Aggregate;
use crate::engine::{
    relation::Register,
    types::{Ty, TyKind},
};
use perry_hir::ir::{BinaryOp, CompareOp, UnaryOp};
use perry_mir::Primitive;

#[derive(Clone, Copy)]
pub(super) enum Resolution {
    Read(Register, Register),
    Write(Register, Register, Register, Option<Register>),
    Extract(Register, crate::engine::types::NameId, bool),
    Data(Register, Register, Register),
}

#[derive(Clone, Copy)]
pub(super) enum Expression {
    Property(Resolution),
    Unary(UnaryOp, Register),
    Update(perry_hir::ir::UpdateOp, Register, Register),
    Narrow(perry_contract::types::Integer, Register),
    Binary(BinaryOp, Register, Register),
    Imul(Register, Register),
    Compare(CompareOp, Register, Register),
    Magnitude(crate::TypeName),
    FunctionCase(Register, u32),
    Position,
    Registry,
    CollectionEntry([Register; 4]),
    DateNow,
    Run(
        perry_input::Routine,
        Register,
        Option<Register>,
        Option<Register>,
    ),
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
    Counter(Bound),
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
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.result(k,origin)))]
    pub(super) fn result(self, k: TyKind, origin: Provenance) -> Value {
        if let Self::Counter(limit) = self {
            let index = match limit {
                Bound::Value => matches!(
                    origin,
                    Provenance::Key(Property::Item(_) | Property::Element)
                ),
                Bound::Length => matches!(
                    k,
                    TyKind::ListLiteral
                        | TyKind::Fixed(Aggregate::Array(_) | Aggregate::Tuple(_))
                        | TyKind::Literal(_)
                        | TyKind::Scalar(Primitive::String)
                ),
            };
            Value {
                ty: Ty::NUMBER,
                origin: if index {
                    Provenance::Key(Property::Element)
                } else {
                    Provenance::Scalar
                },
            }
        } else {
            use Operand::*;
            let rhs = Operand::of(k);
            let signed = match self {
                Self::Signed | Self::Right(Binary::Signed, _) => true,
                _ => false,
            };
            let number = if signed { Ty::INT32 } else { Ty::NUMBER };
            Value::scalar(match self {
                Self::Right(Binary::Add, _) if matches!(rhs, Text) => Ty::STRING,
                Self::Right(Binary::Add, Text) => Ty::STRING,
                Self::Right(_, Unknown) => Ty::DYNAMIC,
                Self::Right(_, lhs) if matches!(lhs, Big) != matches!(rhs, Big) => Ty::DYNAMIC,
                _ => match rhs {
                    Unknown => Ty::DYNAMIC,
                    Big => Ty::BIGINT,
                    Number | Text => number,
                },
            })
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns result_of(op,site)))]
pub(super) fn result_of(
    op: perry_input::Routine,
    site: crate::engine::relation::OriginId,
) -> Value {
    use perry_input::Routine::*;
    match op {
        StartIterator | Number | CharCodeAt | IndexOf | ParseFloat | ParseInt => {
            Value::scalar(Ty::NUMBER)
        }
        InstanceOf | HasBrand | HasPrototype | MatchingArrays | HeaderHas | StartsWith
        | EndsWith | Includes | Boolean | ArrayIsArray | IsSealed | IsFrozen | IsExtensible
        | SameValue | Enumerable => Value::scalar(Ty::BOOLEAN),
        BigInt => Value::scalar(Ty::BIGINT),
        NewError | JsonParse | ObjectCreate | OwnNames | OwnSymbols | OwnDescriptor
        | ObjectKeys | ForInKeys => Value::dynamic(Provenance::Object(site)),
        NewSymbol | InternSymbol(_) | Description | SymbolKey | Iterator(_) | CollectionSlot
        | HeaderGet | PropertyKey | GetPrototype | BuiltinPrototype | DefineClass
        | ConstructArray | CopyKeys | InstallPrototypes | ToObject => {
            Value::dynamic(Provenance::Open)
        }
        RequireObject | RetireEntry | SetCollectionSlot | HeaderSet | HeaderAppend
        | HeaderDelete | LinkPrototype | DefineMethod | Define | CopyProperties
        | DefineProperty | DefineData | DefineProperties | SetPrototype | SetIntegrity(_) => {
            Value::scalar(Ty::VOID)
        }
        Join => Value::scalar(Ty::STRING),
        JsonStringify => Value::scalar(Ty::DYNAMIC),
        ObjectString | String | Template | TypeOf | Upper | Lower | Trim | TrimStart | TrimEnd
        | CharAt | Repeat | Slice | Substring | FromCodePoint | FromCharCode => {
            Value::scalar(Ty::STRING)
        }
    }
}
