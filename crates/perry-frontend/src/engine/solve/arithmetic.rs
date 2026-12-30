use super::property::{Property, Provenance, Value};
use crate::engine::types::Aggregate;
use crate::engine::{
    relation::Register,
    types::{Ty, TyKind},
};
use perry_hir::ir::{BinaryOp, CompareOp, UnaryOp};
use perry_mir::Primitive;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Limit(pub Bound, pub Register);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Bound {
    Value,
    Length,
}

#[derive(Clone, Copy)]
pub(super) enum Resolution {
    Read(Register, Register),
    Write(Register, Register, Register, Option<Register>),
    Extract(Register, crate::engine::types::NameId, bool),
    Data(Register, Register, Register),
}

#[derive(Clone, Copy)]
pub(super) enum Yield {
    Fixed(Ty),
    View,
}

#[derive(Clone, Copy)]
pub(super) enum Expression {
    Constant(Value),
    Counter(Register, Limit),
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
    Realm(Register, crate::engine::types::NameId),
    Service(perry_mir::Intrinsic, Operands, Yield),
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
    View,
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
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.result(k,input)))]
    pub(super) fn result(self, k: TyKind, input: Value) -> Value {
        if let Self::View = self {
            Value {
                ty: if matches!(k, TyKind::Native(_)) {
                    input.ty
                } else {
                    Ty::DYNAMIC
                },
                origin: Provenance::Open,
            }
        } else if let Self::Counter(limit) = self {
            let index = match limit {
                Bound::Value => matches!(
                    input.origin,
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
                origin: Provenance::Key(if index {
                    Property::Element
                } else {
                    Property::Any
                }),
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
        InstanceOf | HasPrototype | MatchingArrays | HeaderHas | StartsWith | EndsWith
        | Includes | Boolean | ArrayIsArray | IsSealed | IsFrozen | IsExtensible | SameValue
        | Enumerable => Value::scalar(Ty::BOOLEAN),
        BigInt => Value::scalar(Ty::BIGINT),
        NewError | JsonParse | ObjectCreate | OwnNames | OwnSymbols | OwnDescriptor
        | ObjectKeys | ForInKeys => Value::dynamic(Provenance::Object(site)),
        NewSymbol | InternSymbol(_) | Description | SymbolKey | Iterator(_) | HeaderGet
        | PropertyKey | GetPrototype | BuiltinPrototype | DefineClass | ConstructArray
        | CopyKeys | ToObject => Value::dynamic(Provenance::Open),
        RequireObject | HeaderSet | HeaderAppend | HeaderDelete | LinkPrototype | DefineMethod
        | Define | CopyProperties | DefineProperty | DefineData | DefineProperties
        | SetPrototype | SetIntegrity(_) => Value::scalar(Ty::VOID),
        Join => Value::scalar(Ty::STRING),
        JsonStringify => Value::scalar(Ty::DYNAMIC),
        ObjectString | String | Template | TypeOf | Upper | Lower | Trim | TrimStart | TrimEnd
        | CharAt | Repeat | Slice | Substring | FromCodePoint | FromCharCode => {
            Value::scalar(Ty::STRING)
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Operands {
    One([Register; 1]),
    Two([Register; 2]),
    Three([Register; 3]),
    Four([Register; 4]),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Operands {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
        out.is_some()==(0<n<=4 && forall |i:int| 0<=i<4 ==> (#[trigger] rows[i]).is_some()==(i<n)),
        out matches Some(o) ==> o.ordered().len()==n && forall |i:int| 0<=i<n ==> #[trigger] rows[i]==Some(o.ordered()[i])))]
    pub(super) fn bind(rows: [Option<Register>; 4], n: usize) -> Option<Self> {
        Some(match (n, rows[0], rows[1], rows[2], rows[3]) {
            (1, Some(a), None, None, None) => Self::One([a]),
            (2, Some(a), Some(b), None, None) => Self::Two([a, b]),
            (3, Some(a), Some(b), Some(c), None) => Self::Three([a, b, c]),
            (4, Some(a), Some(b), Some(c), Some(d)) => Self::Four([a, b, c, d]),
            _ => return None,
        })
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(v=>ensures v@==self.ordered(),v@.len()>0))]
    pub(super) fn registers(&self) -> &[Register] {
        match self {
            Self::One(v) => v,
            Self::Two(v) => v,
            Self::Three(v) => v,
            Self::Four(v) => v,
        }
    }
}
