use super::{CasesId, ClassInstId, LocId, PropertiesId, Ty, TypeListId};
use perry_mir::{RegexShape, ValueKind};

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum CellKind {
    Array,
    LocalArray,
    Promise,
}
impl CellKind {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==matches!(self,Self::Array | Self::LocalArray)))]
    pub(crate) fn is_array(self) -> bool {
        matches!(self, Self::Array | Self::LocalArray)
    }
    pub(crate) fn is_promise(self) -> bool {
        matches!(self, Self::Promise)
    }
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Form<N, H, F, C> {
    Bottom,
    Open,
    Dynamic,
    Never,
    Void,
    Null,
    Boolean,
    Number,
    NumberLiteral(u64),
    BooleanLiteral(bool),
    Int32,
    BigInt,
    String,
    Symbol,
    Timer,
    Named(N),
    Literal(N),
    Regex(RegexShape),
    WitCarrier(H),
    Variant(CasesId),
    Signature {
        params: PropertiesId,
        result: Ty,
        is_async: bool,
        is_generator: bool,
    },
    TypeVar(N),
    Array(Ty),
    Cell {
        loc: LocId,
        kind: CellKind,
    },
    /// An unknown thrown value whose exception owner already holds its boxed representation.
    BoxedReason,
    /// An exception owner carrying a source-level thrown value.
    Caught(Ty),
    /// Fulfillment value and rejection reason.
    Promise(Ty, Ty),
    Tuple(TypeListId),
    Union(TypeListId),
    Generic {
        base: N,
        args: TypeListId,
    },
    Object {
        props: PropertiesId,
        index: Option<Ty>,
    },
    Func(F),
    ClassConstructor(C),
    ClassInst(ClassInstId),
}

impl<N, H, F, C> Form<N, H, F, C> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.array()))]
    pub(in crate::engine) fn is_array(&self) -> bool {
        matches!(self, Self::Array(_)) || self.is_array_cell()
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.array_cell()))]
    pub(in crate::engine) fn is_array_cell(&self) -> bool {
        matches!(self, Self::Cell { kind, .. } if kind.is_array())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures out.is_some()==(self is Func),if let Self::Func(f)=self {out==Some(f)}else{out==None},
    ))]
    pub(crate) fn function(self) -> Option<F> {
        match self {
            Self::Func(f) => Some(f),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.future()))]
    pub(in crate::engine) fn is_promise(&self) -> bool {
        matches!(
            self,
            Self::Promise(..)
                | Self::Cell {
                    kind: CellKind::Promise,
                    ..
                }
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        ensures out is Some && out.unwrap() is Number <==> self is Number || self is Int32 || self is NumberLiteral,
            out is Some && out.unwrap() is String <==> self is String || self is Literal,
            out is Some && out.unwrap() is Boolean <==> self is Boolean || self is BooleanLiteral,
            out is Some && out.unwrap() is BigInt <==> self is BigInt,
            out.is_some() <==> self.primitive(),
    ))]
    pub(crate) fn scalar(self) -> Option<ValueKind> {
        use ValueKind as K;
        Some(match self {
            Self::Number | Self::NumberLiteral(_) | Self::Int32 => K::Number,
            Self::String | Self::Literal(_) => K::String,
            Self::Boolean | Self::BooleanLiteral(_) => K::Boolean,
            Self::BigInt => K::BigInt,
            _ => return None,
        })
    }
}

// A binary64 is an i32 exactly when its significand is divisible by the
// denominator, with separate cases for positive zero and -2^31.
#[cfg_attr(verus_keep_ghost, verus_spec(out=> ensures out==integer(bits)))]
fn integer_literal(bits: u64) -> bool {
    proof! { integer_minimum(bits); }
    if bits == 0 || bits == 0xc1e0_0000_0000_0000 {
        return true;
    }
    let exponent = (bits >> 52) & 2047;
    if !(1023..1054).contains(&exponent) {
        return false;
    }
    let shift = 1075 - exponent;
    proof! {aligned(bits,shift);}
    bits & ((1u64 << shift) - 1) == 0
}

impl<N, H, F, C> Form<N, H, F, C> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=> ensures out==self.integral()))]
    pub(crate) fn fits_int32(self) -> bool {
        match self {
            Self::Int32 => true,
            Self::NumberLiteral(bits) => integer_literal(bits),
            _ => false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=> ensures self.widened_to(ty,out)))]
    pub(crate) fn widened(self, ty: Ty) -> Ty {
        match self {
            Self::Literal(_) => Ty::STRING,
            Self::NumberLiteral(_) => Ty::NUMBER,
            Self::BooleanLiteral(_) => Ty::BOOLEAN,
            _ => ty,
        }
    }
}

macro_rules! builtins {
    (@index $id:expr;) => {};
    (@index $id:expr; $next:ident, $($tail:ident,)*) => {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub(crate) const $next: Self=Self($id);
        builtins!(@index $id+1; $($tail,)*);
    };
    ($($name:ident => $form:expr,)*) => {
        impl Ty {
            builtins!(@index 0; $($name,)*);
        }

        #[cfg_attr(verus_keep_ghost, verus_spec(out=> ensures initial(out@)))]
        pub(crate) fn initial_forms<N,H,F,C>()->[Form<N,H,F,C>;15] {
            [$($form,)*]
        }
    }
}

builtins! {
    BOTTOM => Form::Bottom,
    OPEN => Form::Open,
    DYNAMIC => Form::Dynamic,
    NEVER => Form::Never,
    VOID => Form::Void,
    NULL => Form::Null,
    BOOLEAN => Form::Boolean,
    NUMBER => Form::Number,
    INT32 => Form::Int32,
    BIGINT => Form::BigInt,
    STRING => Form::String,
    SYMBOL => Form::Symbol,
    TIMER => Form::Timer,
    BOXED_REASON => Form::BoxedReason,
    DYNAMIC_ARRAY => Form::Array(Ty::DYNAMIC),
}
