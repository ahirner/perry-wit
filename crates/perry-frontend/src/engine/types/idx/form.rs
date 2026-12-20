use super::{CasesId, ClassInstId, LocId, PropertiesId, Ty, TypeListId};
use perry_mir::{Absent, RegexShape, ValueClass, ValueKind};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ScalarEquality {
    SameKind,
    Unequal,
    Numeric,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() == (scalar_kind(left) && scalar_kind(right)),
        out == Some(ScalarEquality::SameKind) ==> left == right,
        out == Some(ScalarEquality::Unequal) ==> left != right && !loose,
        out == Some(ScalarEquality::Numeric) ==> left != right && loose,
))]
pub(crate) fn scalar_equality(
    left: Option<ValueKind>,
    right: Option<ValueKind>,
    loose: bool,
) -> Option<ScalarEquality> {
    let a = left?.scalar()?;
    let b = right?.scalar()?;
    Some(if a == b {
        ScalarEquality::SameKind
    } else if loose {
        ScalarEquality::Numeric
    } else {
        ScalarEquality::Unequal
    })
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum CellKind {
    Array,
    LocalArray,
    Promise,
}
impl CellKind {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns matches!(self, Self::Array | Self::LocalArray)))]
    pub(crate) fn is_array(self) -> bool {
        matches!(self, Self::Array | Self::LocalArray)
    }
    pub(crate) fn is_promise(self) -> bool {
        matches!(self, Self::Promise)
    }
}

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
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.array()))]
    pub(in crate::engine) fn is_array(&self) -> bool {
        matches!(self, Self::Array(_)) || self.is_array_cell()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.array_cell()))]
    pub(in crate::engine) fn is_array_cell(&self) -> bool {
        matches!(self, Self::Cell { kind, .. } if kind.is_array())
    }

    pub(crate) fn function(self) -> Option<F> {
        match self {
            Self::Func(f) => Some(f),
            _ => None,
        }
    }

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

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        returns if self is Func { None } else { self.direct() },
    ))]
    pub(crate) fn scalar(self) -> Option<ValueKind> {
        self.direct()?.scalar()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.observation(out)))]
    pub(crate) fn known_class(self) -> Option<ValueClass> {
        use ValueKind as K;
        match self {
            Self::Void => Some(Absent::Undefined.class()),
            Self::Null => Some(Absent::Null.class()),
            Self::Symbol => Some(ValueClass::Symbol),
            Self::ClassConstructor(_) => K::Callable.class(),
            Self::Object { .. } | Self::Tuple(_) | Self::ClassInst(_) => K::Record.class(),
            Self::Regex(_) => K::Regex.class(),
            form if form.is_array() => K::Array.class(),
            _ => self.direct()?.class(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.direct()))]
    pub(crate) fn direct(self) -> Option<ValueKind> {
        use ValueKind as K;
        match self {
            Self::Number | Self::NumberLiteral(_) | Self::Int32 => Some(K::Number),
            Self::String | Self::Literal(_) => Some(K::String),
            Self::Boolean | Self::BooleanLiteral(_) => Some(K::Boolean),
            Self::BigInt => Some(K::BigInt),
            Self::Func(_) => Some(K::Callable),
            _ => None,
        }
    }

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
        pub(crate) const $next: Self=Self($id);
        builtins!(@index $id+1; $($tail,)*);
    };
    ($($name:ident => $form:expr,)*) => {
        impl Ty {
            builtins!(@index 0; $($name,)*);
        }

        #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures initial(out@)))]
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
