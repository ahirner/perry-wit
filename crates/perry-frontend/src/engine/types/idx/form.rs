use super::{CasesId, ClassInstId, FuncIdentity, LocId, PropertiesId, Ty, TypeListId};
use crate::{shapes::TypeName, source::ClassId};
use perry_mir::{Absent, RegexShape, ValueClass, ValueKind};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ScalarEquality {
    SameKind,
    Unequal,
    Numeric,
}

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
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CellKind {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.is_array()))]
    pub(crate) fn is_array(self) -> bool {
        matches!(self, Self::Array | Self::LocalArray)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.is_promise()))]
    pub(crate) fn is_promise(self) -> bool {
        matches!(self, Self::Promise)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum TyKind {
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
    Named(TypeName),
    Literal(TypeName),
    Regex(RegexShape),
    WitCarrier(pliron::r#type::TypeHandle),
    Variant(CasesId),
    Signature {
        params: PropertiesId,
        result: Ty,
        is_async: bool,
        is_generator: bool,
    },
    TypeVar(TypeName),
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
        base: TypeName,
        args: TypeListId,
    },
    Object {
        props: PropertiesId,
        index: Option<Ty>,
    },
    Func(FuncIdentity),
    ClassConstructor(ClassId),
    ClassInst(ClassInstId),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TyKind {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.is_array()))]
    pub(in crate::engine) fn is_array(&self) -> bool {
        matches!(self, Self::Array(_)) || self.is_array_cell()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.lists()))]
    pub(in crate::engine) fn lists(self) -> bool {
        matches!(self, Self::Array(_) | Self::Tuple(_))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.is_array_cell()))]
    pub(in crate::engine) fn is_array_cell(&self) -> bool {
        matches!(self, Self::Cell { kind, .. } if kind.is_array())
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.function()))]
    pub(crate) fn function(self) -> Option<FuncIdentity> {
        match self {
            Self::Func(f) => Some(f),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.is_promise()))]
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

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.scalar()))]
    pub(crate) fn scalar(self) -> Option<ValueKind> {
        match self.direct() {
            Some(kind) => kind.scalar(),
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.refers()))]
    pub(crate) fn refers(self) -> bool {
        self.scalar().is_none()
            && !matches!(self, Self::Void | Self::Null | Self::Never | Self::Symbol)
    }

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

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.direct()))]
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

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.widened(ty)))]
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
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec)]
        pub(crate) const $next: Self=Self($id);
        builtins!(@index $id+1; $($tail,)*);
    };
    ($($name:ident => $form:expr,)*) => {
        impl Ty {
            builtins!(@index 0; $($name,)*);
        }

        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec)]
        pub(crate) const INITIAL_KINDS: [TyKind; 15] = [$($form,)*];
    }
}

builtins! {
    BOTTOM => TyKind::Bottom,
    OPEN => TyKind::Open,
    DYNAMIC => TyKind::Dynamic,
    NEVER => TyKind::Never,
    VOID => TyKind::Void,
    NULL => TyKind::Null,
    BOOLEAN => TyKind::Boolean,
    NUMBER => TyKind::Number,
    INT32 => TyKind::Int32,
    BIGINT => TyKind::BigInt,
    STRING => TyKind::String,
    SYMBOL => TyKind::Symbol,
    TIMER => TyKind::Timer,
    BOXED_REASON => TyKind::BoxedReason,
    DYNAMIC_ARRAY => TyKind::Array(Ty::DYNAMIC),
}
