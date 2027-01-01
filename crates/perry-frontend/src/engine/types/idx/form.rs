use super::{
    CasesId, ClassInstId, Collection, FuncIdentity, NameId, ObjectId, PropertiesId, Ty, TypeListId,
};
use crate::{shapes::TypeName, source::ClassId};
use perry_mir::{BuiltinHome, Integer, RegexShape, ValueClass, ValueKind};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(crate) enum Property {
    Field(NameId),
    Argument(u32),
    Symbol(NameId),
    AnySymbol,
    Item(u32),
    Element,
    Text,
    Any,
    Entry(u32),
}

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
pub(crate) enum Callee {
    Body(FuncIdentity),
    Constructor(ClassId),
    Declared {
        params: PropertiesId,
        result: Ty,
        is_async: bool,
        is_generator: bool,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Layout {
    Array(Ty),
    Tuple(TypeListId),
    Sequence(TypeListId, perry_mir::sequence::Bounds),
    Record(PropertiesId),
    Dictionary(Ty),
    Collection {
        class: Collection,
        slots: TypeListId,
    },
    /// Fulfillment value and rejection reason.
    Promise(Ty, Ty),
    Function(Callee),
    Instance {
        class: ClassInstId,
        fields: PropertiesId,
    },
}

impl Layout {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self is Array || self is Tuple || self is Sequence))]
    pub(in crate::engine) fn lists(self) -> bool {
        matches!(self, Self::Array(_) | Self::Tuple(_) | Self::Sequence(..))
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
    Native(BuiltinHome),
    Integer(Integer),
    Literal(TypeName),
    Regex(RegexShape),
    WitCarrier(pliron::r#type::TypeHandle),
    Variant(CasesId),
    At(ObjectId),
    Layout(Layout),
    /// An unknown thrown value whose exception owner already holds its boxed representation.
    BoxedReason,
    /// An exception owner carrying a source-level thrown value.
    Caught(Ty),
    Union(TypeListId),
    JsonChoice(TypeListId),
    JsonLiteral(TypeName),
}

impl TyKind {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns *self matches TyKind::Layout(Layout::Array(_))))]
    pub(in crate::engine) fn is_array(&self) -> bool {
        matches!(self, Self::Layout(Layout::Array(_)))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.positional()))]
    pub(in crate::engine) fn lists(self) -> bool {
        matches!(self, Self::Layout(layout) if layout.lists())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.positional() || self matches TyKind::Layout(Layout::Dictionary(_))))]
    pub(in crate::engine) fn list_or_dictionary(self) -> bool {
        self.lists() || matches!(self, Self::Layout(Layout::Dictionary(_)))
    }

    pub(crate) fn function(self) -> Option<FuncIdentity> {
        match self {
            Self::Layout(Layout::Function(Callee::Body(f))) => Some(f),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self matches TyKind::Integer(d) && d.bits() == 64))]
    pub(in crate::engine) fn wide_integer(self) -> bool {
        matches!(self, Self::Integer(d) if d.bits() == 64)
    }

    pub(in crate::engine) fn is_promise(&self) -> bool {
        matches!(self, Self::Layout(Layout::Promise(..)))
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

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.thrown_as_is()))]
    pub(crate) fn thrown_as_is(self) -> bool {
        matches!(self, Self::Layout(Layout::Array(_) | Layout::Record(_)))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.unnamed()))]
    pub(crate) fn unnamed(self) -> bool {
        matches!(
            self,
            Self::Open | Self::Dynamic | Self::BoxedReason | Self::Caught(_)
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.known_class()))]
    pub(crate) fn known_class(self) -> Option<ValueClass> {
        match self {
            Self::Void => Some(ValueClass::Undefined),
            Self::Null => Some(ValueClass::Null),
            Self::Symbol => Some(ValueClass::Symbol),
            Self::Layout(Layout::Function(_)) => Some(ValueClass::Function),
            Self::Layout(Layout::Collection {
                class: Collection::Iterable | Collection::Unknown(_),
                ..
            }) => None,
            Self::Layout(_) | Self::Regex(_) => Some(ValueClass::Object),
            _ => match self.direct() {
                Some(kind) => kind.class(),
                None => None,
            },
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
            Self::Layout(Layout::Function(Callee::Body(_))) => Some(K::Callable),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self == kind_of(ty), ensures ty.le(out), !(kind_of(out) matches (Self::Literal(_) | Self::NumberLiteral(_) | Self::BooleanLiteral(_)))))]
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
    DYNAMIC_ARRAY => TyKind::Layout(Layout::Array(Ty::DYNAMIC)),
}
