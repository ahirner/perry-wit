use super::{
    CasesId, ClassInstId, Collection, FuncIdentity, ObjectId, PropertiesId, Ty, TypeListId,
};
use crate::{shapes::TypeName, source::ClassId};
use perry_mir::{Absent, BuiltinHome, Integer, RegexShape, ValueClass, ValueKind};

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
    Record(PropertiesId),
    /// An object that accepts new members. One slot holds every member.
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Layout {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.lists()))]
    pub(in crate::engine) fn lists(self) -> bool {
        matches!(self, Self::Array(_) | Self::Tuple(_))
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
    /// A number or bigint that the host takes in this domain.
    Integer(Integer),
    Literal(TypeName),
    Regex(RegexShape),
    WitCarrier(pliron::r#type::TypeHandle),
    Variant(CasesId),
    /// The object at a location. [TypeTable::kind](super::TypeTable::kind) reads its layout.
    At(ObjectId),
    /// Without a location it describes a value or a declared type.
    Layout(Layout),
    /// An unknown thrown value whose exception owner already holds its boxed representation.
    BoxedReason,
    /// An exception owner carrying a source-level thrown value.
    Caught(Ty),
    Union(TypeListId),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TyKind {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.is_array()))]
    pub(in crate::engine) fn is_array(&self) -> bool {
        matches!(self, Self::Layout(Layout::Array(_)))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.lists()))]
    pub(in crate::engine) fn lists(self) -> bool {
        matches!(self, Self::Layout(Layout::Array(_) | Layout::Tuple(_)))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.function()))]
    pub(crate) fn function(self) -> Option<FuncIdentity> {
        match self {
            Self::Layout(Layout::Function(Callee::Body(f))) => Some(f),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.is_promise()))]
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

    /// A throw keeps the value as it is unless dynamic code reads what is thrown.
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.thrown_as_is()))]
    pub(crate) fn thrown_as_is(self) -> bool {
        matches!(self, Self::Layout(Layout::Array(_) | Layout::Record(_)))
    }

    /// The value can hold an object whose location the type does not name.
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.unnamed()))]
    pub(crate) fn unnamed(self) -> bool {
        matches!(
            self,
            Self::Open | Self::Dynamic | Self::BoxedReason | Self::Caught(_)
        )
    }

    /// Whether the value is a record or a class instance, if the kind decides it.
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.is_record()))]
    pub(crate) fn is_record(self) -> Option<bool> {
        match self {
            Self::Layout(Layout::Record(_) | Layout::Dictionary(_) | Layout::Instance { .. }) => {
                Some(true)
            }
            Self::Layout(_) | Self::Native(_) | Self::Regex(_) => Some(false),
            _ => None,
        }
    }

    pub(crate) fn known_class(self) -> Option<ValueClass> {
        use ValueKind as K;
        match self {
            Self::Void => Some(Absent::Undefined.class()),
            Self::Null => Some(Absent::Null.class()),
            Self::Symbol => Some(ValueClass::Symbol),
            Self::Layout(Layout::Function(Callee::Constructor(_))) => K::Callable.class(),
            Self::Layout(
                Layout::Record(_)
                | Layout::Dictionary(_)
                | Layout::Tuple(_)
                | Layout::Instance { .. },
            ) => K::Record.class(),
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
            Self::Layout(Layout::Function(Callee::Body(_))) => Some(K::Callable),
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
    DYNAMIC_ARRAY => TyKind::Layout(Layout::Array(Ty::DYNAMIC)),
}
