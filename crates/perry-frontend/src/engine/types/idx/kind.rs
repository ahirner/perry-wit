use super::{NameId, PropertiesId, TemplateId, Ty, TypeListId};
use crate::TypeName;
use perry_input::ClassId;
use perry_mir::{Primitive, RegexShape};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum FuncIdentity {
    Static(TemplateId),
    Fresh(TemplateId),
    Capturing(TemplateId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(crate) enum Aggregate {
    Record(PropertiesId),
    Tuple(TypeListId),
    Array(Ty),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum TyKind {
    Bottom,
    Open,
    Dynamic,
    Never,
    Void,
    Null,
    Scalar(Primitive),
    NumberLiteral(u64),
    BooleanLiteral(bool),
    Symbol,
    Timer,
    Named(TypeName),
    Literal(TypeName),
    Regex(RegexShape),
    Native(pliron::r#type::TypeHandle),
    Signature {
        params: PropertiesId,
        result: Ty,
        is_async: bool,
        is_generator: bool,
    },
    TypeVar(TypeName),
    Fixed(Aggregate),
    ListLiteral,
    RecordLiteral(PropertiesId),
    /// A declaration identifies the prototype even when the fields coincide.
    Instance(u32, PropertiesId),
    /// An unknown thrown value whose exception owner already holds its boxed representation.
    BoxedReason,
    /// Fulfillment value and rejection reason.
    Promise(Ty, Ty),
    PromiseView,
    Union(TypeListId),
    Generic {
        base: TypeName,
        args: TypeListId,
    },
    Indexed {
        props: PropertiesId,
        index: Ty,
    },
    Func(FuncIdentity),
    ClassConstructor(ClassId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct ObjectProp {
    pub(crate) name: NameId,
    pub(crate) ty: Ty,
    pub(crate) optional: bool,
    pub(crate) readonly: bool,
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

        pub(crate) const INITIAL_KINDS: [TyKind; 16] = [$($form,)*];
    }
}

builtins! {
    BOTTOM => TyKind::Bottom,
    OPEN => TyKind::Open,
    DYNAMIC => TyKind::Dynamic,
    NEVER => TyKind::Never,
    VOID => TyKind::Void,
    NULL => TyKind::Null,
    BOOLEAN => TyKind::Scalar(Primitive::Boolean),
    NUMBER => TyKind::Scalar(Primitive::Number),
    INT32 => TyKind::Scalar(Primitive::Int32),
    BIGINT => TyKind::Scalar(Primitive::BigInt),
    STRING => TyKind::Scalar(Primitive::String),
    SYMBOL => TyKind::Symbol,
    TIMER => TyKind::Timer,
    BOXED_REASON => TyKind::BoxedReason,
    PENDING => TyKind::PromiseView,
    DYNAMIC_ARRAY => TyKind::Fixed(Aggregate::Array(Ty::DYNAMIC)),
}
