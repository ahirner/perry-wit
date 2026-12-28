use super::{
    CasesId, ClassInstId, InstanceId, LocId, NameId, PropertiesId, TemplateId, Ty, TypeListId,
};
use crate::{shapes::TypeName, source::ClassId};
use perry_mir::RegexShape;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum Receiver<T = Ty> {
    Class(ClassInstId),
    Object(T),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum CaptureOwner {
    None,
    Instance(InstanceId),
    Template(TemplateId, Option<Receiver>),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) struct FuncIdentity {
    pub(crate) template: TemplateId,
    pub(crate) capture_owner: CaptureOwner,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum CellKind {
    Array,
    LocalArray,
    Promise,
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
