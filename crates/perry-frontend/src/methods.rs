//! Built-in method signatures and HIR call normalization.
use crate::hir_compat::Preservation;
use perry_hir::{ir::Expr, types::LocalId};
pub(crate) use perry_mir::ValueKind as Kind;
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::unsupported;

pub(crate) const URL_STRING_FIELDS: &[&str] = &[
    "href", "protocol", "pathname", "username", "password", "hash", "search", "host", "hostname",
    "port", "origin",
];

pub(crate) enum CallReceiver<'s> {
    Expression(&'s Expr),
    Local(LocalId),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Receiver {
    Value(Kind),
    Collection(crate::source::CollectionKind),
    Weak(crate::source::CollectionKind),
    Iterator,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum MethodResult {
    Signature(&'static [perry_mir::SignatureType]),
    Mapped,
    Receiver,
    Iterator(crate::collections::IteratorMethod),
    StreamReader,
    IteratorNext,
}

macro_rules! bind_arguments {
    ($args:ident, $error:ident; $variant:ident; $all:ident:rest) => { Some(Call::$variant($args)) };
    ($args:ident, $error:ident; $variant:ident; $($name:ident $(:$mode:ident)?),*) => {{
        let mut remaining = $args.iter();
        $(let $name = bind_arguments!(@next remaining, $error $($mode)?);)*
        remaining.next().is_none().then_some(Call::$variant($($name),*))
    }};
    (@next $args:ident, $error:ident optional) => { $args.next() };
    (@next $args:ident, $error:ident) => { $args.next().ok_or_else($error)? };
}

macro_rules! push_argument {
    ($all:ident, $name:ident) => {
        $all.push($name)
    };
    ($all:ident, $name:ident:optional) => {
        $all.extend($name)
    };
    ($all:ident, $name:ident:rest) => {
        $all.extend($name.iter())
    };
}

macro_rules! argument_type {
    ($name:ident) => { &'s Expr };
    ($name:ident:optional) => { Option<&'s Expr> };
    ($name:ident:rest) => { &'s [Expr] };
}

macro_rules! registry {
    (@result value (iterator_method(IteratorMethod::$method:ident));) => {
        MethodResult::Iterator(crate::collections::IteratorMethod::$method)
    };
    (@result $action:ident $recipe:tt; [$($kind:ident)?]) => {
        MethodResult::Signature(&[$(perry_mir::SignatureType::$kind)?])
    };
    (@result $action:ident $recipe:tt; $rule:ident) => { MethodResult::$rule };
    (@result intrinsic ($op:ident, $args:expr, $inputs:tt, Receiver);) => { MethodResult::Receiver };
    (@result intrinsic ($op:ident, $args:expr, $inputs:tt, Undefined);) => { MethodResult::Signature(&[]) };
    (@result intrinsic ($op:ident $(, $args:expr, $inputs:tt, Value)?);) => {
        MethodResult::Signature(perry_mir::Intrinsic::$op.result_kinds())
    };
    ($( $family:pat, $class:literal {
            $( $variant:ident $($name:literal)|+ $(-> $result:tt)? $preserve:ident $form:ident
                [$($argument:ident $(:$mode:ident)?),*] => $action:ident $recipe:tt, $requirement:literal;
            )*
        } )*
    ) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub(crate) enum Method { $($($variant,)*)* }

        impl Method {
            pub(crate) fn lookup(receiver: Receiver, name: &str) -> Option<Self> {
                match (receiver, name) {
                    $($(($family, $($name)|+) => Some(Self::$variant),)*)*
                    _ => None,
                }
            }

            pub(crate) fn intrinsic(self) -> Option<perry_mir::Intrinsic> {
                match self { $($(Self::$variant => registry!(@intrinsic $action $recipe),)*)* }
            }

            pub(crate) fn is_property(self) -> bool {
                match self { $($(Self::$variant => registry!(@property $form),)*)* }
            }

            pub(crate) fn result_rule(self) -> MethodResult {
                match self { $($(Self::$variant => registry!(@result $action $recipe; $($result)?),)*)* }
            }

            pub(crate) fn unique_result_rule(name: &str) -> Option<MethodResult> {
                let mut result = None;
                $($(if !registry!(@property $form) && matches!(name, $($name)|+) {
                    let rule = Self::$variant.result_rule();
                    if result.is_some_and(|previous| previous != rule) { return None; }
                    result = Some(rule);
                })*)*
                result
            }

            pub(crate) fn preserve_arguments(name: &str, count: usize) -> bool {
                false $($(|| (matches!(name, $($name)|+) && Preservation::$preserve.needed(count)))*)*
            }

            /// Whether the call converts its argument at `position` with ToString or passes it to
            /// dynamic code, which can call the argument's methods: a padding, a join separator,
            /// a concatenated value, a replacement, or a dynamic operand.
            pub(crate) fn boxes_argument(self, position: usize) -> bool {
                matches!(self, Self::ArrayJoin)
                    || match self { $($(Self::$variant => registry!(@boxes $action $recipe, position),)*)* }
            }
        }

        pub(crate) enum Call<'s> {
            $($($variant($(argument_type!($argument $(:$mode)?)),*),)*)*
        }

        impl<'s> Call<'s> {
            pub(crate) fn method(&self) -> Method {
                match self { $($(Self::$variant(..) => Method::$variant,)*)* }
            }

            /// The argument expressions, in source order.
            pub(crate) fn arguments(&self) -> Vec<&'s Expr> {
                let mut all = Vec::new();
                match *self {
                    $($(Self::$variant($($argument),*) => { $(push_argument!(all, $argument $(:$mode)?);)* },)*)*
                }
                all
            }

            pub(crate) fn member(receiver: Receiver, name: &str, args: Option<&'s [Expr]>) -> Result<Option<Self>> {
                Method::lookup(receiver, name).filter(|m| m.is_property() == args.is_none())
                    .map(|m| m.bind(Some(name), args.unwrap_or_default())).transpose()
            }
        }

        impl Method {
            pub(crate) fn bind<'s>(self, name: Option<&str>, args: &'s [Expr]) -> Result<Call<'s>> {
                match self {
                    $($(Self::$variant => {
                        let arity = || unsupported!("{}.{} {}", $class, name.unwrap_or([$($name),+][0]), $requirement);
                        bind_arguments!(args, arity; $variant; $($argument $(:$mode)?),*).ok_or_else(arity)
                    },)*)*
                }
            }
        }
    };
    (@intrinsic intrinsic ($name:ident $(, $args:expr, $inputs:tt, $result:ident)?)) => { Some(perry_mir::Intrinsic::$name) };
    (@intrinsic $action:ident $recipe:tt) => { None };
    (@boxes intrinsic ($op:ident, $args:expr, [$($slot:ident $(($($inner:tt)*))?),*], $result:ident), $position:ident) => {{
        let slots: &[bool] = &[$(registry!(@slot_boxes $slot)),*];
        matches!(slots.get($position), Some(true))
    }};
    (@boxes $action:ident $recipe:tt, $position:ident) => { false };
    (@slot_boxes Dynamic) => { true };
    (@slot_boxes $slot:ident) => { false };
    (@property Method) => { false };
    (@property Property) => { true };
}

mod registry;
mod statics;
pub(crate) use statics::StaticMethod;
crate::method_catalog!(registry);
impl<'s> Call<'s> {
    pub(crate) fn expression(expr: &'s Expr) -> Option<(CallReceiver<'s>, Self)> {
        match expr {
            Expr::SetAdd { set_id, value } => {
                return Some((CallReceiver::Local(*set_id), Self::SetAdd(value)));
            }
            Expr::ArrayPush {
                array_id, value, ..
            } => {
                return Some((
                    CallReceiver::Local(*array_id),
                    Self::ArrayPush(std::slice::from_ref(value.as_ref())),
                ));
            }
            _ => {}
        }
        macro_rules! match_exprs {
            (
                map_key { $($mk:ident,)* }
                set_val { $($sv:ident,)* }
                rest { $($rest:tt)* }
            ) => {
                match expr {
                    $(Expr::$mk { map, key } => (map, Self::$mk(key)),)*
                    $(Expr::$sv { set, value } => (set, Self::$sv(value)),)*
                    $($rest)*
                }
            };
        }
        let (receiver, call): (&Expr, Self) = match_exprs! {
            map_key { MapDelete, }
            set_val { SetDelete, }
            rest {
                Expr::CryptoRandomFillSync {
                    buffer,
                    offset,
                    size,
                } if matches!((&**offset, &**size), (Expr::Undefined, Expr::Undefined)) => {
                    (buffer, Self::BytesCryptoFillRandom(&[]))
                }
                Expr::UrlInstanceToString(url) | Expr::UrlInstanceToJSON(url) => {
                    (url, Self::UrlString(&[]))
                }
                Expr::UrlSearchParamsGet { params, name } => (params, Self::SearchParamsGet(name)),
                Expr::UrlSearchParamsGetAll { params, name } => (params, Self::SearchParamsGetAll(name)),
                Expr::UrlSearchParamsAppend { params, name, value } => {
                    (params, Self::SearchParamsAppend(name, value))
                }

                Expr::MapClear(source) => (source, Self::MapClear()),
                Expr::SetClear(source) => (source, Self::SetClear()),
                Expr::MapKeys(source) | Expr::ArrayKeys(source) => (source, Self::CollectionKeys()),
                Expr::MapValues(source) | Expr::SetValues(source) | Expr::ArrayValues(source) => {
                    (source, Self::CollectionValues())
                }
                Expr::MapEntries(source) | Expr::ArrayEntries(source) => {
                    (source, Self::CollectionEntries())
                }
                Expr::MapSet { map, key, value } => (map, Self::MapSet(key, value)),
                _ => return None,
            }
        };
        Some((CallReceiver::Expression(receiver), call))
    }
}
