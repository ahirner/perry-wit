//! MIR value families, builtin names, and reference representations.
use super::{ArrayType, PromiseType, RecordType, ResourceType, ValueUnionType, VariantType};
use perry_abi::builtin::Home;
use pliron::{
    builtin::types::{FP64Type, IntegerType},
    context::Context,
    derive::pliron_type,
    r#type::TypeHandle,
};

macro_rules! value_types {
    (
        opaque { $($(#[$doc:meta])* $variant:ident $($label:literal)? => $ty:ident($name:literal, [$($home:ident),*]) $(=> $descriptor:ident)?;)* }
        internal { $($(#[$internal_doc:meta])* $internal:ident => $internal_name:literal;)* }
        structural { $($family:ident $description:literal => $structure:ident;)* }
    ) => {
        $(
            $(#[$doc])*
            #[pliron_type(name = $name, generate_get = true, format, verifier = "succ")]
            #[derive(Hash, PartialEq, Eq, Debug)]
            pub struct $ty;
        )*
        $(
            $(#[$internal_doc])*
            #[pliron_type(name = $internal_name, generate_get = true, format, verifier = "succ")]
            #[derive(Hash, PartialEq, Eq, Debug)]
            pub struct $internal;
        )*

        impl ValueKind {
            pub fn of(ctx: &Context, ty: TypeHandle) -> Option<Self> {
                let ty = ty.deref(ctx);
                if ty.is::<FP64Type>() { return Some(Self::Number); }
                if let Some(integer) = ty.downcast_ref::<IntegerType>() {
                    return match integer.width() {
                        1 => Some(Self::Boolean),
                        64 => Some(Self::BigInt),
                        _ => None,
                    };
                }
                if ty.downcast_ref::<RecordType>().is_some_and(|r| r.kind() == crate::RecordKind::Callable) {
                    return Some(Self::Callable);
                }
                $(if ty.is::<$ty>() { return Some(Self::$variant); })*
                $(if ty.is::<$structure>() { return Some(Self::$family); })*
                None
            }

            pub const fn label(self) -> &'static str {
                match self {
                    Self::Number => "number",
                    Self::Boolean => "boolean",
                    Self::Callable => "function",
                    $(Self::$variant => value_types!(@label [$($label)?] [$($home),*]),)*
                    $(Self::$family => $description,)*
                }
            }

            pub fn builtin(name: &str) -> Option<Self> {
                Self::of_home(*Home::prototype(name).first()?)
            }

            /// The prototype of the one built-in class whose instances have this kind.
            pub const fn home(self) -> Option<Home> {
                match self {
                    $(Self::$variant => value_types!(@home [$($home),*]),)*
                    _ => None,
                }
            }

            /// The kind of the instances that inherit from `home`.
            pub fn of_home(home: Home) -> Option<Self> {
                match home {
                    $($(Home::$home => Some(Self::$variant),)*)*
                    home if home.wraps_primitive() => Some(Self::Json),
                    _ => None,
                }
            }
        }

        pub(crate) fn opaque_descriptor(ctx: &Context, ty: TypeHandle) -> Option<u32> {
            use perry_abi::layout::descriptor;
            let ty = ty.deref(ctx);
            $(if ty.is::<$ty>() { return Some(value_types!(@descriptor [$($descriptor)?] [$($home),*])); })*
            None
        }

        /// Whether a MIR value has an opaque or structural reference representation.
        pub fn is_reference_type(ctx: &Context, ty: TypeHandle) -> bool {
            let ty = ty.deref(ctx);
            $(ty.is::<$ty>() ||)* $(ty.is::<$structure>() ||)* false
        }

        pub fn native_value_type(ctx: &Context, home: Home) -> Option<TypeHandle> {
            match ValueKind::of_home(home)? {
                $(ValueKind::$variant => Some($ty::get(ctx).into()),)*
                _ => None,
            }
        }
    };
    (@label [$label:literal] [$($home:ident),*]) => { $label };
    (@label [] [$home:ident]) => { Home::$home.name() };
    (@home [$home:ident]) => { Some(Home::$home) };
    (@home [$($home:ident),*]) => { None };
    (@descriptor [$kind:ident] [$($home:ident),*]) => { descriptor::$kind };
    (@descriptor [] [$home:ident]) => { Home::$home.descriptor() };
}

mod catalog;
pub use catalog::ValueKind;
catalog::catalog!(value_types);
