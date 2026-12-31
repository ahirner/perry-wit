//! Runtime and standard-library functions imported by compiled code, each declared once
//! with its Wasm signature. Calls carry their result type. Each used [Helper] is
//! emitted once in the module's import section.
use crate::emit::host;
use perry_mir::Intrinsic;
use pliron::{
    builtin::types::{FP64Type, IntegerType, Signedness},
    context::Context,
    identifier::Identifier,
    r#type::TypeHandle,
};

/// Runtime ABI carriers, where `F64Bits` preserves optional-number sentinels in an `i64`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum W {
    I32,
    I64,
    F64,
    F64Bits,
    ElementKind,
}

impl W {
    pub(crate) fn mir(self, ctx: &mut Context) -> TypeHandle {
        match self {
            W::I32 | W::ElementKind => IntegerType::get(ctx, 32, Signedness::Signless).into(),
            W::I64 | W::F64Bits => IntegerType::get(ctx, 64, Signedness::Signless).into(),
            W::F64 => FP64Type::get(ctx).into(),
        }
    }
}

/// Only the catalog constructs these handles. Static callers must consume the
/// declared result shape, even when choosing between helpers at run time.
#[derive(Clone, Copy)]
pub(crate) struct Runtime<R>(Helper, R);

impl<R> Runtime<R> {
    pub(crate) fn parts(self) -> (Helper, R) {
        (self.0, self.1)
    }
}

macro_rules! runtime_functions {
    (
        inline { $($inline:tt)* }
        runtime {
            $($variant:ident = $([$($module:ident)?])? $name:ident
                $(($($param:ident),*))?
                $([$($intrinsic:ident = $mir_name:ident ($($operand:ident),*) -> ($($output:ident)?),
                    $effect:ident, $allocation:ident $(=> $contract:ident)?;)+])?
                $(-> $result:ident)?;)*
        }
    ) => {
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
        pub(crate) enum Helper {
            $($variant,)*
        }

        $(runtime_functions!(@handle $variant $(($result))? $($(($($output)?))+)?);)*

        impl Helper {
            pub(crate) fn for_intrinsic(intrinsic: Intrinsic) -> Option<Self> {
                match intrinsic {
                    $($($(Intrinsic::$intrinsic)|+ => Some(Self::$variant),)?)*
                    _ => None,
                }
            }

            pub(crate) fn name(self) -> &'static str {
                match self {
                    $(Self::$variant => runtime_functions!(@symbol $([$($module)?])? $name),)*
                }
            }

            pub(crate) fn params(self) -> &'static [W] {
                match self {
                    $(Self::$variant => runtime_functions!(@params
                        $(($($param),*))? $($(($($operand),*))+)?),)*
                }
            }

            pub(crate) fn result(self) -> Option<W> {
                match self {
                    $(Self::$variant => Runtime::$variant.result(),)*
                }
            }
        }
    };
    (@params ($($param:ident),*) $($alias:tt)*) => {
        &[$(runtime_functions!(@carrier $param)),*]
    };
    (@symbol $name:ident) => { concat!("perry_", stringify!($name)) };
    (@symbol [] $name:ident) => { stringify!($name) };
    (@symbol [$module:ident] $name:ident) => { concat!(stringify!($module), "_", stringify!($name)) };
    (@handle $variant:ident ($result:ident) $($rest:tt)*) => {
        #[allow(non_upper_case_globals)]
        impl Runtime<W> {
            pub(crate) const $variant: Self = Self(Helper::$variant, runtime_functions!(@carrier $result));
        }
    };
    (@handle $variant:ident $($rest:tt)*) => {
        #[allow(non_upper_case_globals)]
        impl Runtime<()> {
            pub(crate) const $variant: Self = Self(Helper::$variant, ());
        }
    };
    (@carrier ElementKind) => { W::ElementKind };
    (@carrier I64) => { W::I64 };
    (@carrier F64) => { W::F64 };
    (@carrier F64Bits) => { W::F64Bits };
    (@carrier Number) => { W::F64 };
    (@carrier OptNumber) => { W::F64 };
    (@carrier $other:ident) => { W::I32 };
}

perry_mir::intrinsic_catalog!(runtime_functions);

impl Runtime<W> {
    fn result(self) -> Option<W> {
        Some(self.1)
    }
}

impl Runtime<()> {
    fn result(self) -> Option<W> {
        None
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ThrownNumber {
    #[default]
    None,
    Integer,
    Any,
}

impl Helper {
    /// The symbol of the import in the compiled module.
    pub(crate) fn symbol(self) -> Identifier {
        let name = self.name();
        host::symbol(
            pliron::ident!("rt_"),
            name.strip_prefix("perry_").unwrap_or(name),
        )
    }

    pub(crate) fn export(
        self,
        bigints: bool,
        scalars: Option<(ThrownNumber, bool)>,
    ) -> &'static str {
        match (self, scalars) {
            (Self::StdJsonNumberCall, _) if !bigints => Self::StdJsonToNumber.name(),
            (Self::StdExceptionDisplayPlain, Some(scalars)) => match scalars {
                (ThrownNumber::Any, true) => "std_exception_display_numeric",
                (_, true) => "std_exception_display_bigint",
                (ThrownNumber::Any, false) => "number_exception_display",
                (ThrownNumber::Integer, false) => "integer_exception_display",
                (ThrownNumber::None, false) => "perry_exception_display_plain",
            },
            _ => self.name(),
        }
    }

    /// MIR parameter and result types of the import.
    pub(crate) fn signature(self, ctx: &mut Context) -> (Vec<TypeHandle>, Vec<TypeHandle>) {
        let params = self.params().iter().map(|w| w.mir(ctx)).collect();
        let results = self.result().map(|w| w.mir(ctx)).into_iter().collect();
        (params, results)
    }
}
