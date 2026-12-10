//! MIR lowering of the frontend method catalog.
use super::*;

mod intrinsic;
use intrinsic::{
    Argument::{Dynamic, Missing},
    IntrinsicCall, Return,
};

pub(super) use crate::methods::{Call, CallReceiver, Receiver};

impl Shapes<'_> {
    pub(super) fn method_receiver(&self, ctx: &Context, value: Value) -> Result<Receiver> {
        let ty = present_type(ctx, value.get_type(ctx));
        Ok(match self.collection(ctx, ty) {
            Some(layout) if TypeHandle::from(layout.boxed) == ty => {
                Receiver::Collection(layout.view.source())
            }
            _ => Receiver::Value(kind(ctx, value)?),
        })
    }
}
/// Implements `Call::lower` from the lowering column of `crate::method_catalog`.
/// Every catalog row carries a recipe, so each `Call` variant has exactly one arm.
macro_rules! lower_calls {
    ($( $family:pat, $class:literal {
        $( $variant:ident $($name:literal)|+ $(-> $result:tt)? $preserve:ident $form:ident $(callback($callback:ident))?
            [$($argument:ident $(:$mode:ident)?),*] => $action:ident $recipe:tt, $requirement:literal;
        )*
    } )*) => {
        impl<'s> Call<'s> {
            pub(super) fn lower(
                self, b: &mut FunctionBuilder<'s, '_>, ctx: &mut Context, receiver: Value, _byte_offset: Option<u32>,
            ) -> Result<Option<Value>> {
                match self { $($(
                    Call::$variant($($argument),*) => lower_calls!(@invoke (b, ctx, receiver, _byte_offset) $action $recipe),
                )*)* }
            }
        }
    };
    (@invoke ($b:ident, $ctx:ident, $receiver:ident, $offset:ident) value ($method:ident($($arg:expr),*))) => {
        $b.$method($ctx, $receiver $(, $arg)*).map(Some)
    };
    (@invoke ($b:ident, $ctx:ident, $receiver:ident, $offset:ident) located ($method:ident($arg:expr))) => {
        $b.$method($ctx, $receiver, $arg, $offset).map(Some)
    };
    (@invoke ($b:ident, $ctx:ident, $receiver:ident, $offset:ident) optional ($method:ident($($arg:expr),*))) => {
        $b.$method($ctx, $receiver $(, $arg)*)
    };
    (@invoke ($b:ident, $ctx:ident, $receiver:ident, $offset:ident) intrinsic ($intrinsic:ident)) => {
        {
            let span = $offset.and_then(|offset| $b.shapes.locations.member_span(offset));
            let op = $b.emit_intrinsic($ctx, Intrinsic::$intrinsic, vec![$receiver], span);
            Ok(op.get_operation().deref($ctx).results().next())
        }
    };
    (@invoke ($b:ident, $ctx:ident, $receiver:ident, $offset:ident)
        intrinsic ($intrinsic:ident, $args:expr, [$($argument:expr),*], $result:ident)) => {
        IntrinsicCall { intrinsic: Intrinsic::$intrinsic, arguments: &[$($argument),*], result: Return::$result }
            .lower($b, $ctx, $receiver, $args)
    };
    (@invoke ($b:ident, $ctx:ident, $receiver:ident, $offset:ident) receiver ($args:expr)) => {{
        for arg in $args {
            $b.expression($ctx, arg)?;
        }
        Ok(Some($receiver))
    }};
}

crate::method_catalog!(lower_calls);
