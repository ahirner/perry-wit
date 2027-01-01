//! Operation declarations, constructors and verification from one schema.
use pliron::{
    context::Context,
    operation::Operation,
    r#type::{TypeHandle, Typed},
};

pub trait ResultType: Copy {
    fn get(self, ctx: &Context) -> TypeHandle;
    fn matches(self, ctx: &Context, ty: TypeHandle) -> bool;
}

impl ResultType for TypeHandle {
    fn get(self, _: &Context) -> TypeHandle {
        self
    }

    fn matches(self, _: &Context, ty: TypeHandle) -> bool {
        self == ty
    }
}

pub trait TypePattern: Copy {
    fn accepts_type(self, ctx: &Context, ty: TypeHandle) -> bool;
}

impl<T: ResultType> TypePattern for T {
    fn accepts_type(self, ctx: &Context, ty: TypeHandle) -> bool {
        self.matches(ctx, ty)
    }
}

fn types_match<T: TypePattern>(
    ctx: &Context,
    expected: impl ExactSizeIterator<Item = T>,
    actual: impl ExactSizeIterator<Item = TypeHandle>,
) -> bool {
    expected.len() == actual.len() && (expected.zip(actual)).all(|(e, a)| e.accepts_type(ctx, a))
}

pub(crate) fn operand_types<'a>(
    ctx: &'a Context,
    op: &'a Operation,
) -> impl ExactSizeIterator<Item = TypeHandle> + 'a {
    (0..op.get_num_operands()).map(|i| op.get_operand(i).get_type(ctx))
}

pub fn result_types<'a>(
    ctx: &'a Context,
    op: &'a Operation,
) -> impl ExactSizeIterator<Item = TypeHandle> + 'a {
    (0..op.get_num_results()).map(|i| op.get_result(i).get_type(ctx))
}

pub struct Signature<I, O> {
    pub inputs: I,
    pub outputs: O,
}
impl<I, O> OutputContract for Signature<I, O>
where
    I: IntoIterator<Item: TypePattern, IntoIter: ExactSizeIterator>,
    O: IntoIterator<Item: TypePattern, IntoIter: ExactSizeIterator>,
{
    fn accepts(self, ctx: &Context, op: &Operation) -> bool {
        types_match(ctx, self.inputs.into_iter(), operand_types(ctx, op))
            && types_match(ctx, self.outputs.into_iter(), result_types(ctx, op))
    }
}

pub trait OutputContract {
    fn accepts(self, ctx: &Context, op: &Operation) -> bool;
}

impl<T: ResultType> OutputContract for T {
    fn accepts(self, ctx: &Context, op: &Operation) -> bool {
        op.get_num_results() == 1 && self.matches(ctx, op.get_result(0).get_type(ctx))
    }
}

impl OutputContract for () {
    fn accepts(self, _: &Context, op: &Operation) -> bool {
        op.get_num_results() == 0
    }
}

pub struct Accepts<F>(pub F);
impl<F: FnOnce(&Context, TypeHandle) -> bool> OutputContract for Accepts<F> {
    fn accepts(self, ctx: &Context, op: &Operation) -> bool {
        op.get_num_results() == 1 && self.0(ctx, op.get_result(0).get_type(ctx))
    }
}

#[macro_export]
macro_rules! op_schema {
    (
        $(#[$meta:meta])* $vis:vis $op:ident($($operands:tt)*) -> $mode:ident;
        name = $name:literal;
        format = $format:literal;
        $(interfaces = [$($interface:path),* $(,)?];)?
        $(attributes = ($($optional:tt)*);)?
        constructors { $($constructors:tt)* }
        $(attribute($attr:ident $(: $attr_ty:ty)?, $key:ident: $key_ty:ty, $get:ident, $set:ident) = $value:expr;)*
        $(prepare($this:ident $(, $tables:ident => $callee_attr:ident)?) { $($prepare:tt)* })?
        result($ctx:ident $(, $input:ident : $input_ty:ty)*) : $ty:ty = $result:expr;
        $(error = $error:expr;)?
        $(require $required:expr;)*
        $(check $condition:expr => $violation:expr;)*
    ) => {
        $crate::op_schema!(@definition
            [$(#[$meta])* $vis struct $op;]
            [name = $name, format = $format, attributes = ($($key: $key_ty,)* $($($optional)*)?),]
            [$($($interface,)*)?] [$($operands)*]; $($constructors)*
        );
        impl $op {
            $($crate::op_schema!(@accessor $attr, $get $(: $attr_ty)?);)*
            fn result_contract($ctx: &Context, $($input: $input_ty),*) -> $crate::op_schema!(@type $mode, $ty) {
                let _ = $ctx;
                $result
            }
            $crate::op_schema!(@construct $ctx, $mode, [$($operands)*],
                [$(attribute($set) = $value;)*]; $($constructors)*
            );
        }
        $crate::op_schema!(@verifier $op, this_op, $ctx $($(, $tables => $callee_attr)?)?, {
                pliron::op::Op::verify_interfaces(this_op, $ctx)?;
                $crate::op_schema!(@bind this_op, $ctx, [$($operands)*]);
                $(#[allow(unused_variables)]
                let Some($attr) = this_op.$get($ctx) else {
                    return pliron::verify_err!(this_op.loc($ctx), "{} lacks {}", $name, stringify!($key));
                };)*
                $(let $this = this_op; $($prepare)*)?
                $($required;)*
                let expected = $crate::op_schema!(@infer $mode, Self::result_contract($ctx, $($input),*));
                if !$crate::schema::OutputContract::accepts(
                    expected, $ctx, &this_op.get_operation().deref($ctx)
                ) {
                    pliron::verify_err!(this_op.loc($ctx), "{} {}", $name, $crate::op_schema!(@mismatch $($error)?))?;
                }
                $(if !$condition {
                    pliron::verify_err!(this_op.loc($ctx), "{} {}", $name, $violation)?;
                })*
                Ok(())
        });
    };
    ($(#[$meta:meta])* $vis:vis $op:ident($($arg:ident),*) -> $mode:ident; name = $name:literal; format = $format:literal;
        $(interfaces = $interfaces:tt;)? $(attributes = $attributes:tt;)? result($ctx:ident): () = (); $($rest:tt)*
    ) => {
        $crate::op_schema! {
            $(#[$meta])* $vis $op($($arg),*) -> $mode; name = $name; format = $format;
            $(interfaces = $interfaces;)? $(attributes = $attributes;)?
            constructors { pub new($($arg: Value),*) => empty(); }
            result($ctx): () = (); $($rest)*
        }
    };
    ($(#[$meta:meta])* $vis:vis $op:ident($($arg:ident),*) -> $mode:ident; name = $name:literal; format = $format:literal;
        $(interfaces = $interfaces:tt;)? $(attributes = $attributes:tt;)? result($ctx:ident $(, $input:ident : $input_ty:ty)*) : $($rest:tt)*
    ) => {
        $crate::op_schema! {
            $(#[$meta])* $vis $op($($arg),*) -> $mode; name = $name; format = $format;
            $(interfaces = $interfaces;)? $(attributes = $attributes;)?
            constructors { pub new($($arg: Value),*) => infer($($input),*); }
            result($ctx $(, $input: $input_ty)*) : $($rest)*
        }
    };
    ($(#[$meta:meta])* $vis:vis $op:ident($($operands:tt)*) -> $mode:ident; name = $name:literal; $next:ident $($rest:tt)*) => {
        $crate::op_schema! {
            $(#[$meta])* $vis $op($($operands)*) -> $mode; name = $name; format = "$0 ` : ` type($0)"; $next $($rest)*
        }
    };
    (@verifier $op:ident, $this:ident, $ctx:ident, $body:block) => {
        impl Verify for $op {
            fn verify(&self, $ctx: &Context) -> Result<()> { let $this = self; $body }
        }
    };
    (@verifier $op:ident, $this:ident, $ctx:ident, $tables:ident => $callee_attr:ident, $body:block) => {
        impl Verify for $op {
            fn verify(&self, _: &Context) -> Result<()> { Ok(()) }
        }
        #[pliron::derive::op_interface_impl]
        impl pliron::builtin::op_interfaces::SymbolUserOpInterface for $op {
            fn used_symbols(&self, ctx: &Context) -> Vec<Identifier> {
                self.$callee_attr(ctx).map(|attr| attr.as_ref().clone()).into_iter().collect()
            }
            fn verify_symbol_uses(&self, $ctx: &Context, $tables: &mut pliron::symbol_table::SymbolTableCollection) -> Result<()> {
                let $this = self; $body
            }
        }
    };
    (@accessor $attr:ident, $get:ident : $attr_ty:ty) => {
        pub fn $attr(&self, ctx: &Context) -> $attr_ty {
            self.$get(ctx).expect(stringify!($attr)).clone().into()
        }
    };
    (@accessor $attr:ident, $get:ident) => {};
    // Constructor result policies determine cardinality; operand names determine arity.
    (@definition $item:tt $metadata:tt $interfaces:tt $operands:tt;
        $(#[$meta:meta])* $vis:vis $name:ident($($param:tt)*) $(operands($values:expr))?
        $(-> $mode:ident)? => $policy:ident($($value:tt)*); $($rest:tt)*
    ) => {
        $crate::op_schema!(@outputs $policy, $item $metadata $interfaces $operands);
    };
    (@outputs empty, $item:tt $metadata:tt [$($interfaces:tt)*] $operands:tt) => {
        $crate::op_schema!(@inputs $operands $item $metadata
            [pliron::builtin::op_interfaces::NResultsInterface<0>, $($interfaces)*]);
    };
    (@outputs results, $item:tt $metadata:tt $interfaces:tt $operands:tt) => {
        $crate::op_schema!(@inputs $operands $item $metadata $interfaces);
    };
    (@outputs $single:ident, $item:tt $metadata:tt [$($interfaces:tt)*] $operands:tt) => {
        $crate::op_schema!(@inputs $operands $item $metadata
            [pliron::builtin::op_interfaces::OneResultInterface, $($interfaces)*]);
    };
    (@inputs [..$values:ident] $item:tt $metadata:tt $interfaces:tt) => {
        $crate::op_schema!(@emit $item $metadata $interfaces);
    };
    (@inputs [$arg:ident] $item:tt $metadata:tt [$($interfaces:tt)*]) => {
        $crate::op_schema!(@emit $item $metadata
            [pliron::builtin::op_interfaces::OneOpdInterface, $($interfaces)*]);
    };
    (@inputs [$($arg:ident),*] $item:tt $metadata:tt [$($interfaces:tt)*]) => {
        $crate::op_schema!(@emit $item $metadata
            [pliron::builtin::op_interfaces::NOpdsInterface<{$crate::op_schema!(@count $($arg),*)}>, $($interfaces)*]);
    };
    (@emit [$(#[$meta:meta])* $vis:vis struct $op:ident;] [$($metadata:tt)*] [$($interfaces:tt)*]) => {
        $(#[$meta])*
        #[allow(rustdoc::private_intra_doc_links, reason = "pliron documents its generated hidden attribute keys")]
        #[pliron::derive::pliron_op($($metadata)* interfaces = [$($interfaces)*])]
        $vis struct $op;
    };
    (@count $($arg:ident),*) => { <[&str]>::len(&[$(stringify!($arg)),*]) };
    (@construct $ctx:ident, $mode:ident, [$($operands:tt)*], [$($init:tt)*];
        $(#[$meta:meta])* $vis:vis $name:ident($($param:ident : $param_ty:ty),*) $(operands($values:expr))? $(-> $constructor_mode:ident)? => $policy:ident($($value:expr),*); $($rest:tt)*
    ) => {
        $(#[$meta])*
        $vis fn $name($ctx: &mut Context, $($param: $param_ty),*) -> $crate::op_schema!(@type $mode $(, $constructor_mode)?, Self) {
            let types = $crate::op_schema!(@results $ctx, $mode, $policy($($value),*));
            let op = Operation::new_op::<Self>(
                $ctx, types, $crate::op_schema!(@operands [$($operands)*] $(, $values)?), vec![], 0
            );
            $crate::op_schema!(@initialize $ctx, op; $($init)*);
            $crate::op_schema!(@wrap $mode $(, $constructor_mode)?, op)
        }
        $crate::op_schema!(@construct $ctx, $mode, [$($operands)*], [$($init)*]; $($rest)*);
    };
    (@construct $ctx:ident, $mode:ident, [$($operands:tt)*], [$($init:tt)*];) => {};
    (@operands [$($operands:tt)*], $values:expr) => { $values };
    (@operands [$($arg:ident),*]) => { vec![$($arg),*] };
    (@bind $op:ident, $ctx:ident, [..$values:ident]) => {
        let operation = $op.get_operation().deref($ctx);
        let $values = &*operation;
    };
    (@bind $op:ident, $ctx:ident, [$($arg:ident),*]) => {
        $crate::op_schema!(@values $op, $ctx, 0; $($arg),*);
    };
    (@values $op:ident, $ctx:ident, $index:expr; $arg:ident $(, $rest:ident)*) => {
        let $arg = $op.get_operation().deref($ctx).get_operand($index);
        $crate::op_schema!(@values $op, $ctx, $index + 1; $($rest),*);
    };
    (@values $op:ident, $ctx:ident, $index:expr;) => {};
    (@initialize $ctx:ident, $op:ident; attribute($set:ident) = $value:expr; $($rest:tt)*) => {
        $op.$set($ctx, $value);
        $crate::op_schema!(@initialize $ctx, $op; $($rest)*);
    };
    (@initialize $ctx:ident, $op:ident;) => {};
    (@results $ctx:ident, $mode:ident, infer($($input:expr),*)) => {
        vec![$crate::schema::ResultType::get(
            $crate::op_schema!(@infer $mode, Self::result_contract($ctx, $($input),*)), $ctx
        )]
    };
    (@results $ctx:ident, $mode:ident, results($types:expr)) => { $types };
    (@results $ctx:ident, $mode:ident, explicit($ty:expr)) => { vec![$ty] };
    (@results $ctx:ident, $mode:ident, empty()) => { vec![] };
    (@mismatch) => { "result type does not match its operands" };
    (@mismatch $error:expr) => { $error };
    (@type $default:ident, $mode:ident, $ty:ty) => { $crate::op_schema!(@type $mode, $ty) };
    (@wrap $default:ident, $mode:ident, $value:expr) => { $crate::op_schema!(@wrap $mode, $value) };
    (@type fallible, $ty:ty) => { Result<$ty> };
    (@type infallible, $ty:ty) => { $ty };
    (@infer fallible, $value:expr) => { $value? };
    (@infer infallible, $value:expr) => { $value };
    (@wrap fallible, $value:expr) => { Ok($value) };
    (@wrap infallible, $value:expr) => { $value };
}
