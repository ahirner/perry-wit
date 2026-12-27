//! Operation declarations, constructors and verification from one schema.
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
        op_schema!(@definition
            [$(#[$meta])* $vis struct $op;]
            [name = $name, format = $format, attributes = ($($key: $key_ty,)* $($($optional)*)?),]
            [$($($interface,)*)?] [$($operands)*]; $($constructors)*
        );
        impl $op {
            $(op_schema!(@accessor $attr, $get $(: $attr_ty)?);)*
            fn result_contract($ctx: &Context, $($input: $input_ty),*) -> op_schema!(@type $mode, $ty) {
                let _ = $ctx;
                $result
            }
            op_schema!(@construct $ctx, $mode, [$($operands)*],
                [$(attribute($set) = $value;)*]; $($constructors)*
            );
        }
        op_schema!(@verifier $op, this_op, $ctx $($(, $tables => $callee_attr)?)?, {
                pliron::op::Op::verify_interfaces(this_op, $ctx)?;
                op_schema!(@bind this_op, $ctx, [$($operands)*]);
                $(#[allow(unused_variables)]
                let Some($attr) = this_op.$get($ctx) else {
                    return pliron::verify_err!(this_op.loc($ctx), "{} lacks {}", $name, stringify!($key));
                };)*
                $(let $this = this_op; $($prepare)*)?
                $($required;)*
                let expected = op_schema!(@infer $mode, Self::result_contract($ctx, $($input),*));
                if !$crate::signatures::OutputContract::accepts(
                    expected, $ctx, &this_op.get_operation().deref($ctx)
                ) {
                    pliron::verify_err!(this_op.loc($ctx), "{} {}", $name, op_schema!(@mismatch $($error)?))?;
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
        op_schema! {
            $(#[$meta])* $vis $op($($arg),*) -> $mode; name = $name; format = $format;
            $(interfaces = $interfaces;)? $(attributes = $attributes;)?
            constructors { pub new($($arg: Value),*) => empty(); }
            result($ctx): () = (); $($rest)*
        }
    };
    ($(#[$meta:meta])* $vis:vis $op:ident($($arg:ident),*) -> $mode:ident; name = $name:literal; format = $format:literal;
        $(interfaces = $interfaces:tt;)? $(attributes = $attributes:tt;)? result($ctx:ident $(, $input:ident : $input_ty:ty)*) : $($rest:tt)*
    ) => {
        op_schema! {
            $(#[$meta])* $vis $op($($arg),*) -> $mode; name = $name; format = $format;
            $(interfaces = $interfaces;)? $(attributes = $attributes;)?
            constructors { pub new($($arg: Value),*) => infer($($input),*); }
            result($ctx $(, $input: $input_ty)*) : $($rest)*
        }
    };
    ($(#[$meta:meta])* $vis:vis $op:ident($($operands:tt)*) -> $mode:ident; name = $name:literal; $next:ident $($rest:tt)*) => {
        op_schema! {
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
        op_schema!(@outputs $policy, $item $metadata $interfaces $operands);
    };
    (@outputs empty, $item:tt $metadata:tt [$($interfaces:tt)*] $operands:tt) => {
        op_schema!(@inputs $operands $item $metadata
            [pliron::builtin::op_interfaces::NResultsInterface<0>, $($interfaces)*]);
    };
    (@outputs results, $item:tt $metadata:tt $interfaces:tt $operands:tt) => {
        op_schema!(@inputs $operands $item $metadata $interfaces);
    };
    (@outputs $single:ident, $item:tt $metadata:tt [$($interfaces:tt)*] $operands:tt) => {
        op_schema!(@inputs $operands $item $metadata
            [pliron::builtin::op_interfaces::OneResultInterface, $($interfaces)*]);
    };
    (@inputs [..$values:ident] $item:tt $metadata:tt $interfaces:tt) => {
        op_schema!(@emit $item $metadata $interfaces);
    };
    (@inputs [$arg:ident] $item:tt $metadata:tt [$($interfaces:tt)*]) => {
        op_schema!(@emit $item $metadata
            [pliron::builtin::op_interfaces::OneOpdInterface, $($interfaces)*]);
    };
    (@inputs [$($arg:ident),*] $item:tt $metadata:tt [$($interfaces:tt)*]) => {
        op_schema!(@emit $item $metadata
            [pliron::builtin::op_interfaces::NOpdsInterface<{op_schema!(@count $($arg),*)}>, $($interfaces)*]);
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
        $vis fn $name($ctx: &mut Context, $($param: $param_ty),*) -> op_schema!(@type $mode $(, $constructor_mode)?, Self) {
            let types = op_schema!(@results $ctx, $mode, $policy($($value),*));
            let op = Operation::new_op::<Self>(
                $ctx, types, op_schema!(@operands [$($operands)*] $(, $values)?), vec![], 0
            );
            op_schema!(@initialize $ctx, op; $($init)*);
            op_schema!(@wrap $mode $(, $constructor_mode)?, op)
        }
        op_schema!(@construct $ctx, $mode, [$($operands)*], [$($init)*]; $($rest)*);
    };
    (@construct $ctx:ident, $mode:ident, [$($operands:tt)*], [$($init:tt)*];) => {};
    (@operands [$($operands:tt)*], $values:expr) => { $values };
    (@operands [$($arg:ident),*]) => { vec![$($arg),*] };
    (@bind $op:ident, $ctx:ident, [..$values:ident]) => {
        let operation = $op.get_operation().deref($ctx);
        let $values = &*operation;
    };
    (@bind $op:ident, $ctx:ident, [$($arg:ident),*]) => {
        op_schema!(@values $op, $ctx, 0; $($arg),*);
    };
    (@values $op:ident, $ctx:ident, $index:expr; $arg:ident $(, $rest:ident)*) => {
        let $arg = $op.get_operation().deref($ctx).get_operand($index);
        op_schema!(@values $op, $ctx, $index + 1; $($rest),*);
    };
    (@values $op:ident, $ctx:ident, $index:expr;) => {};
    (@initialize $ctx:ident, $op:ident; attribute($set:ident) = $value:expr; $($rest:tt)*) => {
        $op.$set($ctx, $value);
        op_schema!(@initialize $ctx, $op; $($rest)*);
    };
    (@initialize $ctx:ident, $op:ident;) => {};
    (@results $ctx:ident, $mode:ident, infer($($input:expr),*)) => {
        vec![$crate::signatures::ResultType::get(
            op_schema!(@infer $mode, Self::result_contract($ctx, $($input),*)), $ctx
        )]
    };
    (@results $ctx:ident, $mode:ident, results($types:expr)) => { $types };
    (@results $ctx:ident, $mode:ident, explicit($ty:expr)) => { vec![$ty] };
    (@results $ctx:ident, $mode:ident, empty()) => { vec![] };
    (@mismatch) => { "result type does not match its operands" };
    (@mismatch $error:expr) => { $error };
    (@type $default:ident, $mode:ident, $ty:ty) => { op_schema!(@type $mode, $ty) };
    (@wrap $default:ident, $mode:ident, $value:expr) => { op_schema!(@wrap $mode, $value) };
    (@type fallible, $ty:ty) => { Result<$ty> };
    (@type infallible, $ty:ty) => { $ty };
    (@infer fallible, $value:expr) => { $value? };
    (@infer infallible, $value:expr) => { $value };
    (@wrap fallible, $value:expr) => { Ok($value) };
    (@wrap infallible, $value:expr) => { $value };
}

pub(super) use op_schema;
