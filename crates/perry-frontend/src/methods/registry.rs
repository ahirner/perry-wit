/// Built-in methods, one row each: variant, source names, optional result rule, HIR name preservation,
/// member form, arguments, lowering recipe and arity requirement. `perry-frontend` derives `Method`
/// and `Call` from the signature columns; the MIR builder derives `Call::lower` from the recipes,
/// which name its `FunctionBuilder` operations. Intrinsics supply their own result unless overridden.
#[macro_export]
macro_rules! method_catalog {
    ($consumer:ident) => {
        $consumer! {
            Receiver::Weak(_), "weak collection" {
                WeakHas "has" Always Method [args:rest] => intrinsic(WeakHas, args, [Dynamic], Value), "accepts a key";
                WeakDelete "delete" Always Method [args:rest] => intrinsic(WeakDelete, args, [Dynamic], Value), "accepts a key";
            }
            Receiver::Weak($crate::source::CollectionKind::Map), "WeakMap" {
                WeakGet "get" Always Method [args:rest] => intrinsic(WeakGet, args, [Dynamic], Value), "accepts a key";
                WeakSet "set" Always Method [args:rest] => intrinsic(WeakSet, args, [Dynamic, Dynamic], Receiver), "accepts a key and value";
            }
            Receiver::Weak($crate::source::CollectionKind::Set), "WeakSet" {
                WeakAdd "add" Always Method [args:rest] => intrinsic(WeakSet, args, [Dynamic, Missing], Receiver), "accepts a key";
            }
            Receiver::Value(Kind::Array), "array" {
                ArrayPush "push" -> [Number] Always Method [args:rest] => value(push_values(args)), "accepts values";
                ArrayJoin "join" -> [String] Always Method [separator:optional] => value(array_join(separator)), "accepts at most one separator";
                ArrayToString "toString" -> [String] Always Method [] => value(array_join(None)), "takes no arguments";
            }
            Receiver::Value(Kind::Bytes), "Bytes" {
                BytesCryptoFillRandom "$$cryptoFillRandom" -> Receiver Upstream Method [args:rest] => intrinsic(BytesFillRandom, args, [], Value), "accepts method arguments";
            }
        }
    };
}
