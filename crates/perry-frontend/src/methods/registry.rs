/// Built-in methods, one row each: variant, source names, optional result rule, HIR name preservation,
/// member form, arguments, lowering recipe and arity requirement. `perry-frontend` derives `Method`
/// and `Call` from the signature columns; the MIR builder derives `Call::lower` from the recipes,
/// which name its `FunctionBuilder` operations. Intrinsics supply their own result unless overridden.
#[macro_export]
macro_rules! method_catalog {
    ($consumer:ident) => {
        $consumer! {
            Receiver::Value(Kind::Bytes), "Bytes" {
                BytesCryptoFillRandom "$$cryptoFillRandom" -> Receiver Upstream Method [args:rest] => intrinsic(BytesFillRandom, args, [], Value), "accepts method arguments";
            }
        }
    };
}
