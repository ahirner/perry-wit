verus! {
/// The arguments before the first array spread.
pub(super) open spec fn fixed<T>(args: Seq<T>, spread: Option<usize>) -> Seq<T> { match spread { Some(i) if i < args.len() => args.take(i as int), _ => args } }

impl Actuals<'_> {
    pub(super) open spec fn prefix(self) -> Seq<Value> { fixed(self.args@, self.spread) }
}
}

verus! {
impl Actuals<'_> {
    /// A fixed input stored by a callee still names its actual in the wrapper.
    /// No later argument can change either endpoint.
    pub(super) open spec fn copied(self, receiver: Option<u32>, source: u32, dest: Value, out: Option<Flow<Value>>) -> bool {
        let args = self.prefix();
        let target = match receiver { Some(i) => args[i as int], None => dest };
        let present = source < args.len() && (receiver matches Some(i) ==> i < args.len());
        &&& out is Some <==> present
        &&& present ==> out == Some(Flow {source: args[source as int], target})
    }
}
}
