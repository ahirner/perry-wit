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


verus! {
impl Actuals<'_> {
    pub(super) open spec fn object(self, p:Place, id:OriginId) -> bool {
        let name = Provenance::Known(Members::One(id));
        match p {
            Place::Local(i) => i < self.prefix().len() && self.prefix()[i as int].origin == name,
            Place::Receiver => self.receiver == name,
            _ => false,
        }
    }

    pub(super) open spec fn copies(self, effect: Flow<Place>, out: Option<Flow<OriginId>>) -> bool {
        &&& out matches Some(e) ==> self.object(effect.source,e.source) && self.object(effect.target,e.target)
        &&& forall |s:OriginId,t:OriginId| out == Some(Flow {source:s,target:t}) <==>
             #[trigger] self.object(effect.source,s) && #[trigger] self.object(effect.target,t)
    }
}
}
