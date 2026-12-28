verus! {
impl Destination {
    pub(super) open spec fn receiver(self) -> Option<u32> {
        match self { Destination::Member(i) => Some(i), _ => None }
    }
}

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
    pub(super) open spec fn object(self, p:Place) -> Option<OriginId> {
        let v = match p {
            Place::Local(i) if i < self.prefix().len() => self.prefix()[i as int].origin,
            Place::Receiver => self.receiver,
            _ => Provenance::Pending,
        };
        match v { Provenance::Known(Members::One(id)) => Some(id), _ => None }
    }

    pub(super) open spec fn objects(self, effect: Flow<Place>) -> Option<Flow<OriginId>> {
        match (self.object(effect.source),self.object(effect.target)) {
            (Some(source),Some(target)) => Some(Flow {source,target}),
            _ => None,
        }
    }
}

impl Origin {
    pub(super) open spec fn base(self) -> Option<OriginId> {
        match self {
            Origin::Load(_,Selector::Member(Part::Data,Property::Element),Members::One(b)) => Some(b),
            _ => None,
        }
    }

    pub(super) open spec fn address(self) -> Option<(InstanceId,Place)> {
        match self {
            Origin::Input(c, Port::Receiver) => Some((c,Place::Receiver)),
            Origin::Input(c, Port::Parameter(i)) => Some((c,Place::Local(i as usize))),
            _ => None,
        }
    }
}

impl Actuals<'_> {
    pub(super) open spec fn instantiated(self, w:Flow<Origin>) -> Option<Flow<OriginId>> {
        match (w.source.address(), w.target.address()) {
            (Some((a,source)),Some((b,target))) if a == b => self.objects(Flow {source,target}),
            _ => None,
        }
    }
}
}

verus! {
spec fn coherent(reads:Seq<Origin>,n:int,out:Option<OriginId>) -> bool {
    &&& out is Some <==> n > 0
    &&& n > 0 ==> reads[0].base() == out
    &&& forall |i:int| 0 <= i < n ==> (#[trigger] reads[i]).base() == out
}

#[verifier::prophetic]
pub(super) closed spec fn resolved<F:Fn(OriginId)->Origin>(v:Provenance, reads:Seq<Origin>, dst:OriginId, name:F, out:Option<Flow<Origin>>) -> bool {
    let source = reads[0].base();
    &&& out is Some <==> v is Known && reads.len() > 0 && coherent(reads,reads.len() as int,source)
    &&& out matches Some(edge) ==> name.ensures((source.unwrap(),),edge.source) && name.ensures((dst,),edge.target)
}
}
