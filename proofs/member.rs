verus! {
impl Member {
    pub(super) open spec fn resolves(self,v:Seq<InventoryId>,out:Option<Reference>) -> bool {
        let n=v.len();
        let (ok,b,r,key,part,port)=match self {
            Self::PropertyGet{object,property,result} => (object<n && result<n, object,object,Key::Fixed(Property::Field(property)),Part::Data, Port::Read(v[result as int])),
            Self::IndexGet{object,index,result} => (object<n && index<n && result<n, object,object, Key::Computed(v[index as int]),Part::Data,Port::Read(v[result as int])),
            Self::PutValueSet{target,key,value,receiver} => (target<n && receiver<n && key<n && value<n, target,receiver,Key::Computed(v[key as int]),Part::Data,Port::Write(v[value as int])),
            Self::Define{object,part,key,value} => (object<n && value<n, object,object,Key::Fixed(key),part,Port::Write(v[value as int])),
        };
        &&& out is Some <==> ok
        &&& out matches Some(o) ==> v.contains(o.owner()) && v.contains(o.port.slot()) && (o.key matches Key::Computed(k) ==> v.contains(k))
        &&& out matches Some(o) ==> o.base==v[b as int] && o.receiver==v[r as int] && o.key==key && o.part==part && o.port==port
    }
}
impl Port {
    pub(super) open spec fn slot(self) -> InventoryId { match self {Port::Read(i)|Port::Write(i)=>i} }
}
impl Reference {
    pub(super) open spec fn owner(self) -> InventoryId {
        if self.port is Write { self.receiver } else { self.base }
    }
    pub(super) open spec fn projects(self,o:Object,k:Property,a:Access) -> bool {
        &&& a.object == o && a.port == self.port
        &&& forall |p:Property| a.property == Selector::Member(self.part,p) <==>
             match self.key { Key::Computed(_) => p==k, Key::Fixed(n) => p==n }
    }
}
impl Access {
    pub(super) open spec fn at(self) -> InventoryId {
        match self.port {Port::Read(i)|Port::Write(i)=>i}
    }
    pub(super) open spec fn causes(self, read: Self, t:&TypeTable, s:InventoryId, d:InventoryId) -> bool {
        self.object == read.object && self.port == Port::Write(s) && read.port == Port::Read(d) &&
            crate::property::sees(t,read.property,self.property)
    }
    pub(super) open spec fn pair(self,b:Self,t:&TypeTable,s:InventoryId,d:InventoryId) -> bool {
        self.causes(b,t,s,d) || b.causes(self,t,s,d)
    }
    pub(super) open spec fn matches_access(self,b:Self,t:&TypeTable,out:Option<Flow<InventoryId>>) -> bool {
        forall |s:InventoryId,d:InventoryId| #[trigger] self.pair(b,t,s,d) <==> out == Some(Flow{source:s,target:d})
    }
}
}


verus! {
broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

pub(super) open spec fn identifies(v:Value,o:Object) -> bool {
    match o {
        Object::Local(id) => v.origin == Provenance::Known(Members::One(id)),
        Object::Exposed => v.origin is Open,
    }
}
pub(super) open spec fn property(v:Value) -> Property {
    match v.origin { Provenance::Key(k) => k, _ => Property::Any }
}
pub(super) open spec fn names(values:Seq<Value>,o:Object) -> bool {
    exists |v:Value| #[trigger] values.contains(v) && identifies(v,o)
}
proof fn append(values:Seq<Value>,v:Value,p:spec_fn(Value)->bool)
    ensures (exists |x:Value| #[trigger] values.push(v).contains(x) && p(x)) <==>
        (exists |x:Value| #[trigger] values.contains(x) && p(x)) || p(v),
{
    assert(values.push(v).contains(v));
    if exists |x:Value| #[trigger] values.push(v).contains(x) && p(x) {
        let w = choose |x:Value| #[trigger] values.push(v).contains(x) && p(x);
        assert(w==v || values.contains(w));
    }
    if exists |x:Value| #[trigger] values.contains(x) && p(x) {
        let w = choose |x:Value| #[trigger] values.contains(x) && p(x);
        assert(values.push(v).contains(w));
    }
}
proof fn extend(values:Seq<Value>,v:Value)
    ensures forall |o:Object| #[trigger] names(values.push(v),o) <==> names(values,o) || identifies(v,o)
{
    assert forall |o:Object| #[trigger] names(values.push(v),o) <==> names(values,o) || identifies(v,o)
        by { append(values,v,|x| identifies(x,o)); }
}
impl Reference {
    pub(super) open spec fn matches_key(self,keys:Seq<Value>,a:Access) -> bool {
        match self.key {
            Key::Fixed(k) => a.property == Selector::Member(self.part,k),
            Key::Computed(_) => exists |v:Value| #[trigger] keys.contains(v) && a.property==Selector::Member(self.part,property(v)),
        }
    }
    proof fn key_added(self,keys:Seq<Value>,v:Value)
        requires self.key is Computed
        ensures forall |a:Access| #[trigger] self.matches_key(keys.push(v),a) <==> self.matches_key(keys,a) || a.property==Selector::Member(self.part,property(v))
    {
        assert forall |a:Access| #[trigger] self.matches_key(keys.push(v),a) <==> self.matches_key(keys,a) || a.property==Selector::Member(self.part,property(v))
            by { append(keys,v,|x| a.property==Selector::Member(self.part,property(x))); }
    }
    spec fn inserted(self,o:Object,keys:Seq<Value>,before:Seq<Access>,out:Seq<Access>) -> bool {
        forall |a:Access| #[trigger] out.contains(a) <==> before.contains(a) ||
            a.object==o && a.port==self.port && self.matches_key(keys,a)
    }
    pub(super) open spec fn expanded(self,objects:Seq<Value>,keys:Seq<Value>,out:Seq<Access>) -> bool {
        forall |a:Access| #[trigger] out.contains(a) <==>
            a.port==self.port && self.matches_key(keys,a) &&
            names(objects,a.object)
    }
}
}

verus! {
impl Access {
    pub(super) proof fn covers_pair(self,b:Self,t:&TypeTable,s:InventoryId,d:InventoryId)
        requires self.pair(b,t,s,d)
        ensures self.candidate(b)
    {
        broadcast use crate::adapters::interned;
    }
}
}
