verus! {
impl Member {
    pub(super) closed spec fn resolves(self,v:Seq<InventoryId>,out:Option<Reference>) -> bool {
        let n=v.len();
        let (ok,b,r,key,part,port)=match self {
            Self::PropertyGet{object,property,result} => (object<n && result<n, object,object,Key::Fixed(Property::Field(property)),Part::Data, Port::Read(v[result as int])),
            Self::IndexGet{object,index,result} => (object<n && index<n && result<n, object,object, Key::Computed(v[index as int]),Part::Data,Port::Read(v[result as int])),
            Self::PutValueSet{target,key,value,receiver} => (target<n && receiver<n && key<n && value<n, target,receiver,Key::Computed(v[key as int]),Part::Data,Port::Write(v[value as int])),
            Self::Define{object,part,key,value} => (object<n && value<n, object,object,Key::Fixed(key),part,Port::Write(v[value as int])),
        };
        &&& out is Some <==> ok
        &&& out matches Some(o) ==> o.base==v[b as int] && o.receiver==v[r as int] && o.key==key && o.part==part && o.port==port
    }
}
impl Reference {
    pub(super) open spec fn owner(self) -> InventoryId {
        if self.port is Write { self.receiver } else { self.base }
    }
    pub(super) open spec fn projects(self,o:OriginId,k:Property,a:Access) -> bool {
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
