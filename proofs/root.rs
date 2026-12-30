use vstd::std_specs::hash::hash_map_inv;
use crate::movement::{Machine,Operand};
verus! {
broadcast use {Seq::<_>::lemma_take_any_succ,Seq::<_>::lemma_take_len};
/// A named operation needs a field of this carrier. Array operations also check
/// length and presence at execution. A tuple has only its declared positions.
pub(super) closed spec fn contains(t:&crate::TypeTable,s:Carrier<Storage>,k:Property)->bool {
    match (s.present,k) {
        (Storage::Fixed(Aggregate::Record(p)),Property::Field(n))=>
            t.data.props(p).any(|f:crate::ObjectProp|f.name==n),
        (Storage::Fixed(Aggregate::Tuple(p)),Property::Item(i))=>i<t.members(p).len(),
        (Storage::Fixed(Aggregate::Array(_)),Property::Item(_))=>true,
        (Storage::Projected(c),_)=>match (t.form(c.ty),k) {
            (crate::TyKind::ListLiteral,Property::Item(_))=>true,
            (crate::TyKind::RecordLiteral(p),Property::Field(n))=>t.data.props(p).any(|x:crate::ObjectProp|x.name==n),
            _=>false,
        },
        (Storage::Composite(b),_)=>match (*b,k) {
            (Body::List(_),Property::Item(_))=>true,
            (Body::Values(tags,r),Property::Field(n))=>tags@.len()==0 && r.has(n),
            _=>false,
        },
        _=>false,
    }
}
pub(super) open spec fn table(m:&HashMap<u32,bool>,xs:Seq<crate::ObjectProp>)->bool {
    hash_map_inv(m) && forall |n:crate::NameId| #[trigger] m@.contains_key(n.at() as u32)==xs.any(|f:crate::ObjectProp|f.name==n) &&
        ((m@.contains_key(n.at() as u32) && m@[n.at() as u32])==xs.any(|f:crate::ObjectProp|f.name==n && !f.optional))
}
pub(super) closed spec fn current(m:&Directories,t:&TypeTable)->bool {
    hash_map_inv(m) && forall |p:PropertiesId| #[trigger] m@.contains_key(p.0) ==>
        table(&*m@[p.0],t.data.props(p))
}
pub(super) closed spec fn getter(t:&TypeTable,h:pliron::r#type::TypeHandle,n:crate::NameId)->Option<Getter>{
    let s=t.spelling(n);
    if t.form(t.buffer)==crate::TyKind::Native(h) {
        if s==b"byteLength"@ {Some(Getter::BufferLength)} else {None}
    } else if exists |i:int| 0<=i<t.members(t.views).len() && t.form(#[trigger] t.members(t.views)[i])==crate::TyKind::Native(h) {
        if s==b"length"@ {Some(Getter::Count)}
        else if s==b"byteLength"@ {Some(Getter::Bytes)}
        else if s==b"byteOffset"@ {Some(Getter::Offset)}
        else if s==b"buffer"@ {Some(Getter::Buffer)}
        else if s==b"BYTES_PER_ELEMENT"@ {Some(Getter::Width)}
        else {None}
    }else{None}
}
impl Addressing {
    pub(super) closed spec fn valid(self)->bool {
        self matches Addressing::Fields(m) ==> hash_map_inv(&*m)
    }
    pub(super) closed spec fn permits(self,k:Property)->bool {
        match (self,k) {
            (Addressing::Fields(m),Property::Field(n))=>(*m)@.contains_key(n.at() as u32),
            (Addressing::Tuple(len),Property::Item(i))=>i<len,
            (Addressing::Array,Property::Item(_))=>true,
            _=>false,
        }
    }
    pub(super) open spec fn exact(self,t:&crate::TypeTable,s:Carrier<Storage>)->bool {
        &&& self.valid()
        &&& (self is Text)==(s.present==Storage::Typed(t.registers.string) && !(s.absent==Some(crate::Absence::Undefined) && s.present==Storage::Typed(t.registers.never)))
        &&& (self is Undefined)==(s.absent==Some(crate::Absence::Undefined) && s.present==Storage::Typed(t.registers.never))
        &&& forall |h:pliron::r#type::TypeHandle| (self == Addressing::Native(h)) == (s.present==Storage::Typed(h) && h!=t.registers.string && !(s.absent==Some(crate::Absence::Undefined) && h==t.registers.never))
        &&& forall |k:Property| #[trigger] self.permits(k) == contains(t,s,k)
    }
}
impl FramePlan {
    pub(super) open spec fn at_wire(self, port:Wire)->Option<Crossing<Ty,Slot>> {
        let endpoints=match (self.boundary,port) {
            (Some((s,_)),Wire::Parameter(i)|Wire::Argument(i))=>if i<s.params@.len() && i<self.registers@.len(){
                let site=self.registers@[i as int].site;
                match site.access {
                    crate::site::Access::Validate(c)=>Some((c,self.owner.at(i as u32),s.params@[i as int],site.storage)),
                    _=>None,
                }
            } else {None},
            (Some((s,_)),Wire::Result|Wire::Reply)=>match self.result.route {
                crate::site::Route::Validate(c)=>Some((c,self.result.value,s.result,self.result.storage)),
                _=>None,
            },
            _=>None,
        };
        match endpoints {
            Some((contract,value,wire,guest))=>{
                let inbound=port is Parameter || port is Reply;
                Some(Crossing{port,value,contract,source:if inbound {wire}else{guest},target:if inbound {guest}else{wire}})
            },
            None=>None,
        }
    }
    pub(super) closed spec fn addresses(self,t:&TypeTable,m:Member,q:MemberInstruction)->bool {
        let a=if m.edit.port() is Write {m.receiver} else {m.base};
        let reg=self.registers@[a as int];
        let offset=reg.addressing is Array && match m.key {
            Key::Fixed(Property::Item(_))=>true,
            Key::Computed(k)=>{let ty=self.registers@[k as int].site.storage;ty==t.registers.number || ty==t.registers.integer},
            _=>false,
        };
        let size=(reg.addressing is Array || reg.addressing is Text) &&
            (m.key matches Key::Fixed(Property::Field(n)) && t.spelling(n)==b"length"@) &&
            (m.edit is Data || m.edit is ReflectGet) && m.edit.port() is Read;
        let read=match (reg.addressing,m.key,m.edit) {
            (Addressing::Native(h),Key::Fixed(Property::Field(n)),Edit::Data(Port::Read(r))|Edit::ReflectGet(r))=>if r<self.registers@.len() && self.registers@[r as int].site.storage!=t.registers.dynamic {getter(t,h,n)}else{None},
            _=>None,
        };
        let direct=m.base==m.receiver && (m.edit.part() is Data || m.edit.part().selector(Property::Any) is Has && m.edit.port() is Read) && (size || offset || read.is_some() || (m.key matches Key::Fixed(k) && reg.addressing.permits(k)));
        let r=q.command.value;
        (match q.address { Address::Get(g)=>Some(g),_=>None })==read &&
        q.require_present==reg.optional && (q.address is Length)==size && (q.address is Index)==offset && m.faithful(self.owner,r) && {
            let site=if reg.site.access is Validate {Site{storage:reg.site.storage,access:crate::site::Access::Direct}} else {reg.site};
            site.simulates() && q.command==site.command(r,if m.edit is Sequence {reg.addressing is Array}else{direct})
        }
    }
}
}

verus! {
type Bound=spec_fn(Slot,Seq<char>)->nat;
type Seek=spec_fn(Slot,Extent,nat)->Option<nat>;
type Elements=Seq<Option<int>>;
spec fn prefix(p:Elements,a:Elements,u:int,n:int)->Elements {
    p+a.take(n).map_values(|v:Option<int>|Some(v.unwrap_or(u)))
}
impl Traversal<'_> {
    /// Observe the receiver, destination, selected position and continuation.
    spec fn visit(self,j:nat,entry:Bound,live:Bound,seek:Seek)->Option<(Slot,Slot,int,int)> {
        let source=self.source.storage();
        let delta=match self.step {UpdateOp::Increment=>1, UpdateOp::Decrement=>-1};
        let i=self.first+j*delta;
        let probe=seek(source,self.extent,i as nat);
        // Only order matters. Exhaustion compares equal to the +infinity sentinel.
        let (position,limit)=if self.source.indexed() {
            (i,(if self.extent.array_like() {entry}else{live})(source,"length"@) as int)
        } else {
            match probe {
                Some(pos)=>(pos as int,pos as int+1),
                None=>(0,0),
            }
        };
        let take=match self.guard {
            CompareOp::Lt=>position<limit, CompareOp::Le=>position<=limit,
            CompareOp::Gt=>position>limit, CompareOp::Ge=>position>=limit,
            CompareOp::Eq|CompareOp::LooseEq=>position==limit, CompareOp::Ne|CompareOp::LooseNe=>position!=limit,
        };
        if take {Some((source,self.destination,position,position+delta))}else{None}
    }

    /// Indexed receivers yield all positions up to length. An opaque iterable
    /// may skip deleted entries or have no length property at all.
    spec fn visits(self,base:Slot,dst:Slot,mode:Extent,opaque:bool,start:usize)->bool {
        forall |j:nat,entry:Bound,live:Bound,next:Seek|
            #![trigger self.visit(j,entry,live,next)]
            opaque || next(base,mode,start as nat+j)==(if start+j<(if mode is Snapshot {entry}else{live})(base,"length"@) {Some(start as nat+j)} else {None}) ==>
            self.visit(j,entry,live,next)==match next(base,mode,start as nat+j){
                Some(i)=>Some((base,dst,i as int,i as int+1)),
                None=>None,
            }
    }
    spec fn extends(self,p:Elements,a:Elements,u:int,j:nat)->bool {
        let v=self.visit(j,|_,_|self.first as nat+a.len(),|_,_|self.first as nat+a.len(),|_,_,i:nat|if i<self.first as nat+a.len(){Some(i)}else{None});
        &&& prefix(p,a,u,0)==p
        &&& if j==a.len() { v is None } else {
            v matches Some((_,_,i,k)) && i==self.first+j && k==i+1 &&
                prefix(p,a,u,k-self.first)==prefix(p,a,u,j as int).push(Some(a[i-self.first].unwrap_or(u)))
        }
    }
    pub(super) closed spec fn scans(self,source:Iterand,dst:Slot,mode:Extent,start:usize)->bool {
        let (base,opaque)=match source {
            Iterand::Arguments(list)=>(list,true),
            Iterand::Member(m)=>(m.command.value.storage(),m.command.route is General),
        };
        &&& self.source==source && self.extent==mode && self.first==start
        &&& self.source.storage()==base && self.source.indexed()==!opaque
        &&& self.visits(base,dst,mode,opaque,start)
        &&& forall |p:Elements,a:Elements,u:int,j:nat| j<=a.len() ==> #[trigger] self.extends(p,a,u,j)
    }
    proof fn spread(self,base:Slot,dst:Slot,start:usize)
        requires self.first==start,self.visits(base,dst,self.extent,false,start)
        ensures forall |p:Elements,a:Elements,u:int,j:nat| j<=a.len() ==> #[trigger] self.extends(p,a,u,j)
    {
        broadcast use {Seq::<_>::lemma_push_map_commute,Seq::<_>::push_distributes_over_add};
        assert forall |p:Elements,a:Elements,u:int,j:nat| j<=a.len() implies #[trigger] self.extends(p,a,u,j) by {
            assert(prefix(p,a,u,0) =~= p);
            if j<a.len() {a.lemma_take_succ_push(j as int);}
        }
    }
}
impl MemberInstruction {
    pub(super) closed spec fn iterates(self,x:Option<Traversal>)->bool {
        match self.command.value.edit {
            Edit::Sequence(Sequence::Each(mode),dst) => x matches Some(t) && t.scans(Iterand::Member(&self),dst,mode,0) && t.source.storage()==self.command.value.base,
            _=>x is None,
        }
    }
}
}
