use vstd::std_specs::hash::hash_map_inv;
verus! {

broadcast use {vstd::seq_lib::lemma_seq_contains_after_push,Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_take_len,Seq::<_>::lemma_index_contains,
    Seq::<_>::lemma_filter_push,Seq::<_>::lemma_push_map_commute,Seq::<_>::push_distributes_over_add};
use crate::member::{Member,Edit};
impl Summary {
    pub(super) open spec fn traverses(self,z:Self,a:Register,p:(Register,Register),live:bool,t:&TypeTable)->bool {
        let i=p.0;
        let e=p.1;
        let s=z.effects@;
        let k=self.effects@.len() as int;
        let n=self.requests@.len() as u32;
        &&& self.effects@.is_prefix_of(s) && s.len()==k+7 && z.block==k+6
        &&& i==n+1 && e==n+4 && z.requests@.len()==n+5
        &&& s[k] matches Effect::Literal(x,v) && x==n && v.origin==Provenance::Key(Property::Item(0))
        &&& s[k+1]==Effect::Copy(n,Place::Local(i))
        &&& s[if live {k+2}else{k+3}]==Effect::Control(Branch::Loop(None))
        &&& s[if live {k+3}else{k+2}] matches Effect::Access(Member{base,receiver,key:Key::Fixed(Property::Field(name)),edit:Edit::Data(Port::Read(len))}) &&
            base==a && receiver==a && len==n+2 && t.spelling(name)==vstd::utf8::encode_utf8("length"@)
        &&& s[k+4]==Effect::Compute(Expression::Compare(CompareOp::Lt,i,(n+2) as u32),(n+3) as u32)
        &&& s[k+5]==Effect::Control(Branch::Test((n+3) as u32))
        &&& s[k+6]==Effect::Access(Member{base:a,receiver:a,key:Key::Computed(i),edit:Edit::Data(Port::Read(e))})
    }
    spec fn suffix(self,z:Self,a:Register,b:Register,t:&TypeTable,u:Self,v:Self,w:Self,p:(Register,Register))->bool {
        &&& self.traverses(u,a,p,false,t)
        &&& v.effects@==u.effects@.push(Effect::Access(Member{base:b,receiver:b,key:Key::Fixed(Property::Element),edit:Edit::Sequence(Sequence::Append,p.1)}))
        &&& v.requests@==u.requests@
        &&& v.resumes(w,None,Some(p.0))
        &&& z.effects@==w.effects@.push(Effect::Control(Branch::End))
    }
    pub(super) closed spec fn spreads(self,z:Self,a:Register,b:Register,t:&TypeTable)->bool {
        exists |u:Self,v:Self,w:Self,p:(Register,Register)| #[trigger] self.suffix(z,a,b,t,u,v,w,p)
    }
    pub(super) closed spec fn resumes(self,z:Self,h:Option<Register>,index:Option<Register>)->bool{
        let start=self.effects@.push(Effect::Control(Branch::Advance(h)));
        match index {
            Some(i)=>{
                let n=self.requests@.len() as u32;
                &&& z.effects@==start.push(Effect::Compute(Expression::Numeric(i),n)).push(Effect::Advance(UpdateOp::Increment,n,(n+1) as u32)).push(Effect::Copy((n+1) as u32,Place::Local(i)))
                &&& z.updates(i,(n+1) as u32)
            },
            _=>z.effects@==start,
        }
    }
}

impl Summary {
    /// An element initializer denotes an iteration source. The projection must
    /// test before binding and read from that source at the tested position.
    pub(super) closed spec fn enters(self,z:Self,src:Seq<Option<LocalDeclaration>>,init:Option<&Stmt>,v:Map<LocalId,Local>,w:Map<LocalId,Local>,head:Option<Register>,index:Option<Register>,t:&TypeTable)->bool {
        let start=self.effects@.len() as int;
        let s=z.effects@;
        &&& self.effects@.is_prefix_of(s)
        &&& match init {
            Some(Stmt::Let{id,init:Some(_),..}) if *id<src.len() && src[*id as int] is Some &&
                src[*id as int].unwrap().kind==Some(Kind::Element) && v.contains_key(*id)=>{
                let a=v[*id].binding.slot;
                &&& w.contains_key(*id)
                &&& index matches Some(i) && self.traverses(z,a,(i,w[*id].binding.slot),true,t)
                &&& forall |j:LocalId| j!=*id && v.contains_key(j) ==> w.contains_key(j) && #[trigger] w[j]==v[j]
                &&& exists |test:int,read:int| start<=test<read<s.len() &&
                    (#[trigger] s[test] matches Effect::Control(Branch::Test(r)) &&
                    (#[trigger] s[read] matches Effect::Access(Member{base,receiver,key:Key::Computed(i),edit:Edit::Data(Port::Read(item))}) &&
                    base==a && receiver==a && item==w[*id].binding.slot && item!=a &&
                    exists |k:int| start<=k<test && (#[trigger] s[k] matches Effect::Compute(Expression::Compare(crate::ir::CompareOp::Lt,x,_),y) && x==i && y==r)))
            },
            _=>index is None && s==self.effects@.push(Effect::Control(Branch::Loop(head))) && v==w,
        }
    }
}
pub(super) closed spec fn generation(src:Seq<Option<LocalDeclaration>>,id:LocalId,slot:Register,prior:Option<Register>,next:Option<Register>,lexical:bool,nested:bool,scope:Scope)->bool {
    let kind=if id<src.len() && src[id as int] is Some {src[id as int].unwrap().kind} else {None};
    &&& kind is Some && kind.unwrap() is PerIteration <==> scope is Iteration
    &&& (scope is Block)==(kind==Some(Kind::Element) || kind is None && nested && lexical)
    &&& if let Scope::Iteration(i)=scope {next==Some(i) && i==prior.unwrap_or(slot)} else {next==prior}
}
/// After j unit updates, a successful comparison admits an array index
/// and leaves the next counter exactly representable even at the last index.
spec fn ordinal(n:i64,j:nat,limit:u32)->bool {
    let i=n+j;
    i<limit ==> 0<=i<u32::MAX && i+1<=4294967295
}
impl Local {
    pub(super) closed spec fn induction(self,h:Register,decl:&crate::ir::Stmt,test:&Expr,step:&Expr)->bool {
        &&& self.binding.slot==h && self.binding.scope==Scope::Iteration(h) && self.width is None
        &&& decl matches crate::ir::Stmt::Let{id,init:Some(Expr::Integer(n)),lexical:true,..}
            && 0<=*n<u32::MAX && (forall |j:nat,end:u32| #[trigger] ordinal(*n,j,end))
            && (test matches Expr::Compare{op:crate::ir::CompareOp::Lt,left,..} && **left==Expr::LocalGet(*id))
            && (step matches Expr::Update{id:i,op:crate::ir::UpdateOp::Increment,..} && i==id)
    }
    pub(super) closed spec fn snapshot(self,b:Summary,at:usize,k:crate::body::Limit)->Seq<Effect> {
        let v=self.binding;
        match b.effects@[at as int] {
            Effect::Copy(src,Place::Local(dst)) if src==v.slot && !v.uses.writes && v.observers@.len()==0 && at<b.effects@.len() =>
                b.effects@.update(at as int,Effect::Counter(src,k,dst)),
            _=>b.effects@,
        }
    }
}
type Vars=Map<LocalId,Local>;
type Keys=Seq<LocalId>;
type Declarations=Seq<Option<LocalDeclaration>>;
spec fn module(src:Declarations,id:LocalId)->bool {
    id<src.len() && (src[id as int] matches Some(d) && d.kind==Some(Kind::Module))
}
pub(super) closed spec fn linked(src:Declarations,id:LocalId,x:Local,a:Summary,b:Summary)->bool {
    let v=x.binding;
    &&& b.effects==a.effects
    &&& b.links@==if module(src,id) {
        a.links@.push(Link{address:Address::Module(id),local:v.slot,read:v.uses.reads || v.uses.passes,write:v.uses.writes || (v.initialized && !x.imported)})
    }else{a.links@}
}
/// A call can replace a module value even when its explicit capture list is empty.
pub(super) closed spec fn refresh(src:Declarations,e:&Expr,l:Vars,a:Summary,b:Summary,out:Option<Register>)->bool {
    e matches Expr::LocalGet(i) ==> (module(src,*i) && l.contains_key(*i) &&
        (l[*i].version matches Some((_,calls,_)) && calls<a.calls@.len()) ==>
        (out matches Some(r) && b.effects@==a.effects@.push(Effect::Copy(l[*i].binding.slot,Place::Local(r)))))
}
pub(super) closed spec fn available(keys:Keys,l:Vars,n:Vars)->bool {
    forall |k| #[trigger] keys.contains(k) ==> l.contains_key(k) && n.contains_key(k)
}
pub(super) closed spec fn accessed(d:Declarations,e:&Expr,rhs:Option<Register>,head:Option<Register>,l:Vars,m:Vars,a:Summary,b:Summary,out:Option<Register>)->bool {
    &&& snapshots(e,m,b,out)
    &&& access(d,e,rhs,head,l,m,a,b,out)
}
spec fn snapshots(e:&Expr,m:Vars,b:Summary,out:Option<Register>)->bool {
    match e {
        Expr::LocalGet(i)=>out matches Some(r) && r!=m[*i].binding.slot,
        Expr::Update{prefix,..}=>b.effects@.last() matches Effect::Copy(written,_) && (*prefix==(out==Some(written))),
        _=>true,
    }
}
spec fn access(d:Declarations,e:&Expr,rhs:Option<Register>,head:Option<Register>,l:Vars,m:Vars,a:Summary,b:Summary,out:Option<Register>)->bool {
    match e {
        Expr::LocalGet(i)=>{
            let src=l[*i];
            let slot=m[*i].binding.slot;
            &&& recorded(l,m,a,*i,Event::Read)
            &&& if l.contains_key(*i) && !src.imported && src.binding.observers@.len()==0 &&
                    (src.version matches Some((block,calls,x)) && block==a.block && x!=slot && (!module(d,*i) || calls==a.calls@.len())) {
                out==Some(src.version.unwrap().2) && a.effects==b.effects
            } else {
                out matches Some(r) && r==a.requests@.len()+(!l.contains_key(*i)) as int &&
                    b.effects@==a.effects@.push(Effect::Copy(slot,Place::Local(r)))
            }
        },
        Expr::LocalSet(i,_)=>{
            &&& recorded(l,m,a,*i,Event::Assign) && out==rhs
            &&& b.effects@==a.effects@.push(Effect::Copy(rhs.unwrap(),Place::Local(m[*i].binding.slot)))
            &&& m[*i].version matches Some((block,call,x)) && x==rhs.unwrap() && block==b.block && call==b.calls@.len()
        },
        Expr::Update{id,op,prefix}=>{
            let slot=m[*id].binding.slot;
            let x=(a.requests@.len()+(!l.contains_key(*id)) as int) as Register;
            let y=(x+1) as Register;
            &&& recorded(l,m,a,*id,Event::Update(head)) && out==Some(if *prefix {y} else {x})
            &&& b.updates(slot,y) && x<y && m[*id].version==Some((b.block,b.calls@.len() as usize,y))
            &&& b.effects@==a.effects@.push(Effect::Compute(Expression::Numeric(slot),x))
                .push(Effect::Advance(*op,x,y)).push(Effect::Copy(y,Place::Local(slot)))
        }
        _=>out is None && l==m && a==b,
    }
}
/// Between a store and a load with no intervening writer, all call
/// bindings must observe the stored operand, even after the next rebind.
proof fn read_after_write(d:Declarations,e:&Expr,i:LocalId,v:Register,r:Option<Register>,l:Vars,m:Vars,n:Vars,a:Summary,b:Summary,c:Summary)
    requires e matches Expr::LocalSet(k,_) && *k==i,
        access(d,e,Some(v),None,l,m,a,b,Some(v)),
        access(d,&Expr::LocalGet(i),None,None,m,n,b,c,r),
        m.contains_key(i),!m[i].imported,m[i].binding.observers@.len()==0,
        v<a.requests@.len(),v!=m[i].binding.slot,
    ensures r==Some(v)
{}
spec fn recorded(l:Vars,m:Vars,a:Summary,id:LocalId,event:Event)->bool {
    let dst=m[id].binding;
    &&& m==l.insert(id,m[id])
    &&& if l.contains_key(id) {
        let prior=l[id].binding;
        dst.slot==prior.slot && dst.scope==prior.scope && forall |h| #[trigger] prior.records(h) ==> dst.records(h.push(event))
    } else {dst.slot==a.requests@.len() && dst.records(seq![event])}
}
pub(super) closed spec fn connected(a:Summary,b:Summary,l:Vars,c:Summary,d:Summary,m:Vars,n:Vars,keys:Keys,ty:Ty,at:Register,repeat:bool)->bool {
    &&& c.requests@==a.requests@.push(Ty::OPEN) && c==(Summary{requests:c.requests,effects:c.effects,links:c.links,..a})
    &&& c.effects@==a.effects@.push(Effect::Allocate(at,ty))
    &&& d==(Summary{links:d.links,environment:d.environment,..b})
    &&& d.environment@==b.environment@+keys.map_values(|k:LocalId|crate::body::Capture{outer:l[k].binding.slot,inner:n[k].binding.slot})
    &&& c.links@==a.links@+keys.map_values(|k:LocalId|Link{address:Address::Enclose(at,LocalIdx(k),l[k].imported),local:l[k].binding.slot,read:n[k].binding.uses.writes,write:true})
    &&& d.links@==b.links@+keys.map_values(|k:LocalId|{
        let v=n[k].binding;
        Link{address:Address::Captured(0,LocalIdx(k)),local:v.slot,read:v.uses.reads || v.uses.passes,write:v.uses.writes}
    })
    &&& l.dom()==m.dom()
    &&& forall |k| #[trigger] l.contains_key(k) ==> registered(l[k],m[k],n,keys,k,a.effects@.len() as u32,repeat)
}
spec fn registered(x:Local,y:Local,n:Vars,keys:Keys,k:LocalId,allocation:u32,repeat:bool)->bool {
    if !n.contains_key(k) {x==y} else {
        let uses=n[k].binding.uses;
        let obs=Observer{allocation,uses};
        let events=keys.filter(|i|i==k).map_values(|_|if x.imported {Event::Forward(uses)}else{Event::Observe(obs,repeat)});
        &&& x.imported==y.imported && x.binding.slot==y.binding.slot && x.binding.scope==y.binding.scope
        &&& forall |h| #[trigger] x.binding.records(h) ==> y.binding.records(h+events)
    }
}
}
