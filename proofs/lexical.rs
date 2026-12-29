use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::{member::Member,property::Part,arithmetic::Expression};
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push,Seq::<_>::lemma_flat_map_take_append,Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_take_len,Seq::<_>::lemma_index_contains,
    Seq::<_>::lemma_filter_push,Seq::<_>::lemma_push_map_commute,Seq::<_>::push_distributes_over_add};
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
spec fn appended(b:Summary,start:nat,frame:crate::InstanceId,f:crate::fact::Fact)->bool {
    exists |i:int| start<=i<b.effects@.len() && #[trigger] b.effects@[i].produces(frame,i,f)
}
/// The same declaration has one location in every activation. The location
/// exports to readers and receives from writers, including the initializer.
pub(super) closed spec fn linked(src:Declarations,id:LocalId,x:Local,a:Summary,b:Summary)->bool {
    use crate::{Slot,InstanceId,fact::{Fact,Use}};
    let s=a.effects@.len();
    let t=b.effects@.len();
    let home=Slot((id,u32::MAX));
    let u=x.binding.uses;
    &&& s<=t && b.effects@.take(s as int)==a.effects@
    &&& forall |frame:InstanceId,f:Fact| {
        let reg=frame.at(x.binding.slot);
        #[trigger] appended(b,s,frame,f) <==>
        module(src,id) && (
            (u.reads || u.passes) && f==Fact::Consume(home,Use::Copy(reg)) ||
            (u.writes || (x.binding.initialized && !x.imported)) && f==Fact::Consume(reg,Use::Copy(home)))
    }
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
spec fn channels(l:Vars,n:Vars,base:Register,inside:bool)->spec_fn(LocalId)->Seq<Effect> {
    |k:LocalId| {
        let b=n[k].binding;
        let slot=if inside {b.slot} else {l[k].binding.slot};
        let access=|port|Effect::Access(Member{base,receiver:base,key:Key::Capture(LocalIdx(k)),edit:crate::member::Edit::Data(port)});
        let send=access(Port::Write(slot));
        let receive=access(Port::Read(slot));
        if inside {
            (if b.uses.reads || b.uses.passes {seq![receive]} else {seq![]})+
            (if b.uses.writes {seq![send]} else {seq![]})
        } else {
            seq![send]+(if b.uses.writes {seq![receive]} else {seq![]})
        }
    }
}
pub(super) closed spec fn connected(a:Summary,b:Summary,l:Vars,c:Summary,d:Summary,m:Vars,n:Vars,keys:Keys,ty:Ty,at:Register,repeat:bool)->bool {
    &&& c.requests@==a.requests@.push(Ty::OPEN) && c==(Summary{requests:c.requests,effects:c.effects,..a})
    &&& d==(Summary{effects:d.effects,..b})
    &&& c.effects@==a.effects@.push(Effect::Allocate(at,ty))+keys.flat_map(channels(l,n,at,false))
    &&& d.effects@==b.effects@+keys.flat_map(channels(l,n,b.parameters@[0],true))
    &&& l.dom()==m.dom()
    &&& forall |k| #[trigger] l.contains_key(k) ==> registered(l[k],m[k],n,keys,k,a.effects@.len() as u32,repeat)
}
spec fn registered(x:Local,y:Local,n:Vars,keys:Keys,k:LocalId,allocation:u32,repeat:bool)->bool {
    if !n.contains_key(k) {x==y} else {
        let uses=n[k].binding.uses;
        let obs=Observer{allocation,uses};
        let events=keys.filter(|i|i==k).map_values(|_|if x.imported {Event::Forward(uses)}else{Event::Observe(obs,repeat)});
        &&& x.imported==y.imported && x.target==y.target && x.binding.slot==y.binding.slot && x.binding.scope==y.binding.scope
        &&& forall |h| #[trigger] x.binding.records(h) ==> y.binding.records(h+events)
    }
}
}
