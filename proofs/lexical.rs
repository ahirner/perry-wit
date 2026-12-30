use vstd::std_specs::hash::hash_map_inv;
verus! {

broadcast use {vstd::seq_lib::lemma_seq_contains_after_push,Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_take_len,Seq::<_>::lemma_index_contains,
    Seq::<_>::lemma_filter_push,Seq::<_>::lemma_push_map_commute,Seq::<_>::push_distributes_over_add};
use crate::projection::visit;

impl Summary {
    pub(super) closed spec fn enters(self,z:Self,src:Seq<Option<LocalDeclaration>>,init:Option<&Stmt>,v:Map<LocalId,Local>,w:Map<LocalId,Local>,head:Option<Register>)->bool {
        match init {
            Some(Stmt::Let{id,init:Some(_),..}) if kind(src,*id)==Some(Kind::Element) && v.contains_key(*id)=>{
                let a=v[*id].binding.slot;
                &&& w.contains_key(*id) && w[*id].version is None
                &&& w[*id].binding.slot==self.requests@.len() && a!=w[*id].binding.slot
                &&& z.effects@==self.effects@.push(visit(a,Extent::Live,w[*id].binding.slot))
                &&& z.block==z.effects@.len()
                &&& forall |j:LocalId| j!=*id && v.contains_key(j) ==> w.contains_key(j) && #[trigger] w[j]==v[j]
            },
            _=>z.effects@==self.effects@.push(Effect::Control(Branch::Loop(head))) && v==w,
        }
    }
}
pub(super) closed spec fn generation(src:Seq<Option<LocalDeclaration>>,id:LocalId,slot:Register,prior:Option<Register>,next:Option<Register>,lexical:bool,nested:bool,scope:Scope)->bool {
    let kind=kind(src,id);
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
pub(super) closed spec fn kind(src:Declarations,id:LocalId)->Option<Kind> {
    if id<src.len() && src[id as int] is Some {src[id as int].unwrap().kind} else {None}
}
pub(super) closed spec fn linked(src:Declarations,id:LocalId,x:Local,a:Summary,b:Summary)->bool {
    let v=x.binding;
    &&& b.effects==a.effects
    &&& b.links@==if kind(src,id)==Some(Kind::Module) {
        a.links@.push(Link{address:Address::Module(id),local:v.slot,read:v.uses.reads || v.uses.passes,write:v.uses.writes || (v.initialized && !x.imported)})
    }else{a.links@}
}
pub(super) closed spec fn available(keys:Keys,l:Vars,n:Vars)->bool {
    forall |k| #[trigger] keys.contains(k) ==> l.contains_key(k) && n.contains_key(k)
}
impl Local {
    pub(super) open spec fn following(self,w:Local,events:Seq<Event>)->bool {
        &&& self.imported==w.imported && self.width==w.width && self.binding.slot==w.binding.slot && self.binding.scope==w.binding.scope
        &&& forall |h| #[trigger] self.binding.records(h) ==> w.binding.records(h+events)
    }
}
pub(super) open spec fn accessed(d:Declarations,e:&Expr,rhs:Option<Register>,head:Option<Register>,l:Vars,m:Vars,a:Summary,b:Summary,out:Option<Register>)->bool {
    let op=match e {
        Expr::LocalGet(k)=>Some((*k,Event::Read)),
        Expr::LocalSet(k,_)=>Some((*k,Event::Assign)),
        Expr::Update{id,..}=>Some((*id,Event::Update(head))),
        _=>None,
    };
    if let Some((i,event))=op {
        let v=l[i];
        let w=m[i];
        let r=w.binding.slot;
        let old=l.contains_key(i);
        let n=a.requests@.len()+(!old as int);
        &&& m==l.insert(i,w)
        &&& if old {v.following(w,seq![event])}else{r==a.requests@.len() && w.binding.records(seq![event]) && !w.imported}
        &&& match e {
            Expr::LocalGet(_)=>{
                let saved=v.version;
                let cached=old && !v.imported && v.binding.observers@.len()==0 && saved is Some &&
                    saved.unwrap().0==a.block && (kind(d,i)!=Some(Kind::Module) || saved.unwrap().1==a.calls@.len()) && saved.unwrap().2!=r;
                out matches Some(x) && x!=r && if cached {x==saved.unwrap().2 && a==b}
                    else {x==n && b.effects@==a.effects@.push(Effect::Copy(r,Place::Local(x)))}
            },
            Expr::LocalSet(..)=>out==rhs && b.effects@==a.effects@.push(Effect::Copy(rhs.unwrap(),Place::Local(r)))
                && b.calls@.len()<=usize::MAX && w.version==Some((b.block,b.calls@.len() as usize,rhs.unwrap())),
            Expr::Update{op,prefix,..}=>{
                let x=n as Register;
                let y=(n+1) as Register;
                let req=if old {a.requests@}else{a.requests@.push(Ty::OPEN)};
                &&& out==Some(if *prefix {y} else {x}) && x<y && w.version==Some((b.block,b.calls@.len() as usize,y))
                &&& exists |p:Vec<Ty>| #[trigger] p@==req && (Summary{requests:p,..a}).advances(b,r,*op,(x,y),true)
            },
            _=>false,
        }
    } else {out is None && l==m && a==b}
}
impl Summary {
    /// Any module read separated from its saved operand by this step must sample the
    /// binding anew, even after further straight-line edits.
    pub(super) open spec fn interrupts(self,before:Summary)->bool {
        forall |d:Declarations,i:LocalId,v:Vars,w:Vars,a:Summary,b:Summary,out:Option<Register>|
            #[trigger] accessed(d,&Expr::LocalGet(i),None,None,v,w,a,b,out) &&
            kind(d,i)==Some(Kind::Module) && v.contains_key(i) &&
            a.block>=self.block && a.calls@.len()>=self.calls@.len() &&
            (v[i].version matches Some(s) ==> s.0<=before.effects@.len() && s.1<=before.calls@.len())
            ==> (out matches Some(x) && x==a.requests@.len() &&
                b.effects@==a.effects@.push(Effect::Copy(v[i].binding.slot,Place::Local(x))))
    }
}
/// Until a potentially observing call or a new block, unrelated edits preserve an unshared stored operand.
proof fn read_after_write(d:Declarations,e:&Expr,i:LocalId,v:Register,l:Vars,m:Vars,a:Summary,b:Summary,x:Vars,y:Vars,c:Summary,z:Summary,r:Option<Register>)
    requires e matches Expr::LocalSet(k,_) && *k==i,
        accessed(d,e,Some(v),None,l,m,a,b,Some(v)),
        accessed(d,&Expr::LocalGet(i),None,None,x,y,c,z,r),
        x.contains_key(i),x[i]==m[i],!m[i].imported,m[i].binding.observers@.len()==0,v!=m[i].binding.slot,
        b.block==c.block,kind(d,i)==Some(Kind::Module) ==> b.calls@.len()==c.calls@.len(),
    ensures r==Some(v)
{}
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
        x.following(y,events)
    }
}
}
