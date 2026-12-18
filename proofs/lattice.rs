use super::{Form, Ty, records::{Structure,Kind}};
use super::records_spec::{RecordModel,Observation};
use vstd::prelude::*;
use crate::laws::{Order,least};

verus! {
pub(crate) open spec fn numeric<T:RecordModel>(t:&T,x:Ty)->bool {
    t.valid(x) && (x==Ty::NEVER || x==Ty::INT32 || x==Ty::NUMBER || t.tag(x) is NumberLiteral)
}

pub(crate) open spec fn boolean<T:RecordModel>(t:&T,x:Ty)->bool {
    t.valid(x) && (x==Ty::NEVER || x==Ty::BOOLEAN || t.tag(x) is BooleanLiteral)
}

pub(crate) open spec fn comparable<T:RecordModel>(t:&T,a:Ty,b:Ty)->bool {
    numeric(t,a) && numeric(t,b) || boolean(t,a) && boolean(t,b)
}

pub(crate) open spec fn numbers<T:RecordModel>(t:&T,x:Ty)->ISet<Observation> {
    ISet::new(|v:Observation| match (t.tag(x),v) {
        (Form::Number,Observation::Number(_))=>true,
        (Form::NumberLiteral(bits),Observation::Number(n))=>bits==n,
        (Form::Int32,Observation::Number(n))=>super::form::integer(n),
        _=>false,
    })
}

pub(crate) open spec fn admits<T:RecordModel>(t:&T,p:super::ObjectProp,v:Observation)->bool {
    match t.read(v,p.name) {None=>p.optional,Some(value)=>t.values(p.ty).contains(value)}
}

pub(crate) open spec fn record<T:RecordModel>(t:&T,r:Ty)->bool {
    let x=t.fields(r).unwrap();
    &&& forall|i:int| 0<=i<x.len() ==> t.valid(#[trigger] x[i].ty) && x[i].ty.0<r.0
    &&& forall|v:Observation| #[trigger] t.values(r).contains(v) <==>
        v is Other && (forall|i:int| 0<=i<x.len() ==> admits(t,#[trigger] x[i],v))
}

impl Order<()> for crate::RegexShape {
    open spec fn le(self,_:(),other:Self)->bool {
        &&& other.global.is_some() ==> self.global==other.global
        &&& other.captures.is_some() ==> self.captures==other.captures
    }
    open spec fn level(self,_:())->nat { self.global.is_none() as nat + self.captures.is_none() as nat }
    proof fn ordered(self,c:(),b:Self,d:Self) {}
}

pub(crate) open spec fn regex(shape:Option<crate::RegexShape>)->ISet<Observation> {
    ISet::new(|v:Observation| match (shape,v) {
        (Some(s),Observation::Regex(_,g,c,n))=>(s.global.is_none() || s.global==Some(g)) &&
            (s.captures.is_none() || s.captures==Some((c,n))),
        _=>false,
    })
}

pub(crate) open spec fn canonical<T:RecordModel>(t:&T)->bool {
    &&& super::form::builtins(|x:Ty| if t.valid(x){Some(t.tag(x))}else{None})
    &&& t.values(Ty::VOID)==ISet::empty().insert(Observation::Undefined)
    &&& t.values(Ty::NULL)==ISet::empty().insert(Observation::Null)
    &&& t.values(Ty::STRING)==ISet::new(|v:Observation| v is Text)
    &&& t.values(Ty::BOOLEAN)==ISet::new(|v:Observation| v is Boolean)
    &&& t.values(Ty::OPEN)==ISet::full() && t.values(Ty::DYNAMIC)==ISet::full()
    &&& t.values(Ty::BOTTOM)==ISet::empty() && t.values(Ty::NEVER)==ISet::empty()
    &&& forall|a:Ty| t.valid(a) ==> {
        &&& (#[trigger] t.tag(a) is Int32 ==> a==Ty::INT32)
        &&& t.tag(a).array() ==> t.values(a)==ISet::new(|v:Observation| v is Array)
        &&& t.tag(a) is Func ==> t.values(a)==ISet::empty().insert(Observation::Callable(a))
        &&& (t.tag(a) is Number ==> a==Ty::NUMBER)
        &&& (numeric(t,a) ==> t.values(a)==numbers(t,a))
        &&& (t.tag(a) is String ==> a==Ty::STRING)
        &&& (t.tag(a) is Boolean ==> a==Ty::BOOLEAN)
        &&& (t.tag(a) is Literal ==> forall|v:Observation| #[trigger] t.values(a).contains(v) ==> v is Text)
        &&& match t.tag(a) {
            Form::BooleanLiteral(b)=>t.values(a)==ISet::empty().insert(Observation::Boolean(b)),
            Form::Regex(s)=>t.values(a)==regex(Some(s)),
            _=>true,
        }
    }
    &&& forall|a:Ty| t.valid(a) && #[trigger] t.fields(a).is_some() ==> record(t,a)
    &&& forall|a:Ty,b:Ty| t.valid(a) && t.valid(b) && (#[trigger] t.tag(a) is NumberLiteral || t.tag(a) is BooleanLiteral)
                && t.tag(a)==#[trigger] t.tag(b) ==> a==b
}

pub(crate) open spec fn included<T:RecordModel>(t:&T,a:Ty,b:Ty)->bool {
    t.values(a).subset_of(t.values(b))
}

// The immediate join orders pending and settled facts separately. Other
// ordered scalar families compare by the values they admit.
impl<'a,T:RecordModel> Order<&'a T> for Ty {
    open(crate) spec fn legal(self,t:&'a T)->bool {canonical(t) && t.valid(self)}
    open(crate) spec fn le(self,t:&'a T,r:Self)->bool {
        ||| self==r || self==Ty::BOTTOM || r==Ty::OPEN
        ||| self==Ty::NEVER && r!=Ty::BOTTOM
        ||| r==Ty::DYNAMIC && self!=Ty::OPEN
        ||| comparable(t,self,r) && included(t,self,r)
    }
    open(crate) spec fn level(self,_:&'a T)->nat {
        match self {
            Ty::BOTTOM=>0, Ty::NEVER=>1, Ty::BOOLEAN | Ty::INT32=>3, Ty::NUMBER=>4,
            Ty::DYNAMIC=>5, Ty::OPEN=>6, _=>2,
        }
    }
    proof fn ordered(self,t:&'a T,b:Ty,c:Ty) {
        broadcast use scalar_precision;
    }
}

pub(crate) broadcast proof fn scalar_precision<T:RecordModel>(t:&T,a:Ty,b:Ty)
    requires canonical(t),comparable(t,a,b),
    ensures #[trigger] included(t,a,b)==(a==b || a==Ty::NEVER || b==Ty::BOOLEAN || b==Ty::NUMBER || b==Ty::INT32 && t.tag(a).integral()),
{
    if boolean(t,a) && boolean(t,b) {
        if let Form::BooleanLiteral(value)=t.tag(a) {
            assert(t.values(a).contains(Observation::Boolean(value)));
            if included(t,a,b) {assert(t.values(b).contains(Observation::Boolean(value)));}
        } else if a==Ty::BOOLEAN && included(t,a,b) {
            assert(t.values(b).contains(Observation::Boolean(true)));
            assert(t.values(b).contains(Observation::Boolean(false)));
        }
        return;
    }
    if a!=b && a!=Ty::NEVER && b!=Ty::NUMBER && !(b==Ty::INT32 && t.tag(a).integral()) && included(t,a,b) {
        if let Form::NumberLiteral(bits)=t.tag(a) {
            assert(t.values(b).contains(Observation::Number(bits)));
        } else {
            assert(super::form::integer(0)) by(compute);
            vstd::arithmetic::power2::lemma_pow2_pos(52);
            assert(((0x3ff0000000000000u64>>52)&2047)==1023) by(compute);
            assert((0x3ff0000000000000u64&0x000fffffffffffffu64)==0) by(compute);
            assert(!super::form::integer(0x3fe0000000000000)) by(compute);
            assert(t.values(a).contains(Observation::Number(0)));
            assert(t.values(a).contains(Observation::Number(0x3ff0000000000000)));
            if a==Ty::NUMBER {
                assert(t.values(a).contains(Observation::Number(0x3fe0000000000000)));
            }
        }
    }
}

pub(crate) open spec fn separated(a:Ty,b:Ty)->bool {
    a!=b && a!=Ty::BOTTOM && b!=Ty::BOTTOM && a!=Ty::NEVER && b!=Ty::NEVER
        && a!=Ty::OPEN && b!=Ty::OPEN && a!=Ty::DYNAMIC && b!=Ty::DYNAMIC
}

pub(crate) open spec fn structural<T:RecordModel>(t:&T,a:Ty,b:Ty)->bool {
    separated(a,b) && !comparable(t,a,b)
}
pub(crate) open spec fn atomic<T:RecordModel>(t:&T,a:Ty,b:Ty,r:Ty)->bool {
    &&& least(t,a,b,r) && super::records_spec::covers_both(t,a,b,r)
    &&& numeric(t,a) && numeric(t,b) ==> numeric(t,r)
    &&& boolean(t,a) && boolean(t,b) ==> boolean(t,r)
    &&& !separated(a,b) || boolean(t,a) && boolean(t,b) ==> t.values(a).union(t.values(b)) =~= t.values(r)
}
}

use super::algebra::{Mode,MAX_TYPE_DEPTH};
use super::records_spec::{extends,record_bound,distinct,eligible,covers_both};
use super::records::Pairing;

verus! {
pub(crate) open spec fn limited<T:RecordModel>(t:&T,a:Ty,b:Ty,r:Ty,mode:Mode,out:(Ty,bool))->bool {
    let nested=t.depth(a)>0 && t.depth(r)>t.depth(a) && !t.arms(r).contains(a) && t.descendant(r,a);
    let cut=mode!=Mode::Plain && (nested || (r!=b && t.depth(r)>MAX_TYPE_DEPTH));
    out.1==(mode!=Mode::Plain && nested) && out.0==if cut {Ty::OPEN}else{r}
}

pub(crate) open spec fn merged<T:RecordModel>(t:&T,z:&T,a:Ty,b:Ty,mode:Mode,out:(Ty,bool))->bool {
    &&& extends(t,z) && z.valid(out.0) && covers_both(z,a,b,out.0)
    &&& mode==Mode::Plain ==> !out.1
    &&& if structural(t,a,b) {
        exists |r:Ty| #[trigger] limited(z,a,b,r,mode,out) && z.valid(r) && covers_both(z,a,b,r)
            && (mode!=Mode::Reasons && eligible(t,a,b,Pairing::Join) && distinct(t.fields(b).unwrap())
                ==> record_bound(t,z,a,b,Some(r)))
    } else {*t==*z && !out.1 && atomic(t,a,b,out.0)}
}

pub(crate) open spec fn denotation<T:RecordModel>(t:&T,x:Seq<Ty>)->ISet<Observation> {
    ISet::new(|v:Observation| exists|a:Ty| #![trigger x.to_set().contains(a)] #![trigger t.values(a).contains(v)]
        x.to_set().contains(a) && t.values(a).contains(v))
}
pub(crate) open spec fn alternatives<T:RecordModel>(t:&T,ty:Ty,x:Seq<Ty>)->bool {
    &&& x==t.arms(ty) && super::sorted::ordered(x)
    &&& !(t.tag(ty) is Union) ==> x==seq![ty]
    &&& forall|i:int| 0<=i<x.len() ==> t.valid(#[trigger] x[i]) && !(t.tag(x[i]) is Union)
    &&& denotation(t,x)==t.values(ty)
}
}
