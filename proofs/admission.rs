use super::{lattice::*, records_spec::RecordModel, Ty, algebra::Context};
use vstd::prelude::*;

verus! {
pub(crate) proof fn widening<T:RecordModel>(t:&T,x:Ty,y:Ty)
    requires canonical(t), t.valid(x),t.tag(x).widened_to(x,y),
    ensures t.valid(y),included(t,x,y),
{}

pub(crate) open spec fn admitted<T:RecordModel>(t:&T,wanted:Ty,given:Ty,c:Context,answer:Option<bool>)->bool {
    let source=t.tag(given);
    let scalar=(wanted==Ty::NEVER || t.tag(wanted).primitive()) && source.primitive();
    let direct=scalar || wanted==given || given==Ty::NEVER || wanted==Ty::DYNAMIC;
    &&& answer.is_some()==direct
    &&& answer==Some(true) ==> included(t,given,wanted)
    &&& c==Context::Storage && direct ==> answer==Some(wanted==given || given==Ty::NEVER)
    &&& c==Context::Result && numeric(t,wanted) && numeric(t,given) ==> answer==Some(included(t,given,wanted))
    &&& direct && c==Context::Inferred ==> answer==Some(wanted==given || given==Ty::NEVER ||
         wanted==Ty::DYNAMIC || wanted==Ty::NUMBER && given==Ty::INT32 || wanted==Ty::STRING && source is Literal)
    &&& c==Context::Result && (wanted==Ty::STRING && source is Literal || wanted==Ty::BOOLEAN && source is BooleanLiteral)
        ==> answer==Some(true)
}

pub(crate) proof fn member<T:RecordModel>(t:&T,x:Ty,s:Seq<Ty>,v:Ty)
    requires alternatives(t,x,s),s.contains(v),
    ensures included(t,v,x),
{}

pub(crate) proof fn covered<T:RecordModel>(t:&T,wide:Ty,narrow:Ty,s:Seq<Ty>)
    requires alternatives(t,narrow,s),
        forall|j:int| 0<=j<s.len() ==> included(t,#[trigger] s[j],wide),
    ensures included(t,narrow,wide),
{}
}
