use crate::absence::{null,undefined};

verus! {
spec fn indirect<T:RecordModel>(t:&T,x:Ty)->bool {
    !t.tag(x).primitive() && !matches!(t.tag(x),Form::Void|Form::Null|Form::Never|Form::Symbol)
}
pub(super) closed spec fn references<T:RecordModel>(t:&T,x:Seq<Ty>,n:nat)->bool {
    exists|i:int| 0<=i<n && indirect(t,#[trigger] x[i])
}
spec fn functions<T:RecordModel>(t:&T,x:Seq<Ty>,n:nat)->bool {
    exists|i:int| 0<=i<n && t.tag(#[trigger] x[i]) is Func
}
spec fn has(x:Seq<Ty>,n:nat,y:Ty)->bool {
    exists|i:int| 0<=i<n && #[trigger] x[i]==y
}
impl Contents {
    spec fn describes<T:RecordModel>(self,t:&T,x:Seq<Ty>,n:nat)->bool {
        &&& self.reference==references(t,x,n)
        &&& self.function==functions(t,x,n)
        &&& null(self.absent)==has(x,n,Ty::NULL)
        &&& undefined(self.absent)==has(x,n,Ty::VOID)
    }

    proof fn including<T:RecordModel>(self,t:&T,x:Seq<Ty>,i:int)
        requires 0<=i<x.len(),self.describes(t,x,i as nat),
        ensures
           references(t,x,(i+1) as nat)==(self.reference||indirect(t,x[i])),
           functions(t,x,(i+1) as nat)==(self.function||t.tag(x[i]) is Func),
           has(x,(i+1) as nat,Ty::NULL)==(null(self.absent)||x[i]==Ty::NULL),
           has(x,(i+1) as nat,Ty::VOID)==(undefined(self.absent)||x[i]==Ty::VOID),
    {}
}
}
