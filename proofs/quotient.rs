use vstd::prelude::*;
verus! {
use crate::fact::{Fact,Facts,Use,arrival,interaction,solution,closed};
use crate::member::{Key,Port};
use crate::{Slot,TypeTable};

pub(super) type Rename=spec_fn(Slot)->Slot;
impl Fact {
    pub(super) open spec fn sink(self)->Slot {
        match self {
            Self::Publish(i,_)|Self::Declare(i,..)=>i,
            Self::Site(a)=>a.at(),
            Self::Consume(_,u)=>u.output(),
        }
    }

    pub(super) open spec fn operand(self,fallback:Slot)->Slot {
        match self {
            Self::Consume(_,Use::Binary(_,r,_)|Use::Select(_,Key::Computed(r),..)|Use::Capability(_,_,r,..))=>r,
            _=>fallback,
        }
    }

    /// The next input and the destination can alias after projection.
    spec fn bind(self,q:Rename,sink:Slot)->Self {
        let port=|p:Port<Slot>| if p is Read {Port::Read(sink)} else {Port::Write(sink)};
        match self {
            Self::Publish(_,d)=>Self::Publish(sink,d),
            Self::Declare(_,p,k)=>Self::Declare(sink,p,k),
            Self::Site(a)=>Self::Site(crate::member::Access{port:port(a.port),..a}),
            Self::Consume(i,u)=>Self::Consume(q(i),match u {
                Use::Copy(_)=>Use::Copy(sink),
                Use::Resume(p,_)=>Use::Resume(p,sink),
                Use::Resolve(o,_)=>Use::Resolve(o,sink),
                Use::Callable(_,test)=>Use::Callable(sink,test),
                Use::Builtin(p,_)=>Use::Builtin(p,sink),
                Use::Binary(op,r,_)=>Use::Binary(op,q(r),sink),
                Use::Unary(op,_)=>Use::Unary(op,sink),
                Use::Capability(g,c,j,p,d)=>Use::Capability(g,c,q(j),p,port(d)),
                Use::Select(g,k,p,d)=>Use::Select(g,match k {Key::Computed(j)=>Key::Computed(q(j)),_=>k},p,port(d)),
                Use::Name(g,o,p,d)=>Use::Name(g,o,p,port(d)),
            })
        }
    }
    spec fn rename(self,q:Rename)->Self { self.bind(q,q(self.sink())) }
}

pub(super) closed spec fn project(w:Facts,q:Rename)->Facts { w.map(|f:Fact|f.rename(q)) }

proof fn forward(t:&TypeTable,q:Rename,x:Fact,y:Fact,f:Fact)
    requires interaction(t,x,y,f)
    ensures interaction(t,x.rename(q),y.rename(q),f.rename(q))
{
    reveal(crate::fact::interaction);
}

spec fn represented(w:Facts,q:Rename,x:Fact,i:Slot)->bool {
    exists |a:Fact| #[trigger] w.contains(a) && a.rename(q)==x && a.sink()==i
}
/// Every occurrence of a destination has the same incoming generators after renaming.
pub(super) closed spec fn copyable(w:Facts,q:Rename)->Facts {
    ISet::new(|x:Fact|q(x.sink())==x.sink() && forall |i:Slot| #[trigger] q(i)==x.sink() ==> represented(w,q,x,i))
}
/// A recursive entry may have a different caller from its back edge.
/// The incoming copy need only transport observations already valid at that visit.
spec fn admits(w:Facts,q:Rename,x:Fact)->bool {
    copyable(w,q).contains(x) || (x matches Fact::Consume(k,Use::Copy(h)) && q(h)==h &&
        forall |i:Slot| #[trigger] q(i)==h ==> exists |j:Slot| #[trigger] q(j)==k &&
            forall |d:crate::fact::Datum| #[trigger] w.contains(Fact::Publish(j,d)) ==> w.contains(arrival(i,d)))
}
spec fn compatible(s:Facts,w:Facts,q:Rename)->bool {
    forall |x:Fact| #[trigger] project(s,q).contains(x) ==> admits(w,q,x)
}
proof fn recover(t:&TypeTable,q:Rename,w:Facts,x:Fact,y:Fact,z:Fact)
    requires closed(t,w),interaction(t,x,y,z),admits(w,q,x),admits(w,q,y)
    ensures copyable(w,q).contains(z)
{
    reveal(crate::fact::interaction);
    let (a,b)=if x is Publish || (x matches Fact::Site(s) && s.port is Write) {(x,y)} else {(y,x)};
    assert(z.sink()==b.sink());
    assert forall |i:Slot| #[trigger] q(i)==z.sink() implies represented(w,q,z,i) by {
        if !copyable(w,q).contains(b) {
            let k=match b {Fact::Consume(k,_)=>k,_=>i};
            let j=choose |j:Slot| #[trigger] q(j)==k && forall |d:crate::fact::Datum|
                #[trigger] w.contains(Fact::Publish(j,d)) ==> w.contains(arrival(i,d));
            assert(represented(w,q,a,j));
            let f=choose |f:Fact| w.contains(f) && f.rename(q)==a && f.sink()==j;
            if let Fact::Publish(_,d)=f {
                assert(w.contains(arrival(i,d)));
                assert(arrival(i,d).rename(q)==z && arrival(i,d).sink()==i);
            }
        } else {
            assert(represented(w,q,b,i));
            let g=choose |g:Fact| w.contains(g) && g.rename(q)==b && g.sink()==i;
            let j=match g {Fact::Consume(k,_)|Fact::Declare(k,..)=>k,_=>a.sink()};
            assert(q(j)==a.sink());
            assert(represented(w,q,a,j));
            let f=choose |f:Fact| w.contains(f) && f.rename(q)==a && f.sink()==j;
            let r=z.bind(|_|g.operand(j),i);
            assert(interaction(t,f,g,r));
            assert(w.contains(r));
            assert(r.rename(q)==z && r.sink()==i);
        }
    }
}

pub(super) closed spec fn reflects(t:&TypeTable,q:Rename,s:Facts,w:Facts,z:Facts)->bool {
    &&& project(w,q)<=z
    &&& project(w,q)==z <==> closed(t,project(w,q))
    &&& project(s,q)<=copyable(s,q) ==> compatible(s,w,q) && z<=copyable(w,q)
    &&& compatible(s,w,q) ==> {
        &&& project(w,q)==z
        &&& forall |i:Slot,d:crate::fact::Datum| #[trigger] w.contains(Fact::Publish(i,d)) <==> z.contains(Fact::Publish(q(i),d))
    }
}
pub(super) broadcast proof fn quotient(t:&TypeTable,q:Rename,s:Facts,w:Facts,z:Facts)
    requires solution(t,s,w),solution(t,project(s,q),z)
    ensures #[trigger] reflects(t,q,s,w,z)
{
    let pre=ISet::new(|f:Fact|z.contains(f.rename(q)));
    assert forall |f:Fact| #[trigger] s.contains(f) implies pre.contains(f) by {
        assert(project(s,q).contains(f.rename(q)));
    }
    assert forall |x:Fact,y:Fact,f:Fact| pre.contains(x) && pre.contains(y) &&
        #[trigger] interaction(t,x,y,f) implies pre.contains(f) by {forward(t,q,x,y,f);}
    assert(s<=pre);assert(closed(t,pre));assert(w<=pre);
    assert(project(w,q)<=z);
    if closed(t,project(w,q)) {
        assert(project(s,q)<=project(w,q));
        assert(z<=project(w,q));assert(z =~= project(w,q));
    }
    if project(s,q)<=copyable(s,q) {
        assert(project(s,q)<=copyable(w,q));
        assert(compatible(s,w,q));
    }
    if !compatible(s,w,q) {return;}
    let b=copyable(w,q).union(project(s,q));
    assert(project(s,q)<=b);
    assert forall |x:Fact,y:Fact,f:Fact| b.contains(x) && b.contains(y) &&
        #[trigger] interaction(t,x,y,f) implies b.contains(f) by {
        recover(t,q,w,x,y,f);
    }
    assert(closed(t,b));assert(z<=b);
    assert forall |f:Fact| #[trigger] b.contains(f) implies project(w,q).contains(f) by {
        if copyable(w,q).contains(f) {assert(represented(w,q,f,f.sink()));}
    }
    assert(z =~= project(w,q));
    assert forall |i:Slot,d:crate::fact::Datum| #[trigger] w.contains(Fact::Publish(i,d)) <==> z.contains(Fact::Publish(q(i),d)) by {
        if z.contains(Fact::Publish(q(i),d)) { assert(represented(w,q,Fact::Publish(q(i),d),i)); }
    }
}
}
