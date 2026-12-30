use vstd::prelude::*;
verus! {
use crate::fact::{Fact,Facts,Use,interaction,solution,closed};
use crate::member::{Key,Port};
use crate::{Slot,TypeTable};

pub(super) type Rename=spec_fn(Slot)->Slot;
impl Fact {
    spec fn sink(self)->Slot {
        match self {
            Self::Publish(i,_)|Self::Declare(i,..)=>i,
            Self::Site(a)=>a.at(),
            Self::Consume(_,Use::Copy(j)|Use::Resume(_,j)|Use::Resolve(_,j)|Use::Callable(j)|Use::Builtin(_,j)|Use::Unary(_,j)|Use::Binary(_,_,j))=>j,
            Self::Consume(_,Use::Select(_,_,p)|Use::Name(_,_,p))=>p.slot(),
        }
    }

    /// The quotient never renames a heap identity.
    spec fn rename(self,q:Rename)->Self {
        let port=|p:Port<Slot>| match p { Port::Read(i)=>Port::Read(q(i)), Port::Write(i)=>Port::Write(q(i)) };
        match self {
            Self::Publish(i,d)=>Self::Publish(q(i),d),
            Self::Declare(i,p,k)=>Self::Declare(q(i),p,k),
            Self::Site(a)=>Self::Site(crate::member::Access{port:port(a.port),..a}),
            Self::Consume(i,u)=>Self::Consume(q(i),match u {
                Use::Copy(j)=>Use::Copy(q(j)),
                Use::Resume(p,j)=>Use::Resume(p,q(j)),
                Use::Resolve(o,j)=>Use::Resolve(o,q(j)),
                Use::Callable(j)=>Use::Callable(q(j)),
                Use::Builtin(p,j)=>Use::Builtin(p,q(j)),
                Use::Binary(op,r,j)=>Use::Binary(op,q(r),q(j)),
                Use::Unary(op,j)=>Use::Unary(op,q(j)),
                Use::Select(k,p,d)=>Use::Select(match k {Key::Computed(j)=>Key::Computed(q(j)),_=>k},p,port(d)),
                Use::Name(o,p,d)=>Use::Name(o,p,port(d)),
            })
        }
    }
}

pub(super) closed spec fn project(w:Facts,q:Rename)->Facts { w.map(|f:Fact|f.rename(q)) }

proof fn forward(t:&TypeTable,q:Rename,x:Fact,y:Fact,f:Fact)
    requires interaction(t,x,y,f)
    ensures interaction(t,x.rename(q),y.rename(q),f.rename(q))
{}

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
            forall |d:crate::fact::Datum| #[trigger] w.contains(Fact::Publish(j,d)) ==> w.contains(arrive(i,d)))
}
spec fn arrive(i:Slot,d:crate::fact::Datum)->Fact {
    match d {
        crate::fact::Datum::Value(_)=>Fact::Publish(i,d),
        crate::fact::Datum::Descriptor(p,k)=>Fact::Declare(i,p,k),
    }
}
spec fn compatible(s:Facts,w:Facts,q:Rename)->bool {
    forall |x:Fact| #[trigger] project(s,q).contains(x) ==> admits(w,q,x)
}
proof fn recover(t:&TypeTable,q:Rename,w:Facts,x:Fact,y:Fact,z:Fact,i:Slot)
    requires closed(t,w),interaction(t,x,y,z),admits(w,q,x),admits(w,q,y),q(i)==z.sink()
    ensures represented(w,q,z,i)
{
    let (a,b)=if x is Publish || (x matches Fact::Site(s) && s.port is Write) {(x,y)} else {(y,x)};
    assert(z.sink()==b.sink());
    if !copyable(w,q).contains(b) {
        let k=match b {Fact::Consume(k,_)=>k,_=>i};
        let j=choose |j:Slot| #[trigger] q(j)==k && forall |d:crate::fact::Datum|
            #[trigger] w.contains(Fact::Publish(j,d)) ==> w.contains(arrive(i,d));
        assert(represented(w,q,a,j));
        let f=choose |f:Fact| w.contains(f) && f.rename(q)==a && f.sink()==j;
        if let Fact::Publish(_,d)=f {
            assert(w.contains(arrive(i,d)));
            assert(arrive(i,d).rename(q)==z && arrive(i,d).sink()==i);
        }
        return;
    }
    assert(represented(w,q,b,i));
    let g=choose |g:Fact| w.contains(g) && g.rename(q)==b && g.sink()==i;
    let j=match g {Fact::Consume(k,_)|Fact::Declare(k,..)=>k,_=>a.sink()};
    assert(q(j)==a.sink());
    assert(represented(w,q,a,j));
    let f=choose |f:Fact| w.contains(f) && f.rename(q)==a && f.sink()==j;
    let orient=|p:Port<Slot>|if p is Read {Port::Read(i)} else {Port::Write(i)};
    let r=match z {
        Fact::Publish(_,d)=>Fact::Publish(i,d),
        Fact::Declare(_,p,k)=>Fact::Declare(i,p,k),
        Fact::Site(s)=>Fact::Site(crate::member::Access{port:orient(s.port),..s}),
        Fact::Consume(_,Use::Copy(_))=>Fact::Consume(j,Use::Copy(i)),
        Fact::Consume(_,Use::Unary(op,_))=>match g {
            Fact::Consume(_,Use::Binary(_,k,_))=>Fact::Consume(k,Use::Unary(op,i)),
            _=>z,
        },
        Fact::Consume(_,Use::Name(o,p,d))=>match g {
            Fact::Consume(_,Use::Select(Key::Computed(k),..))=>Fact::Consume(k,Use::Name(o,p,orient(d))),
            _=>z,
        },
        _=>z,
    };
    assert(interaction(t,f,g,r));
    assert(w.contains(r));
    assert(r.rename(q)==z && r.sink()==i);
}

spec fn reflects(t:&TypeTable,q:Rename,s:Facts,w:Facts,z:Facts)->bool {
    &&& project(w,q)<=z
    &&& project(w,q)==z <==> closed(t,project(w,q))
    &&& project(s,q)<=copyable(s,q) ==> compatible(s,w,q) && z<=copyable(w,q)
    &&& compatible(s,w,q) ==> {
        &&& project(w,q)==z
        &&& forall |i:Slot,d:crate::fact::Datum| #[trigger] w.contains(Fact::Publish(i,d)) <==> z.contains(Fact::Publish(q(i),d))
    }
}
proof fn quotient(t:&TypeTable,q:Rename,s:Facts,w:Facts,z:Facts)
    requires solution(t,s,w),solution(t,project(s,q),z)
    ensures reflects(t,q,s,w,z)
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
        assert(f.sink()==x.sink() || f.sink()==y.sink());
        assert forall |i:Slot| #[trigger] q(i)==f.sink() implies represented(w,q,f,i) by {
            recover(t,q,w,x,y,f,i);
        }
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

#[verifier::opaque]
pub(super) closed spec fn sound(t:&TypeTable,s:Facts,w:Facts)->bool {
    forall |q:Rename,a:Facts,x:Facts| #![trigger project(a,q), solution(t,a,x)]
        project(a,q)==s && solution(t,a,x) ==> reflects(t,q,a,x,w)
}
pub(super) proof fn preserve(t:&TypeTable,s:Facts,w:Facts)
    requires solution(t,s,w)
    ensures sound(t,s,w)
{
    reveal(sound);
    assert forall |q:Rename,a:Facts,x:Facts| #![trigger project(a,q), solution(t,a,x)]
        project(a,q)==s && solution(t,a,x) implies reflects(t,q,a,x,w) by {quotient(t,q,a,x,w);}
}
}
