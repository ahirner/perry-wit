use crate::laws::Order as _;
use crate::sorted::Order;
verus! {
pub(super) open spec fn known<T:RecordModel>(t:&T,s:Seq<Ty>)->bool {
    forall|i:int| 0<=i<s.len() ==> t.valid(#[trigger] s[i])
}

pub(super) open spec fn flat<T:RecordModel>(t:&T,s:Seq<Ty>)->bool {
    &&& ordered(s)
    &&& known(t,s)
    &&& forall|i:int| 0<=i<s.len() ==> !(t.tag(#[trigger] s[i]) is Union) && s[i]!=Ty::BOTTOM && s[i]!=Ty::NEVER
}

proof fn appended<T:RecordModel>(t:&T,s:Seq<Ty>,c:Ty)
    ensures denotation(t,s.push(c))==denotation(t,s).union(t.values(c)),
{
    let b=s.push(c);
    assert forall|o:Observation| #[trigger] denotation(t,b).contains(o) <==>
        denotation(t,s).contains(o) || t.values(c).contains(o) by {
        if denotation(t,b).contains(o) {
            let i=choose|i:int| 0<=i<b.len() && t.values(#[trigger] b[i]).contains(o);
            if i<s.len(){assert(b[i]==s[i]);}
        } else if denotation(t,s).contains(o) {
            let i=choose|i:int| 0<=i<s.len() && t.values(#[trigger] s[i]).contains(o);
            assert(b[i]==s[i]);
        } else if t.values(c).contains(o) {assert(b[s.len() as int]==c);}
    }
}

proof fn after_insert<T:RecordModel>(t:&T,x:Seq<Ty>,y:Seq<Ty>,c:Ty)
    requires y.to_set()==x.to_set().insert(c),
    ensures denotation(t,y)==denotation(t,x).union(t.values(c)),
{
    assert forall|o:Observation| #[trigger] denotation(t,y).contains(o) <==>
        denotation(t,x).contains(o) || t.values(c).contains(o) by {
        if denotation(t,y).contains(o) {
            let i=choose|i:int| 0<=i<y.len() && t.values(#[trigger] y[i]).contains(o);
            assert(y.to_set().contains(y[i]));
            if y[i]!=c {
                let j=x.index_of(y[i]); assert(x[j]==y[i]);
            }
        } else if denotation(t,x).contains(o) {
            let i=choose|i:int| 0<=i<x.len() && t.values(#[trigger] x[i]).contains(o);
            assert(y.to_set().contains(x[i]));assert(y.contains(x[i]));
            let j=y.index_of(x[i]); assert(y[j]==x[i]);
        } else if t.values(c).contains(o) {
            assert(y.to_set().contains(c));assert(y.contains(c));
            let j=y.index_of(c); assert(y[j]==c);
        }
    }
}

proof fn flattened_term<T:RecordModel>(t:&T,x:Seq<Ty>,y:Seq<Ty>,c:Ty)
    requires canonical(t),flat(t,x),t.valid(c),!(t.tag(c) is Union),
        if c==Ty::BOTTOM || c==Ty::NEVER {x==y} else {ordered(y) && y.to_set()==x.to_set().insert(c)},
    ensures flat(t,y),denotation(t,y)==denotation(t,x).union(t.values(c)),
{
    if c!=Ty::BOTTOM && c!=Ty::NEVER {
        after_insert(t,x,y,c);
        assert forall|i:int| 0<=i<y.len() implies t.valid(#[trigger] y[i]) && !(t.tag(y[i]) is Union)
                && y[i]!=Ty::BOTTOM && y[i]!=Ty::NEVER by {
            assert(y.to_set().contains(y[i]));
            if y[i]!=c {assert(x.contains(y[i]));let j=x.index_of(y[i]);assert(x[j]==y[i]);}
        }
    }
}
}

verus! {
spec fn present(t:Ty)->bool { t!=Ty::VOID && t!=Ty::NULL }

spec fn explicit<T:RecordModel>(t:&T,x:Seq<Ty>)->bool {
    exists |i:int| 0<=i<x.len() && t.tag(#[trigger] x[i]) is Promise
}

spec fn has_promise<T:RecordModel>(t:&T,x:Seq<Ty>)->bool {
    exists |i:int| 0<=i<x.len() && t.tag(#[trigger] x[i]).future()
}

spec fn ordinary<T:RecordModel>(t:&T,x:Seq<Ty>)->bool {
    exists |i:int| 0<=i<x.len() && present(#[trigger] x[i]) && !t.tag(x[i]).future()
}

spec fn conflict<T:RecordModel>(t:&T,x:Seq<Ty>)->bool {
    ||| has_promise(t,x) && ordinary(t,x)
    ||| exists |i:int,j:int| 0<=i<j<x.len() && t.tag(#[trigger] x[i]) is Promise && t.tag(#[trigger] x[j]) is Promise
}

impl Family {
    spec fn describes<T:RecordModel>(self,t:&T,x:Seq<Ty>)->bool {
        &&& has_promise(t,x)==(self is Promise || self is Cell)
        &&& explicit(t,x)==(self is Promise)
        &&& ordinary(t,x)==(self is Value)
    }
}

proof fn conflict_step<T:RecordModel>(t:&T,x:Seq<Ty>,ty:Ty)
    requires !conflict(t,x),
    ensures
        explicit(t,x.push(ty))==(explicit(t,x) || t.tag(ty) is Promise),
        has_promise(t,x.push(ty))==(has_promise(t,x) || t.tag(ty).future()),
        ordinary(t,x.push(ty))==(ordinary(t,x) || (present(ty) && !t.tag(ty).future())),
        conflict(t,x.push(ty))==(has_promise(t,x) && present(ty) && !t.tag(ty).future() ||
            ordinary(t,x) && t.tag(ty).future() || explicit(t,x) && t.tag(ty) is Promise),
{
    let y=x.push(ty);
    assert(y[x.len() as int]==ty);

    if has_promise(t,x) {
        let i=choose |i:int| 0<=i<x.len() && t.tag(#[trigger] x[i]).future();
        assert(y[i]==x[i]);
    }
    if ordinary(t,x) {
        let i=choose |i:int| 0<=i<x.len() && present(#[trigger] x[i]) && !t.tag(x[i]).future();
        assert(y[i]==x[i]);
    }
    if explicit(t,x) {
        let i=choose |i:int| 0<=i<x.len() && t.tag(#[trigger] x[i]) is Promise;
        assert(y[i]==x[i]);
    }
}
}

verus! {
struct Cap {
    number:Ty,
    patterns:Option<RegexShape>,
    rest:ISet<Observation>,
}

impl Cap {
    spec fn permits<T:RecordModel>(self,t:&T) -> ISet<Observation> {
        ISet::new(|v:Observation| match v {
            Observation::Number(_)=>t.values(self.number).contains(v),
            Observation::Regex(..)=>regex(self.patterns).contains(v),
            _=>self.rest.contains(v),
        })
    }
}

spec fn least<T:RecordModel>(t:&T,a:ISet<Observation>,b:ISet<Observation>)->bool {
    &&& a.subset_of(b)
    &&& forall|u:Cap| numeric(t,u.number) && a.subset_of(#[trigger] u.permits(t)) ==> b.subset_of(u.permits(t))
}

proof fn carry<T:RecordModel>(t:&T,x:ISet<Observation>,y:ISet<Observation>,z:ISet<Observation>)
    requires least(t,x,y),
    ensures least(t,x.union(z),y.union(z)),
{}

impl Scalars {
    spec fn valid<T:RecordModel>(self,t:&T)->bool {
        &&& numeric(t,self.number)
        &&& t.valid(self.boolean)
        &&& self.boolean==Ty::NEVER || t.tag(self.boolean) is Boolean || t.tag(self.boolean) is BooleanLiteral
    }

    spec fn values<T:RecordModel>(self,t:&T)->ISet<Observation> {
        t.values(self.number).union(t.values(self.boolean)).union(regex(self.regex))
    }
}

proof fn rounded<T:RecordModel>(t:&T,a:Ty,b:Ty,c:Ty)
    requires canonical(t),numeric(t,a),numeric(t,b),hull(t,a,b,c),
    ensures least(t,t.values(a).union(t.values(b)),t.values(c)),
{
    let x=t.values(a).union(t.values(b));
    assert forall|u:Cap| numeric(t,u.number) && x.subset_of(#[trigger] u.permits(t))
        implies t.values(c).subset_of(u.permits(t)) by {
        assert forall|v:Observation| #[trigger] t.values(a).contains(v) implies t.values(u.number).contains(v) by {
            assert(x.contains(v));
        }
        assert forall|v:Observation| #[trigger] t.values(b).contains(v) implies t.values(u.number).contains(v) by {
            assert(x.contains(v));
        }
        assert(a.le(t,u.number) && b.le(t,u.number));
    }
}

proof fn patterns<T:RecordModel>(t:&T,s:Scalars,b:RegexShape,c:Option<RegexShape>)
    requires crate::laws::least((),s.regex,Some(b),c),
    ensures least(t,s.values(t).union(regex(Some(b))),Scalars{regex:c,..s}.values(t)),
{
    let x=regex(s.regex).union(regex(Some(b)));
    assert forall|u:Cap| numeric(t,u.number) && x.subset_of(#[trigger] u.permits(t))
        implies regex(c).subset_of(u.permits(t)) by {
        if let Some(a)=s.regex {for_shape(t,a,u);}
        for_shape(t,b,u);
        assert(s.regex.le((),u.patterns));
    }
    carry(t,x,regex(c),t.values(s.number).union(t.values(s.boolean)));
}

proof fn for_shape<T:RecordModel>(t:&T,a:RegexShape,u:Cap)
    requires regex(Some(a)).subset_of(u.permits(t)),
    ensures Some(a).le((),u.patterns),
{
    let g=a.global.unwrap_or(false);
    let z=a.captures.unwrap_or((0,false));
    let v=Observation::Regex(0,g,z.0,z.1);
    assert(u.permits(t).contains(v));
    if a.global.is_none() {
        let w=Observation::Regex(0,!g,z.0,z.1);
        assert(u.permits(t).contains(w));
    }
    if a.captures.is_none() {
        let w=Observation::Regex(0,g,z.0,!z.1);
        assert(u.permits(t).contains(w));
    }
}

proof fn truth<T:RecordModel>(t:&T,a:Ty,b:Ty)
    requires canonical(t),t.valid(a),t.valid(b), a!=b,
        t.tag(a) is Boolean || t.tag(a) is BooleanLiteral,
        t.tag(b) is Boolean || t.tag(b) is BooleanLiteral,
    ensures t.values(a).union(t.values(b)) == t.values(Ty::BOOLEAN),
{}
}

verus! {
spec fn processed<T:RecordModel>(t:&T,x:Seq<Ty>,s:Scalars,kept:Seq<Ty>)->bool {
    &&& s.valid(t)
    &&& flat(t,kept)
    &&& least(t,denotation(t,x),denotation(t,kept).union(s.values(t)))
}

spec fn reduced<T:RecordModel>(t:&T,x:Seq<Ty>,y:Seq<Ty>,out:Reduction)->bool {
    match out {
        Reduction::Top(ty)=> t.valid(ty) && t.values(ty)==ISet::full()
            && (ty==Ty::OPEN && x.contains(Ty::OPEN) || ty==Ty::DYNAMIC && !x.contains(Ty::OPEN)
                && (x.contains(Ty::DYNAMIC) || conflict(t,x))),
        Reduction::Grouped(s)=> processed(t,x,s,y) && !x.contains(Ty::OPEN)
            && !x.contains(Ty::DYNAMIC) && !conflict(t,x),
    }
}

proof fn reduction_step<T:RecordModel>(t:&T,x:Seq<Ty>,s:Scalars,y:Seq<Ty>,c:Ty,g:Option<Scalars>)
    requires processed(t,x,s,y),t.valid(c),!(t.tag(c) is Union),c!=Ty::BOTTOM,c!=Ty::NEVER,
        forall|i:int| 0<=i<y.len() ==> #[trigger] y[i].0<c.0,
        g.is_some() ==> g.unwrap().valid(t) && least(t,s.values(t).union(t.values(c)),g.unwrap().values(t)),
    ensures processed(t,x.push(c),g.unwrap_or(s),if g.is_some(){y}else{y.push(c)}),
{
    appended(t,x,c);
    appended(t,y,c);
    carry(t,denotation(t,x),denotation(t,y).union(s.values(t)),t.values(c));
    if g.is_some() {
        let q=g.unwrap().values(t);
        carry(t,s.values(t).union(t.values(c)),q,denotation(t,y));
    } else {
        assert forall|i:int,j:int| 0<=i<j<y.push(c).len() implies
            #[trigger] y.push(c)[i].0 < #[trigger] y.push(c)[j].0 by {
            if j<y.len() {
                assert(y[i].ordinal()<y[j].ordinal());
            }
        }
    }
}

proof fn entails_conflict<T:RecordModel>(t:&T,x:Seq<Ty>,z:Seq<Ty>)
    requires x.is_prefix_of(z), conflict(t,x),
    ensures conflict(t,z),
{
    if has_promise(t,x) && ordinary(t,x) {
        let i=choose|i:int| 0<=i<x.len() && t.tag(#[trigger] x[i]).future();
        let j=choose|j:int| 0<=j<x.len() && present(#[trigger] x[j]) && !t.tag(x[j]).future();
    } else {
        let (i,j)=choose |i:int,j:int| 0<=i<j<x.len() && t.tag(#[trigger] x[i]) is Promise && t.tag(#[trigger] x[j]) is Promise;
    }
}
}

verus! {
pub(super) closed spec fn normalized<T:RecordModel>(t:&T,x:Seq<Ty>,v:ISet<Observation>)->bool {
    &&& denotation(t,x).subset_of(v)
    &&& !conflict(t,x) ==> least(t,denotation(t,x),v)
}

proof fn stable_members<T:RecordModel>(t:&T,z:&T,x:Seq<Ty>)
    requires extends(t,z),known(t,x),
    ensures known(z,x),denotation(t,x)==denotation(z,x),
{}
}

verus! {
pub(super) closed spec fn compressed<T:RecordModel>(t:&T,z:&T,members:Seq<Ty>,out:Ty)->bool {
    exists |m:T,x:Seq<Ty>| extends(t,&m) && extends(&m,z) && #[trigger] flat(&m,x)
        && denotation(&m,x)==denotation(t,members) && normalized(&m,x,z.values(out))
}
}
