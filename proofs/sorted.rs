verus! {
pub(crate) trait Order:Copy {
    spec fn ordinal(self)->int;
}
pub(crate) trait Unique:Order {
    proof fn injective(self,other:Self)
        requires self.ordinal()==other.ordinal(),
        ensures self==other;
}

impl Order for super::Ty {
    open spec fn ordinal(self)->int {self.0 as int}
}
impl Unique for super::Ty {
    proof fn injective(self,other:Self) {}
}

pub(crate) trait Entries<T>: Sized {
    spec fn contents(&self)->Seq<T>;
}
impl<T> Entries<T> for Vec<T> {
    open spec fn contents(&self)->Seq<T> { self@ }
}

pub(crate) open spec fn ordered<T:Order>(x:Seq<T>)->bool {
    forall|i:int,j:int| #![trigger x[i],x[j]] #![trigger x[i].ordinal(),x[j].ordinal()]
        0<=i<j<x.len() ==> x[i].ordinal()<x[j].ordinal()
}

pub(crate) proof fn append<T:Order>(x:Seq<T>,v:T)
    requires ordered(x), x.len()>0 ==> x.last().ordinal()<v.ordinal(),
    ensures ordered(x.push(v)),x.push(v).to_set()==x.to_set().insert(v),x.push(v).no_duplicates(),
{
    if x.len()>0 {assert(x.last()==x[x.len()-1]);}
    assert(ordered(x.push(v)));
    x.lemma_push_to_set_commute(v);
}

pub(crate) open spec fn cut<T:Order>(v:Seq<T>,mid:int,i:int)->bool {
    &&& 0<=i<=v.len()
    &&& forall|j:int|0<=j<i ==> #[trigger] v[j].ordinal()<mid
    &&& forall|j:int|i<=j<v.len() ==> mid<=#[trigger] v[j].ordinal()
}

pub(crate) open spec fn registered<T:Order>(a:Seq<T>,b:Seq<T>,v:T,i:usize)->bool {
    &&& ordered(b) && i<b.len() && b[i as int]==v
    &&& b.to_set()==a.to_set().insert(v)
    &&& if a.contains(v) {b==a} else {b==a.insert(i as int,v)}
}

pub(crate) proof fn positioned<T:Order>(a:Seq<T>,i:int,v:T)
    requires ordered(a), 0<=i<=a.len()<=usize::MAX,
        forall|j:int| 0<=j<i ==> #[trigger] a[j].ordinal()<v.ordinal(),
        forall|j:int| i<=j<a.len() ==> v.ordinal()<#[trigger] a[j].ordinal(),
    ensures registered(a,a.insert(i,v),v,i as usize),!a.contains(v),
{
    let left=a.take(i);
    let right=a.skip(i);
    a.insert_ensures(i,v);
    assert(left+right==a);
    assert(left.push(v)+right==a.insert(i,v));
    left.lemma_push_to_set_commute(v);
    vstd::seq_lib::seq_to_set_distributes_over_add(left,right);
    vstd::seq_lib::seq_to_set_distributes_over_add(left.push(v),right);
    assert(a.insert(i,v).to_set() =~= a.to_set().insert(v));
}

proof fn found<T:Unique>(a:Seq<T>,i:usize,v:T)
    requires ordered(a),i<a.len(),a[i as int].ordinal()==v.ordinal(),
    ensures a.contains(v),registered(a,a,v,i),
{
    a[i as int].injective(v);
    crate::coverage::present(a,i as int);
}

proof fn begins<T:Order>(x:Seq<T>,y:Seq<T>,n:nat)
    requires ordered(x),ordered(y),x.to_set()==y.to_set(),n<=x.len(),
    ensures n<=y.len(),forall|i:int|0<=i<n ==> #[trigger] x[i]==y[i],
    decreases n,
{
    if n>0 {
        let i=n-1;
        begins(x,y,i as nat);
        assert(x.to_set().contains(x[i]));
        let j=y.index_of(x[i]);
        if j<i {assert(x[j]==y[j]);}
        assert(x.to_set().contains(y[i]));
        let k=x.index_of(y[i]);
        if k<i {assert(x[k]==y[k]);}
    }
}

pub(crate) proof fn canonical<T:Order>(x:Seq<T>,y:Seq<T>)
    requires ordered(x),ordered(y),x.to_set()==y.to_set(),
    ensures x==y,
{
    begins(x,y,x.len());
    begins(y,x,y.len());
}
}
