verus! {
pub(super) open spec fn located(f: Seq<ObjectProp>, name: NameId, found: Option<usize>) -> bool {
    match found { Some(i) => i < f.len() && f[i as int].name == name, None => forall |j: int| 0 <= j < f.len() ==> #[trigger] f[j].name != name }
}
}
use crate::adapters::ordered;
use vstd::std_specs::hash::hash_map_inv;
verus! {
broadcast use {Seq::<_>::to_set_ensures,Seq::<_>::lemma_take_any_succ,Seq::<_>::lemma_take_len};
type Fields=Seq<ObjectProp>;
type Rows=Seq<PropertiesId>;
impl Columns {
    pub(crate) closed spec fn valid(self)->bool {
        let m=self.positions@;
        &&& hash_map_inv(&self.positions)
        &&& forall |j:int| 0<=j<self.fields@.len() ==> {
            let c=#[trigger] self.fields@[j];
            m.contains_key(c.name.at()) && m[c.name.at()]==j && c.required_through==1 && ordered(c.alternatives@)
        }
        &&& forall |n:NameId| #[trigger] m.contains_key(n.at()) ==> m[n.at()]<self.fields@.len() && self.fields@[m[n.at()] as int].name==n
    }
    pub(crate) closed spec fn has(self,n:NameId)->bool { self.positions@.contains_key(n.at()) }
    pub(crate) closed spec fn values(self,n:NameId)->ISet<Ty> {
        if self.has(n) {self.fields@[self.positions@[n.at()] as int].alternatives@.to_set().to_iset()} else {ISet::empty()}
    }
    pub(crate) open spec fn initial(self,s:Fields)->bool {
        &&& self.valid()
        &&& forall |n| #![trigger self.has(n)] #![trigger self.values(n)] self.has(n)==s.any(|x:ObjectProp|x.name==n) && self.values(n)==ISet::<Ty>::empty()
    }
}
impl Record {
    pub(crate) closed spec fn exact(self,keys:spec_fn(NameId)->bool,terms:spec_fn(NameId)->ISet<Ty>)->bool {
        &&& forall |n| #[trigger] keys(n) == self.fields@.any(|c:Column|c.name==n)
        &&& forall |j:int| 0<=j<self.fields@.len() ==> {
            let c=#[trigger] self.fields@[j];
            !self.missing(j) && c.alternatives@.to_set().to_iset()==terms(c.name)
        }
    }
    pub(crate) closed spec fn width(self)->nat {self.fields@.len()}
    pub(crate) closed spec fn missing(self,i:int)->bool { self.fields@[i].required_through<self.rows }
}
spec fn present(s:Fields,k:NameId)->bool {s.any(|x:ObjectProp|x.name==k)}
spec fn frozen(s:Fields,k:NameId)->bool {s.any(|x:ObjectProp|x.name==k && x.readonly)}
spec fn needed(s:Fields,k:NameId)->bool {s.any(|x:ObjectProp|x.name==k && !x.optional)}
impl TypeTable {
    spec fn yields(&self,s:Fields,k:NameId,t:Ty)->bool {
        s.any(|x:ObjectProp|x.name==k && self.atoms(x.ty).to_set().contains(t))
    }
    spec fn column(&self,r:Rows,s:Fields,k:NameId,terms:Seq<Ty>,readonly:bool,count:usize)->bool {
        let absent=r.any(|p:PropertiesId|!needed(self.data.props(p),k));
        &&& count<=r.len()+1
        &&& (count<r.len())==absent
        &&& (count>r.len())==(!absent && needed(s,k))
        &&& readonly==(frozen(s,k)||r.any(|p:PropertiesId|frozen(self.data.props(p),k)))
        &&& ordered(terms)
        &&& forall |t:Ty| #[trigger] terms.to_set().contains(t) <==>
            self.yields(s,k,t)||r.any(|p:PropertiesId|self.yields(self.data.props(p),k,t))
    }
    spec fn columns(&self,r:Rows,s:Fields,mode:Input,m:Map<usize,usize>,v:Seq<Column>)->bool {
        &&& forall |i:int| 0<=i<v.len() ==> {
            let k=(#[trigger] v[i]).name.at();
            m.contains_key(k) && m[k]==i
        }
        &&& forall |k:NameId| {
            let seen=#[trigger] m.contains_key(k.at());
            let j=m[k.at()] as int;
            &&& seen == (present(s,k)||r.any(|p:PropertiesId|present(self.data.props(p),k)))
            &&& seen ==> j<v.len() && v[j].name==k
            &&& if seen {
                let c=v[j];
                match mode {
                    Input::Keys=> c.required_through==1 && ordered(c.alternatives@) && c.alternatives@.len()==0 && !c.readonly,
                    Input::Types=>self.column(r,s,k,c.alternatives@,c.readonly,c.required_through),
                }
            } else {mode is Types ==> self.column(r,s,k,seq![],false,0)}
        }
    }
    pub(crate) closed spec fn product(&self,r:Rows,out:Record)->bool {
        out.rows==r.len() && exists |m:Map<usize,usize>| #[trigger] self.columns(r,seq![],Input::Types,m,out.fields@)
    }

    /// The continuation can observe any remaining path through recursive field types.
    proof fn projection<A>(&self,r:Rows,out:Record,i:int,next:spec_fn(ISet<Ty>)->A)
        requires self.product(r,out),0<=i<out.fields@.len()
        ensures ({
            let c=out.fields@[i];
            let original=ISet::new(|t:Ty|r.any(|p:PropertiesId|self.yields(self.data.props(p),c.name,t)));
            &&& out.missing(i)==r.any(|p:PropertiesId|!needed(self.data.props(p),c.name))
            &&& next(c.alternatives@.to_set().to_iset())==next(original)
        })
    {
        let m=choose |m:Map<usize,usize>|self.columns(r,seq![],Input::Types,m,out.fields@);
        let c=out.fields@[i];
        assert(m.contains_key(c.name.at()));
        assert(c.alternatives@.to_set().to_iset() =~=
            ISet::new(|t:Ty|r.any(|p:PropertiesId|self.yields(self.data.props(p),c.name,t))));
    }
}
}
