use crate::adapters::ordered;
use vstd::std_specs::hash::hash_map_inv;
verus! {
broadcast use {Seq::<_>::to_set_ensures,Seq::<_>::lemma_take_any_succ,Seq::<_>::lemma_take_len};
pub(crate) type Profile=(Set<Ty>,ISet<Option<Child>>);
pub(crate) open spec fn empty()->Profile {
    (Set::empty(),ISet::new(|_:Option<Child>|true))
}
pub(crate) open spec fn join(a:Profile,b:Set<Ty>,child:Option<Child>)->Profile {
    (a.0.union(b),ISet::new(|c:Option<Child>|a.1.contains(c) && c is Some && child==c))
}
impl Cell {
    pub(crate) closed spec fn valid(&self)->bool { ordered(self.alternatives@) }
}
impl View for Cell {
    type V=Profile;
    closed spec fn view(&self)->Profile {
        (self.alternatives@.to_set(),ISet::new(|c:Option<Child>|self.alternatives@.len()==0 || (c is Some && self.child==c)))
    }
}
type Fields=Seq<ObjectProp>;
type Rows=Seq<PropertiesId>;
spec fn indexed(v:Seq<Column>,m:Map<usize,usize>)->bool {
    &&& forall |j:int| 0<=j<v.len() ==> {let k=(#[trigger] v[j]).name.at(); m.contains_key(k) && m[k]==j}
    &&& forall |n:NameId| #[trigger] m.contains_key(n.at()) ==> m[n.at()]<v.len() && v[m[n.at()] as int].name==n
}
impl Column {
    pub(crate) closed spec fn key(self)->NameId { self.name }
}
impl Columns {
    pub(crate) closed spec fn valid(self)->bool {
        hash_map_inv(&self.positions) && indexed(self.fields@,self.positions@) &&
        forall |j:int| 0<=j<self.fields@.len() ==> {
            let c=#[trigger] self.fields@[j];
            c.required_through==1 && ordered(c.data.alternatives@)
        }
    }
    pub(crate) closed spec fn has(self,n:NameId)->bool { self.positions@.contains_key(n.at()) }
    pub(crate) closed spec fn values(self,n:NameId)->Profile {
        if self.has(n) {self.fields@[self.positions@[n.at()] as int].data@} else {empty()}
    }
    pub(crate) open spec fn initial(self,s:Fields)->bool {
        &&& self.valid()
        &&& forall |n| #![trigger self.has(n)] #![trigger self.values(n)] self.has(n)==s.any(|x:ObjectProp|x.name==n) && self.values(n)==empty()
    }
}
impl Record {
    pub(crate) closed spec fn exact(self,keys:spec_fn(NameId)->bool,terms:spec_fn(NameId)->Profile)->bool {
        &&& exists |m:Map<usize,usize>| #[trigger] indexed(self.fields@,m) &&
                forall |n:NameId| #[trigger] keys(n)==m.contains_key(n.at())
        &&& forall |j:int| 0<=j<self.fields@.len() ==> {
            let c=#[trigger] self.fields@[j];
            !self.missing(j) && c.data@==terms(c.name)
        }
    }
    pub(crate) proof fn field(self,keys:spec_fn(NameId)->bool,a:spec_fn(NameId)->Profile,b:spec_fn(NameId)->Profile,n:NameId)
        requires self.exact(keys,a),self.exact(keys,b),keys(n)
        ensures a(n)==b(n)
    {
        let m=choose |m:Map<usize,usize>| indexed(self.fields@,m) &&
                forall |k:NameId| #[trigger] keys(k)==m.contains_key(k.at());
        assert(self.fields@[m[n.at()] as int].name==n);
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
        &&& indexed(v,m)
        &&& forall |k:NameId| {
            let seen=#[trigger] m.contains_key(k.at());
            let j=m[k.at()] as int;
            &&& seen == (present(s,k)||r.any(|p:PropertiesId|present(self.data.props(p),k)))
            &&& if seen {
                let c=v[j];
                match mode {
                    Input::Keys=> c.required_through==1 && ordered(c.data.alternatives@) && c.data.alternatives@.len()==0 && c.data.child is None && !c.readonly,
                    Input::Types=>c.data.child is None && self.column(r,s,k,c.data.alternatives@,c.readonly,c.required_through),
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
            &&& next(c.data.alternatives@.to_set().to_iset())==next(original)
        })
    {
        let m=choose |m:Map<usize,usize>|self.columns(r,seq![],Input::Types,m,out.fields@);
        let c=out.fields@[i];
        assert(m.contains_key(c.name.at()));
        assert(c.data.alternatives@.to_set().to_iset() =~=
            ISet::new(|t:Ty|r.any(|p:PropertiesId|self.yields(self.data.props(p),c.name,t))));
    }
}
}
