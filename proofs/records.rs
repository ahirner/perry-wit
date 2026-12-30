use crate::adapters::ordered;
use vstd::std_specs::hash::hash_map_inv;
verus! {
broadcast use {Seq::<_>::to_set_ensures,Seq::<_>::lemma_index_contains,Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_take_any_succ,Seq::<_>::lemma_take_len,vstd::seq_lib::lemma_seq_contains_after_push};
type Row=Seq<ObjectProp>;
type Groups=Seq<Declaration>;
type Keys=Map<usize,usize>;
spec fn indexed<T>(v:Seq<T>,m:Keys,name:spec_fn(T)->NameId)->bool {
    &&& forall |j:int| 0<=j<v.len() ==> {let k=name(#[trigger] v[j]).at(); m.contains_key(k) && m[k]==j}
    &&& forall |n:NameId| #[trigger] m.contains_key(n.at()) ==> m[n.at()]<v.len() && name(v[m[n.at()] as int])==n
}
spec fn positions(m:Keys,gs:Groups,k:NameId)->Seq<usize> {
    if m.contains_key(k.at()){gs[m[k.at()] as int].rows@}else{seq![]}
}
spec fn grouped(m:Keys,gs:Groups,s:Row)->bool {
    &&& indexed(gs,m,|d:Declaration|d.key)
    &&& forall |k:NameId| #![trigger m.contains_key(k.at())] #![trigger positions(m,gs,k)] {
        let v=positions(m,gs,k);
        let seen=m.contains_key(k.at());
        &&& v.no_duplicates()
        &&& seen==present(s,k)
        &&& (seen && gs[m[k.at()] as int].required)==needed(s,k)
        &&& forall |i:usize| #[trigger] v.contains(i) <==> i<s.len() && s[i as int].name==k
    }
}
impl Directory {
    spec fn represents(self,s:Row)->bool { hash_map_inv(&*self.keys) && grouped((*self.keys)@,self.groups@,s) }
}
impl Fields {
    pub(crate) closed spec fn ready(self,t:&TypeTable)->bool {
        hash_map_inv(&self.0) && forall |p:PropertiesId| #[trigger] self.0@.contains_key(p.0) ==> self.0@[p.0].represents(t.data.props(p))
    }
}
impl Filter<'_> {
    pub(crate) open spec fn accepts(self,t:&TypeTable,ty:Ty)->bool {
        match self {
            Self::Any=>true,
            Self::Writes(v)=>t.accepts(ty,v@),
            Self::Literal(value)=>(t.form(ty) is Literal || t.form(ty) is NumberLiteral || t.form(ty) is BooleanLiteral ==>
                value==Ty::NEVER || value==Ty::BOTTOM || value==ty),
        }
    }
}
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
type Rows=Seq<PropertiesId>;
impl Column {
    pub(crate) closed spec fn profile(self)->Profile { self.data@ }
    pub(crate) closed spec fn key(self)->NameId { self.name }
}
impl Record {
    pub(crate) open spec fn has(self,n:NameId)->bool {
        exists |i:int| 0<=i<self.width() && (#[trigger] self.fields@[i]).key()==n
    }
    pub(crate) closed spec fn keyed(self)->bool {
        hash_map_inv(&*self.keys) && indexed(self.fields@,(*self.keys)@,|c:Column|c.name)
    }
    pub(crate) closed spec fn building(self)->bool {
        self.keyed() && self.rows==1 && forall |j:int| 0<=j<self.width() ==> {
            let c=#[trigger] self.fields@[j];
            !self.missing(j) && c.data.valid()
        }
    }
    pub(crate) closed spec fn column(self,n:NameId)->(bool,Profile) {
        let keys=(*self.keys)@;
        if keys.contains_key(n.at()) {(true,self.fields@[keys[n.at()] as int].data@)} else {(false,empty())}
    }
    pub(crate) open spec fn width(self)->nat {self.fields@.len()}
    pub(crate) closed spec fn missing(self,i:int)->bool { self.fields@[i].required_through<self.rows }
}
pub(crate) open spec fn present(s:Row,k:NameId)->bool {s.any(|x:ObjectProp|x.name==k)}
spec fn frozen(s:Row,k:NameId)->bool {s.any(|x:ObjectProp|x.name==k && x.readonly)}
pub(crate) open spec fn needed(s:Row,k:NameId)->bool {s.any(|x:ObjectProp|x.name==k && !x.optional)}
impl TypeTable {
    spec fn yields(&self,s:Row,k:NameId,t:Ty)->bool {
        s.any(|x:ObjectProp|x.name==k && self.atoms(x.ty).to_set().contains(t))
    }
    spec fn column(&self,r:Rows,s:Row,k:NameId,terms:Seq<Ty>,readonly:bool,count:usize)->bool {
        let absent=r.any(|p:PropertiesId|!needed(self.data.props(p),k));
        &&& count<=r.len()+1
        &&& (count<r.len())==absent
        &&& (count>r.len())==(!absent && needed(s,k))
        &&& readonly==(frozen(s,k)||r.any(|p:PropertiesId|frozen(self.data.props(p),k)))
        &&& ordered(terms)
        &&& forall |t:Ty| #[trigger] terms.to_set().contains(t) <==>
            self.yields(s,k,t)||r.any(|p:PropertiesId|self.yields(self.data.props(p),k,t))
    }
    spec fn columns(&self,r:Rows,s:Row,m:Map<usize,usize>,v:Seq<Column>)->bool {
        &&& indexed(v,m,|c:Column|c.name)
        &&& forall |k:NameId| {
            let seen=#[trigger] m.contains_key(k.at());
            let j=m[k.at()] as int;
            &&& seen == (present(s,k)||r.any(|p:PropertiesId|present(self.data.props(p),k)))
            &&& if seen {
                let c=v[j];
                c.data.child is None && self.column(r,s,k,c.data.alternatives@,c.readonly,c.required_through)
            } else {self.column(r,s,k,seq![],false,0)}
        }
    }
    pub(crate) closed spec fn product(&self,r:Rows,out:Record)->bool {
        out.rows==r.len() && self.columns(r,seq![],(*out.keys)@,out.fields@)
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
        let m=(*out.keys)@;
        let c=out.fields@[i];
        assert(m.contains_key(c.name.at()));
        assert(c.data.alternatives@.to_set().to_iset() =~=
            ISet::new(|t:Ty|r.any(|p:PropertiesId|self.yields(self.data.props(p),c.name,t))));
    }
}
}
