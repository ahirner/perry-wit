verus! {
pub(super) open spec fn located(f: Seq<ObjectProp>, name: NameId, found: Option<usize>) -> bool {
    match found { Some(i) => i < f.len() && f[i as int].name == name, None => forall |j: int| 0 <= j < f.len() ==> #[trigger] f[j].name != name }
}
}
use crate::adapters::{ordered,TypeData,TyKind};
verus! {
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push,Seq::<_>::to_set_ensures,Seq::<_>::lemma_take_any_succ,Seq::<_>::lemma_take_len};
proof fn same_choices<T>(s:Seq<T>,p:spec_fn(T)->bool,q:spec_fn(T)->bool)
    requires forall |i:int| 0<=i<s.len() ==> p(#[trigger] s[i])==q(s[i])
    ensures s.any(p)==s.any(q)
{
    if s.any(p) { let i=choose |i:int| 0<=i<s.len() && #[trigger] p(s[i]); assert(q(s[i])); }
    if s.any(q) { let i=choose |i:int| 0<=i<s.len() && #[trigger] q(s[i]); assert(p(s[i])); }
}
spec fn indexed(s:Seq<NameId>,b:Set<usize>) -> bool {
    &&& s.no_duplicates()
    &&& forall |n:NameId| #[trigger] s.contains(n) == b.contains(n.at())
}
impl TypeData {
    spec fn keys_in(self,ps:Seq<PropertiesId>,f:Seq<ObjectProp>,out:Seq<NameId>)->bool {
        forall |k:NameId| #[trigger] out.contains(k) == (
            f.any(|x:ObjectProp| x.name==k) ||
            ps.any(|p:PropertiesId| self.props(p).any(|x:ObjectProp| x.name==k)))
    }
    spec fn keys(self,ps:Seq<PropertiesId>,out:Seq<NameId>)->bool {
        out.no_duplicates() && self.keys_in(ps,seq![],out)
    }
    spec fn required(s:Seq<ObjectProp>,key:NameId)->bool {
        s.any(|f:ObjectProp| f.name==key && !f.optional)
    }
    spec fn frozen(s:Seq<ObjectProp>,key:NameId)->bool {
        s.any(|f:ObjectProp| f.name==key && f.readonly)
    }
    spec fn reaches(self,s:Seq<ObjectProp>,key:NameId,x:Ty) -> bool {
        s.any(|f:ObjectProp| f.name==key && self.atoms(f.ty).to_set().contains(x))
    }
    spec fn scanned(self,s:Seq<ObjectProp>,key:NameId,prior:Set<Ty>,out:Set<Ty>,r:bool,f:bool) -> bool {
        &&& r==Self::required(s,key) && f==Self::frozen(s,key)
        &&& forall |x:Ty| #[trigger] out.contains(x) <==> (prior.contains(x) || self.reaches(s,key,x))
    }
    spec fn row(self,p:PropertiesId,k:NameId,a:Set<Ty>,b:Set<Ty>,flags:(bool,bool))->bool {
        self.scanned(self.props(p),k,a,b,flags.0,flags.1)
    }
    pub(crate) closed spec fn column(self,ps:Seq<PropertiesId>,k:NameId,out:Set<Ty>,optional:bool,frozen:bool) -> bool {
        &&& optional == ps.any(|p:PropertiesId| !Self::required(self.props(p),k))
        &&& frozen == ps.any(|p:PropertiesId| Self::frozen(self.props(p),k))
        &&& forall |x:Ty| #[trigger] out.contains(x) <==> ps.any(|p:PropertiesId| self.reaches(self.props(p),k,x))
    }
}
}
verus! {
impl TypeData {
    pub(crate) closed spec fn valid_shapes(self,s:Seq<PropertiesId>) -> bool {
        forall |p:PropertiesId,f:ObjectProp| s.contains(p) && #[trigger] self.props(p).contains(f) ==>
            f.ty.0<self.count() && forall |t:Ty| #[trigger] self.atoms(f.ty).contains(t) ==> t.0 < self.count()
    }
    spec fn columns(self,z:Self,s:Seq<PropertiesId>,names:Seq<NameId>,fields:Seq<ObjectProp>) -> bool {
        &&& fields.len()<=names.len()
        &&& forall |i:int| 0<=i<fields.len() ==> {
            let f=#[trigger] fields[i];
            &&& f.name==names[i] && (f.ty==Ty::NEVER || f.ty.0<z.count())
            &&& self.column(s,f.name,z.atoms(f.ty).to_set(),f.optional,f.readonly)
        }
    }
    pub(crate) closed spec fn product(self,z:Self,s:Seq<PropertiesId>,fields:Seq<ObjectProp>)->bool {
        exists |ks:Seq<NameId>| #[trigger] self.keys(s,ks) && self.columns(z,s,ks,fields) && ks.len()==fields.len()
    }
    proof fn preserve_columns(self,b:Self,z:Self,s:Seq<PropertiesId>,n:Seq<NameId>,f:Seq<ObjectProp>)
        requires b.retains(z), self.columns(b,s,n,f)
        ensures self.columns(z,s,n,f)
    {
        assert forall |i:int| 0<=i<f.len() implies z.atoms((#[trigger] f[i]).ty)==b.atoms(f[i].ty) by {
            if f[i].ty != Ty::NEVER { assert(z.form(f[i].ty)==b.form(f[i].ty)); }
        }
    }
    proof fn append_field(self,b:Self,z:Self,s:Seq<PropertiesId>,n:Seq<NameId>,f:Seq<ObjectProp>,x:ObjectProp)
        requires self.unchanged(b), b.unchanged(z), self.valid_shapes(s), self.columns(b,s,n,f),
            f.len()<n.len(), x.name==n[f.len() as int], x.ty==Ty::NEVER || z.atoms(x.ty).to_set().contains(x.ty) || x.ty.0<z.count(),
            b.column(s,x.name,z.atoms(x.ty).to_set(),x.optional,x.readonly)
        ensures self.columns(z,s,n,f.push(x))
    {
        self.preserve_columns(b,z,s,n,f);
        let k=x.name;
        assert forall |i:int,y:Ty| 0<=i<s.len() implies
            (#[trigger] b.reaches(b.props(s[i]),k,y)) == (#[trigger] self.reaches(self.props(s[i]),k,y)) &&
            (self.reaches(self.props(s[i]),k,y) ==> y.0<self.count()) by {
            let ps=self.props(s[i]);
            assert(s.contains(s[i]) && b.props(s[i])==ps);
            assert forall |j:int| 0<=j<ps.len() implies
                b.atoms((#[trigger] ps[j]).ty)==self.atoms(ps[j].ty) &&
                (self.atoms(ps[j].ty).to_set().contains(y) ==> y.0<self.count()) by {
                assert(ps.contains(ps[j]));
                assert(b.form(ps[j].ty)==self.form(ps[j].ty));
            }
            same_choices(ps,|a:ObjectProp| a.name==k && self.atoms(a.ty).to_set().contains(y),|a:ObjectProp| a.name==k && b.atoms(a.ty).to_set().contains(y));
        }
        assert forall |y:Ty| #[trigger] z.atoms(x.ty).to_set().contains(y) <==>
            s.any(|p:PropertiesId| self.reaches(self.props(p),k,y)) by {
            same_choices(s,|p:PropertiesId| self.reaches(self.props(p),k,y),|p:PropertiesId| b.reaches(b.props(p),k,y));
        }
        if z.atoms(x.ty).to_set().contains(x.ty) {
            let i=choose |i:int| 0<=i<s.len() && #[trigger] b.reaches(b.props(s[i]),k,x.ty);
            assert(b.reaches(b.props(s[i]),k,x.ty));
            assert(self.reaches(self.props(s[i]),k,x.ty));
            assert(x.ty.0<self.count());
        }
        same_choices(s,|p:PropertiesId| !Self::required(self.props(p),k),|p:PropertiesId| !Self::required(b.props(p),k));
        same_choices(s,|p:PropertiesId| Self::frozen(self.props(p),k),|p:PropertiesId| Self::frozen(b.props(p),k));
        assert(self.column(s,x.name,z.atoms(x.ty).to_set(),x.optional,x.readonly));
        assert(x.ty==Ty::NEVER || x.ty.0<z.count());
    }
}
}
verus! {
impl TypeData {
    spec fn walk(self,a:Ty,path:Seq<NameId>,z:Ty) -> bool
        decreases path.len()
    {
        if path.len()==0 { a==z } else {
            self.form(a) matches TyKind::Object {props,index:None} &&
            exists |b:Ty| #[trigger] self.reaches(self.props(props),path[0],b)
                && self.walk(b,path.skip(1),z)
        }
    }

    proof fn projection(self,table:Self,s:Seq<PropertiesId>,out:Seq<ObjectProp>,i:int,path:Seq<NameId>,end:Ty)
        requires self.product(table,s,out), 0<=i<out.len()
        ensures
            (exists |a:Ty| #[trigger] table.atoms(out[i].ty).to_set().contains(a) && self.walk(a,path,end))
            <==> (exists |j:int,a:Ty| 0<=j<s.len() && #[trigger] self.reaches(self.props(s[j]),out[i].name,a) && self.walk(a,path,end))
    {
        let ks=choose |ks:Seq<NameId>| self.keys(s,ks) && self.columns(table,s,ks,out) && ks.len()==out.len();
        let k=out[i].name;
        let xs=table.atoms(out[i].ty).to_set();
        assert(self.column(s,k,xs,out[i].optional,out[i].readonly));
        if exists |a:Ty| #[trigger] xs.contains(a) && self.walk(a,path,end) {
            let a=choose |a:Ty| #[trigger] xs.contains(a) && self.walk(a,path,end);
            let j=choose |j:int| 0<=j<s.len() && #[trigger] self.reaches(self.props(s[j]),k,a);
            assert(self.reaches(self.props(s[j]),k,a));
        }
        if exists |j:int,a:Ty| 0<=j<s.len() && #[trigger] self.reaches(self.props(s[j]),k,a) && self.walk(a,path,end) {
            let (j,a)=choose |j:int,a:Ty| 0<=j<s.len() && #[trigger] self.reaches(self.props(s[j]),k,a) && self.walk(a,path,end);
            let hit=|r:PropertiesId| self.reaches(self.props(r),k,a);
            assert(hit(s[j]));
            assert(s.any(hit));
            assert(xs.contains(a));
        }
    }
}
}
