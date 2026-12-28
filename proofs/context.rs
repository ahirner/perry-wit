verus! {
type Written=Seq<(NameId,Ty)>;
impl TypeTable {
    spec fn consistent(self,f:super::ObjectProp,w:(NameId,Ty))->bool {
        let k=self.form(f.ty);
        f.name==w.0 && (k is Literal || k is NumberLiteral || k is BooleanLiteral ==>
            w.1==Ty::NEVER || w.1==Ty::BOTTOM || w.1==f.ty)
    }
    spec fn permits(self,p:PropertiesId,w:(NameId,Ty))->bool {
        let s=self.data.props(p);
        exists |i:int| 0<=i<s.len() && self.consistent(#[trigger] s[i],w)
    }
    spec fn fits(self,t:Ty,w:Written)->bool {
        self.form(t) matches TyKind::Object{props:p,index:None} &&
        forall |i:int| 0<=i<w.len() ==> self.permits(p,#[trigger] w[i])
    }
    spec fn sole(self,s:Seq<Ty>,w:Written,i:int)->bool {
        0<=i<s.len() && self.fits(s[i],w) &&
        forall |j:int| 0<=j<s.len() && self.fits(#[trigger] s[j],w) ==> i==j
    }
    pub(crate) closed spec fn selects(self,t:Ty,w:Written,out:Option<PropertiesId>)->bool {
        match self.form(t) {
            TyKind::Object{props:p,index:None}=>out==Some(p),
            TyKind::Union(a)=>{
                let s=self.members(a);
                &&& out is Some <==> exists |i:int| #[trigger] self.sole(s,w,i)
                &&& forall |i:int| #[trigger] self.sole(s,w,i) ==> self.form(s[i])==(TyKind::Object{props:out.unwrap(),index:None})
            },
            _=>out is None,
        }
    }
}
}
