use crate::{Absence, Aggregate, Primitive, domain::{Bound,Class,integral},join::Order};
verus! {
impl TyKind {
    pub(crate) open spec fn meaning(self,id:Ty) -> Values {
        use TyKind::*;
        let atom=|class| Values { present:Some(Bound{class, refinement:Some(id.0)}), ..Values::EMPTY };
        match self {
            Bottom | Never => Values::EMPTY,
            Null | Void => Values { absent:Some(if self is Null { Absence::Null } else { Absence::Undefined }), ..Values::EMPTY },
            Open | TypeVar(_) | Union(_) => Values::UNKNOWN,
            Dynamic => Values { present:Some(Bound{class:Class::Dynamic,refinement:None}), absent:Some(Absence::Both), missing:false },
            Scalar(p) => Values { present:Some(Bound{class:Class::Scalar(p),refinement:None}), ..Values::EMPTY },
            Literal(_) => atom(Class::Scalar(Primitive::String)),
            BooleanLiteral(_) => atom(Class::Scalar(Primitive::Boolean)),
            NumberLiteral(n) => atom(Class::Scalar(if integral(n){Primitive::Int32}else{Primitive::Number})),
            Fixed(Aggregate::Record(_)) | Indexed{..} => atom(Class::Record),
            Fixed(_) => atom(Class::List),
            PromiseView | Promise(..) => atom(Class::Promise),
            Signature{..} | Func(_) | ClassConstructor(_) => atom(Class::Callable),
            _ => atom(Class::Other),
        }
    }
}

impl crate::adapters::TypeData {
    pub(crate) open spec fn atoms(self,id:Ty)->Seq<Ty> {
        if id==Ty::NEVER || id==Ty::BOTTOM { seq![] }
        else { match self.form(id) { TyKind::Union(s)=>self.members(s), _=>seq![id] } }
    }
    pub(crate) open spec fn flatten(self,s:Seq<Ty>)->Set<Ty> {
        s.map_values(|t:Ty|self.atoms(t).to_set()).to_set().flatten()
    }
}
impl TypeTable {
    pub(crate) open spec fn atoms(self,id:Ty)->Seq<Ty> { self.data.atoms(id) }
    pub(crate) open spec fn bound(self,t:Ty)->Values { self.form(t).meaning(t) }

    pub(crate) open spec fn envelope(self,s:Seq<Ty>,n:int,x:Values)->bool {
        forall |u:Values| #[trigger] x.le(u) <==>
            forall |i:int| 0<=i<n ==> self.bound(#[trigger] s[i]).le(u)
    }

    pub(crate) open spec fn accepts(self,t:Ty,x:Ty)->bool {
        let s=self.atoms(t);
        exists |j:int| 0<=j<s.len() && self.bound(x).le(self.bound(#[trigger] s[j]))
    }

    pub(crate) open spec fn includes(self,t:Ty,s:Seq<Ty>,n:int)->bool {
        forall |i:int| 0<=i<n ==> self.accepts(t,#[trigger] s[i])
    }
}
}
