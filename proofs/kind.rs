verus! {
impl TyKind {
    pub(crate) open spec fn describes(self,id:Ty,v:Values) -> bool {
        let p=v.present;
        let c=p.unwrap().class;
        let r=p.unwrap().refinement;
        &&& (v==Values::EMPTY) == (self is Bottom || self is Never)
        &&& if self is Open || self is Union || self is TypeVar { v==Values::UNKNOWN }
            else if self is Dynamic { v.absent==Some(Absence::Both) && !v.missing && p.is_some() && c is Dynamic && r.is_none() }
            else if self is Null || self is Void { !v.missing && p.is_none() && v.absent==Some(if self is Null { Absence::Null } else { Absence::Undefined }) }
            else if self !is Bottom && self !is Never {
                &&& !v.missing && v.absent.is_none() && p.is_some()
                &&& r==if self is Scalar { None } else { Some(id.0) }
                &&& (c is Scalar) == (self is Scalar || self is NumberLiteral || self is BooleanLiteral || self is Literal)
                &&& self matches TyKind::Scalar(p) ==> c==Class::Scalar(p)
                &&& self matches TyKind::NumberLiteral(n) ==> c==Class::Scalar(if crate::domain::exact_i32(n) {Primitive::Int32} else {Primitive::Number})
                &&& self is BooleanLiteral ==> c==Class::Scalar(Primitive::Boolean)
                &&& self is Literal ==> c==Class::Scalar(Primitive::String)
                &&& (c is Record) == (self is Object)
                &&& (c is Callable) == (self is Func || self is ClassConstructor || self is Signature)
                &&& (c is Promise) == (self is Promise)
                &&& (c is List || c is Promise) == (self is Promise || self is Tuple || self is Array)
                &&& c !is Variant && c !is Open && c !is Dynamic && c !is Tagged
            } else { true }
    }
}
}
