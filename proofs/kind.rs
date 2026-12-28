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
                &&& r==if self is Number || self is Boolean || self is String || self is Int32 || self is BigInt { None } else { Some(id.0) }
                &&& (c is Int32) == (self is Int32 || (self matches TyKind::NumberLiteral(n) && crate::domain::exact_i32(n)))
                &&& (c is Number || c is Int32) == (self is Int32 || self is Number || self is NumberLiteral)
                &&& (c is Boolean) == (self is Boolean || self is BooleanLiteral)
                &&& (c is String) == (self is String || self is Literal)
                &&& (c is BigInt) == (self is BigInt)
                &&& (c is Record) == (self is Object || self is ClassInst)
                &&& (c is Variant) == (self is Variant)
                &&& (c is Callable) == (self is Func || self is ClassConstructor || self is Signature)
                &&& (c is Promise) == (self is Promise || (self matches TyKind::Cell {kind,..} && kind is Promise))
                &&& (c is List || c is Promise) == (self is Cell || self is Promise || self is Tuple || self is Array)
                &&& c !is Open && c !is Dynamic && c !is Tagged
            } else { true }
    }
}
}
