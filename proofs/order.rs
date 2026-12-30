use crate::{Absence, Primitive, domain::{Bound,Class,Values}};
verus! {
pub trait Order: Sized + Structural {
    spec fn le(self, b: Self) -> bool;
    proof fn order(self, b: Self, c: Self)
        ensures self.le(self), self.le(b) && b.le(self) ==> self == b,
            self.le(b) && b.le(c) ==> self.le(c);
}

pub open spec fn least<T: Order>(a: T, b: T, j: T) -> bool {
    &&& a.le(j) && b.le(j)
    &&& forall |u:T| #[trigger] j.le(u) <==> (a.le(u) && b.le(u))
}

impl<T: Order> Order for Option<T> {
    open spec fn le(self, b: Self) -> bool { self matches Some(a) ==> b matches Some(z) && a.le(z) }
    proof fn order(self, b: Self, c: Self) {
        if let Some(a) = self { a.order(b.unwrap_or(a), c.unwrap_or(a)); }
    }
}

impl Order for Absence {
    open spec fn le(self, b: Self) -> bool { self == b || b is Both }
    proof fn order(self, b: Self, c: Self) {}
}

impl Order for Class {
    open spec fn le(self, b: Self) -> bool {
        self == b || b is Open || (self !is Open && b is Dynamic)
        || (self == Class::Scalar(Primitive::Int32) && b == Class::Scalar(Primitive::Number))
        || (b is Tagged && (self is Scalar || self is Record))
    }
    proof fn order(self, b: Self, c: Self) {}
}

impl Order for Bound {
    open spec fn le(self, b: Self) -> bool {
        self.class.le(b.class) && (b.refinement.is_some() ==> self.refinement == b.refinement)
    }
    proof fn order(self, b: Self, c: Self) {}
}

impl Order for Values {
    open spec fn le(self, b: Self) -> bool {
        self.present.le(b.present) && self.absent.le(b.absent) && (self.missing ==> b.missing)
    }
    proof fn order(self, b: Self, c: Self) {}
}
}
