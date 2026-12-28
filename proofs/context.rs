verus! {
impl Constraint {
    pub(super) open spec fn contradiction(self) -> bool {
        match self {
            Self::Extra => true,
            Self::Unrestricted => false,
            Self::Literal{expected, written} => written != Ty::BOTTOM && written != Ty::NEVER && written != expected,
        }
    }
}

impl<T> Arm<T> {
    pub(super) open spec fn fits(self) -> bool {
        forall |i:int| 0 <= i < self.constraints@.len() ==> !(#[trigger] self.constraints@[i]).contradiction()
    }
}

pub(super) open spec fn sole<T>(a:Seq<Arm<T>>, i:int) -> bool {
    &&& 0 <= i < a.len() && a[i].fits()
    &&& forall |j:int| 0 <= j < a.len() && (#[trigger] a[j]).fits() ==> j == i
}

impl<T:Copy> Context<T> {
    pub(super) open spec fn selects(self, out:Option<T>) -> bool {
        match self {
            Self::Record(fields) => out == Some(fields),
            Self::Union(arms) => {
                &&& out is Some <==> exists |i:int| #[trigger] sole(arms@,i)
                &&& forall |i:int| #[trigger] sole(arms@,i) ==> out == Some(arms@[i].fields)
            }
        }
    }
}
}
