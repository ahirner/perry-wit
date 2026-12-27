verus! {
impl WordProof {
    pub open spec fn bits32(v: int) -> int { v % 4294967296 }
    pub open spec fn preserves(self, signed: bool, bounds: Option<(i128, i128)>) -> bool {
        match bounds {
            None => self == Self::General,
            Some((lo, hi)) => forall |v: int| lo <= v <= hi ==> {
                let bottom: int = if signed { -2147483648 } else { 0 };
                let limit: int = bottom + 4294967296;
                let bits = match self {
                    Self::FitsWord => if v < bottom { bottom } else if v >= limit { limit - 1 } else { v },
                    Self::FitsWide => if v < i64::MIN { i64::MIN as int }
                                      else if v > i64::MAX { i64::MAX as int } else { v },
                    Self::General => v,
                };
                Self::bits32(bits) == #[trigger] Self::bits32(v)
            },
        }
    }
}
}

verus! {
impl WordOperands {
    pub(crate) closed spec fn selected(self,i:usize)->WordProof {
        if i==0 {self.first} else if i==1 {self.second} else {WordProof::General}
    }
    pub(crate) open spec fn current(self,signed:bool,left:Bounds,right:Bounds)->bool{
        forall |i:usize| (#[trigger] self.selected(i)).preserves(signed,
            if i==0 {left} else if i==1 {right} else {None})
    }
}
}
