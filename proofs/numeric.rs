use crate::numeric::{Integer, Interval, Tag};
use vstd::prelude::*;

verus! {
impl Tag {
    pub open spec fn signed_payload(self) -> Option<bool> {
        match self {
            Self::Signed|Self::S8|Self::S16|Self::S32|Self::S64 => Some(true),
            Self::Unsigned|Self::U8|Self::U16|Self::U32|Self::U64 => Some(false),
            _=>None,
        }
    }
}

impl Interval {
    pub open spec fn envelope_of(self,out:Self)->bool {
        &&& self.span(out)==out
        &&& self.carriers_preserved(out)
        &&& forall |r:Self| #[trigger] self.carriers_preserved(r) ==> r.span(out)==out
    }

    pub open spec fn carriers_preserved(self,r:Self)->bool {
        forall |i:Integer| #[trigger] i.contains(self) ==> i.contains(r)
    }

    pub proof fn unsigned_overlap(self,d:Integer)
        requires d.contains(self),
        ensures forall |r:Self| #[trigger] self.carriers_preserved(r) ==> d.contains(r)
            && (d.lower()==0 && self.upper<=d.upper()/2 ==> r.upper<=d.upper()/2),
    {
        let s=match d {Integer::U8=>Integer::I8,Integer::U16=>Integer::I16,Integer::U32=>Integer::I32,_=>Integer::I64};
        assert forall |r:Self| #[trigger] self.carriers_preserved(r) implies
            d.contains(r) && (d.lower()==0 && self.upper<=d.upper()/2 ==> r.upper<=d.upper()/2) by {
            if d.lower()==0 && self.upper<=d.upper()/2 { assert(s.contains(self)); }
        }
    }

    pub open spec fn span(self,r:Self)->Self {
        Self {lower:if self.lower<r.lower{self.lower}else{r.lower},
            upper:if self.upper>r.upper{self.upper}else{r.upper}}
    }
}

impl crate::laws::Order<()> for Integer {
    open spec fn le(self,c:(),other:Self)->bool {other==Self::U64 || other.includes(self)}
    open spec fn level(self,c:())->nat {if self==Self::U64 {65} else {self.width()}}
    proof fn ordered(self,c:(),b:Self,d:Self) {}
}

impl Integer {
    pub open spec fn bounds(self)->Interval {
        Interval {lower:self.lower() as i128,upper:self.upper() as i128}
    }

    pub open spec fn encoding(self) -> int {
        match self {
            Self::U8 => 6, Self::I8 => 7, Self::U16 => 8, Self::I16 => 9,
            Self::U32 => 10, Self::I32 => 11, Self::U64 => 12, Self::I64 => 13,
        }
    }

    pub open spec fn lower(self)->int {
        match self {
            Self::I8 => -128, Self::I16 => -32768,
            Self::I32 => -2147483648, Self::I64 => -9223372036854775808,
            _=>0,
        }
    }

    pub open spec fn upper(self)->int {
        match self {
            Self::I8 => 127, Self::U8 => 255, Self::I16 => 32767, Self::U16 => 65535,
            Self::I32 => 2147483647, Self::U32 => 4294967295, Self::I64 => 9223372036854775807,
            Self::U64 => 18446744073709551615,
        }
    }

    pub open spec fn includes(self,x:Self)->bool {
        self.lower()<=x.lower() && self.upper()>=x.upper()
    }

    pub open spec fn width(self)->nat {
        match self {
            Self::U8|Self::I8 => 8, Self::U16|Self::I16 => 16,
            Self::U32|Self::I32 => 32, _ => 64,
        }
    }

    pub open spec fn conflict(self,other:Self)->bool {
        self==Self::U64 && other.lower()<0 || other==Self::U64 && self.lower()<0
    }

    pub open spec fn contains(self,b:Interval)->bool {
        self.lower()<=b.lower && b.upper<=self.upper()
    }

    pub open spec fn least_common(self,other:Self,out:Option<Self>)->bool {
        &&& out.is_none()==self.conflict(other)
        &&& out.is_some() ==> out.unwrap().includes(self) && out.unwrap().includes(other)
        &&& forall |u:Self| #[trigger] u.includes(self) && u.includes(other)
            ==> out.is_some() && u.includes(out.unwrap())
    }
}

pub open spec fn nearest(b:Interval,out:Option<Integer>)->bool {
    &&& out.is_some() ==> out.unwrap().contains(b) && (out.unwrap().lower()<0)==(b.lower<0)
    &&& forall |u:Integer| #[trigger] u.contains(b) ==> out.is_some() && out.unwrap().width()<=u.width()
}

pub proof fn cover_pair(a:Integer,b:Integer,out:Option<Integer>)
    requires nearest(a.bounds().span(b.bounds()),out),
    ensures a.least_common(b,out),
{
    let bounds=a.bounds().span(b.bounds());
    assert forall |u:Integer| #[trigger] u.includes(a) && u.includes(b)
        implies out.is_some() && u.includes(out.unwrap()) by {
        assert(u.contains(bounds));
        let r=out.unwrap();
        if r.width()>=u.width() && (u.lower()<0)!=(r.lower()<0) {
            let m=if a.width()>b.width() {a} else {b};
            assert(m.contains(bounds));
        }
    }
    if !a.conflict(b) {
        if bounds.lower<0 { assert(Integer::I64.contains(bounds)); }
        else { assert(Integer::U64.contains(bounds)); }
    }
}

pub proof fn powers() ensures
    (1i128 << 7u32)==128i128, (1i128 << 8u32)==256i128,
    (1i128 << 15u32)==32768i128, (1i128 << 16u32)==65536i128,
    (1i128 << 31u32)==2147483648i128, (1i128 << 32u32)==4294967296i128,
    (1i128 << 63u32)==9223372036854775808i128, (1i128 << 64u32)==18446744073709551616i128,
{
        assert((1i128 << 7u32)==128i128) by(bit_vector);
        assert((1i128 << 8u32)==256i128) by(bit_vector);
        assert((1i128 << 15u32)==32768i128) by(bit_vector);
        assert((1i128 << 16u32)==65536i128) by(bit_vector);
        assert((1i128 << 31u32)==2147483648i128) by(bit_vector);
        assert((1i128 << 32u32)==4294967296i128) by(bit_vector);
        assert((1i128 << 63u32)==9223372036854775808i128) by(bit_vector);
        assert((1i128 << 64u32)==18446744073709551616i128) by(bit_vector);
}
}
