verus! {
broadcast use crate::law::word_quotient;
pub open spec fn held(total: int, unit: StringUnit) -> Option<u32> {
    if total <= match unit { StringUnit::Bytes => u32::MAX as int / 4, StringUnit::Utf16 => MAX_STRING_UNITS as int } { Some(total as u32) } else { None }
}
pub open spec fn allocatable(bytes: int) -> bool { (bytes + 8 + 1023) / 1024 * 1024 <= i32::MAX }
impl Elements {
    pub open spec fn bytes(self, n: int) -> int { if self is Numeric { n * 16 } else { n * 8 } }
    pub open spec fn allocates(self, current: u32, length: u32, out: Option<u32>) -> bool {
        match out {
            Some(n) => length <= n && allocatable(self.bytes(n as int)) && (allocatable(self.bytes(2 * current)) ==> 2 * current <= n),
            None => !allocatable(self.bytes(length as int)),
        }
    }
}
impl ArrayExtent {
    pub open spec fn bounded(self) -> bool {
        match self {
            Self::Length(n) => n matches Some(n) && allocatable(n * 16),
            Self::Index(i) => i matches Some(i) && allocatable((i + 1) * 16),
        }
    }
}
impl Repr {
    pub closed spec fn stores(self,x:(u64,Option<i128>),out:Option<u64>)->bool {
        match self {
            Self::F64=>out==Some(x.0),
            Self::Integer(t)=>match x.1 {
                Some(n) if t.range().lower<=n<=t.range().upper=>out matches Some(bits) && t.read(bits)==n,
                _=>out is None,
            },
            _=>out is None,
        }
    }
}
impl Absent {
    pub open spec fn stored(self, repr: Repr, bits: u64, tag: i32) -> bool {
        match self.bits(repr) { Some(Sentinel::Tag(t)) => tag == t, Some(word) => bits == word.payload(), None => false }
    }
}
pub open spec fn encoded(value: Absent, position: i32) -> Option<Absent> {
    if value is Null || position == COPY_ELEMENT { Some(Absent::Null) } else if position == COPY_FIELD { Some(Absent::Omitted) } else { None }
}
}
