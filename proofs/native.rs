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
pub enum Member { Number(u64), Boolean(bool), Reference(crate::json::ValueClass, u32), Absent(Absent) }
impl Member {
    pub open spec fn is_arithmetic_or_heap_value(self) -> bool {
        match self {
            Self::Number(bits) => !is_signaling(bits),
            Self::Reference(class, address) => address > Absent::Omitted as u32 && (class is String || class is BigInt || class is Object),
            _ => true,
        }
    }
}
pub open spec fn is_signaling(bits: u64) -> bool { 0x7ff0_0000_0000_0000 < bits < 0x7ff8_0000_0000_0000 }
impl Repr {
    pub open spec fn word(self, member: Member) -> Option<u64> {
        match (self, member) {
            (Self::F64, Member::Number(bits)) => Some(bits),
            (Self::Bool, Member::Boolean(truth)) => Some(truth as u64),
            (Self::Ref, Member::Reference(_, address)) => Some(address as u64),
            (_, Member::Absent(absent)) => match absent.bits(self) { Some(Sentinel::Tag(_)) | None => None, Some(word) => Some(word.payload()) },
            _ => None,
        }
    }
}
pub proof fn a_union_slot_identifies_its_member(a: Member, b: Member)
    requires a.is_arithmetic_or_heap_value(), b.is_arithmetic_or_heap_value(),
    ensures
        Repr::VALUE_UNION.word(a) is Some,
        Repr::VALUE_UNION.word(a) == Repr::VALUE_UNION.word(b) ==> a == b,
{}
impl Absent {
    pub open spec fn stored(self, repr: Repr, bits: u64, tag: i32) -> bool {
        match self.bits(repr) { Some(Sentinel::Tag(t)) => tag == t, Some(word) => bits == word.payload(), None => false }
    }
}
pub open spec fn encoded(value: Absent, position: i32) -> Option<Absent> {
    if value is Null || position == COPY_ELEMENT { Some(Absent::Null) } else if position == COPY_FIELD { Some(Absent::Omitted) } else { None }
}
}
