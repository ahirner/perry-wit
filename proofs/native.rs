verus! {
pub open spec fn held(total: int, unit: StringUnit) -> Option<u32> {
    if total <= match unit { StringUnit::Bytes => u32::MAX as int / 4, StringUnit::Utf16 => MAX_STRING_UNITS as int } { Some(total as u32) } else { None }
}
pub open spec fn allocatable(bytes: int) -> bool { (bytes + 8 + 1023) / 1024 * 1024 <= i32::MAX }
pub open spec fn allocates(current: u32, length: u32, out: Option<u32>) -> bool {
    match out {
        Some(n) => length <= n && allocatable(n * 8) && (allocatable(current * 16) ==> 2 * current <= n),
        None => !allocatable(length * 8),
    }
}
impl ArrayExtent {
    pub open spec fn bounded(self) -> bool {
        match self {
            Self::Length(n) => n matches Some(n) && allocatable(n * 8),
            Self::Index(i) => i matches Some(i) && allocatable((i + 1) * 8),
        }
    }
}
pub enum Member { Number(u64), Boolean(bool), Reference(crate::json::ValueClass, u32), Absent(Absent) }
impl Member {
    pub open spec fn is_live(self) -> bool {
        self matches Self::Reference(class, address) ==> address > Absent::Omitted as u32 && (class is String || class is BigInt || class is Object)
    }
    pub open spec fn same(self, other: Self) -> bool {
        self == other || match (self, other) { (Self::Number(a), Self::Number(b)) => is_nan(a) && is_nan(b), _ => false }
    }
    pub open spec fn typed_like(self, other: Self) -> bool {
        match (self, other) { (Self::Reference(a, _), Self::Reference(b, _)) => a == b, _ => true }
    }
}
pub open spec fn is_nan(bits: u64) -> bool { bits % 0x8000_0000_0000_0000 > 0x7ff0_0000_0000_0000 }
impl Repr {
    pub open spec fn stores(self, optional: bool, entry: (Member, u64)) -> bool {
        &&& entry.0.is_live() && (entry.0 is Absent ==> optional)
        &&& match entry.0 { Member::Number(bits) => entry.1 == bits && self.word(Member::Number(entry.1)) == Some(entry.1), member => self.word(member) == Some(entry.1) }
    }
    pub open spec fn word(self, member: Member) -> Option<u64> {
        match (self, member) {
            (Self::F64, Member::Number(bits)) => Some(bits),
            (Self::Bool, Member::Boolean(truth)) => Some(truth as u64),
            (Self::Ref, Member::Reference(_, address)) => Some(address as u64),
            (_, Member::Absent(absent)) => match absent.bits(self) { Some(word) => Some(word.payload()), None => None },
            _ => None,
        }
    }
}
pub proof fn a_slot_identifies_its_member(repr: Repr, optional: bool, a: (Member, u64), b: (Member, u64))
    requires
        repr.stores(optional, a), repr.stores(optional, b), repr == Repr::VALUE_UNION || a.0.typed_like(b.0),
    ensures a.1 == b.1 ==> a.0.same(b.0), a.0.is_live() ==> Repr::VALUE_UNION.word(a.0) is Some,
{}
impl Absent {
    pub open spec fn stored(self, repr: Repr, bits: u64) -> bool {
        match self.bits(repr) { Some(word) => bits == word.payload(), None => false }
    }
}
pub open spec fn encoded(value: Absent, position: i32) -> Option<Absent> {
    if value is Null || position == COPY_ELEMENT { Some(Absent::Null) } else if position == COPY_FIELD { Some(Absent::Omitted) } else { None }
}
}
