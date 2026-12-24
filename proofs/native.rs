verus! {
use crate::law::faithful;
broadcast use crate::range::brackets::filling_stays_below_the_double;
pub open spec fn held(total: int, unit: StringUnit) -> Option<u32> {
    if total <= match unit { StringUnit::Bytes => u32::MAX as int / 4, StringUnit::Utf16 => MAX_STRING_UNITS as int } { Some(total as u32) } else { None }
}
pub open spec fn allocatable(bytes: int) -> bool { (bytes + 8 + 1023) / 1024 * 1024 <= i32::MAX }
/// A word means the same length or index whether its register is signed or not.
pub open spec fn read_from_words(i: Interval) -> bool {
    forall |v: int| i32::MIN <= v <= u32::MAX ==> #[trigger] i.values()(v) == i.values()(v % 0x1_0000_0000)
}
/// The free half pays for the next resize.
pub open spec fn leaves_room(live: u32, buckets: Option<u32>) -> bool {
    let least = if live < 4 { 4int } else { live as int };
    match buckets {
        Some(n) => 2 * live <= n && 8 <= n && n <= 4 * least && crate::range::brackets::filled((n - 1) as i128) && allocatable(n * 4),
        None => !allocatable(least * 16),
    }
}
pub open spec fn holds_every_dense_length(i: Interval) -> bool { read_from_words(i) && i.lower == 0 && 0 <= i.upper && allocatable(i.upper * 8) && !allocatable((i.upper + 1) * 8) }
pub open spec fn holds_every_dense_index(i: Interval) -> bool { read_from_words(i) && i.lower == 0 && 0 <= i.upper && allocatable((i.upper + 1) * 8) && !allocatable((i.upper + 2) * 8) }
pub open spec fn holds_every_byte_length(i: Interval) -> bool { read_from_words(i) && i.lower == 0 && i32::MAX <= i.upper }
pub open spec fn allocates(current: u32, length: u32, out: Option<u32>) -> bool {
    match out {
        Some(n) => length <= n && allocatable(n * 8) && (allocatable(current * 16) ==> 2 * current <= n),
        None => !allocatable(length * 8),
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
pub open spec fn delivered(quiets: bool, bits: u64, word: u64) -> bool { if quiets && is_nan(bits) { word % 0x8000_0000_0000_0000 >= 0x7ff8_0000_0000_0000 } else { word == bits } }
impl Repr {
    pub open spec fn stores(self, optional: bool, quiets: bool, entry: (Member, u64)) -> bool {
        &&& entry.0.is_live() && (entry.0 is Absent ==> optional)
        &&& match entry.0 { Member::Number(bits) => delivered(quiets, bits, entry.1) && self.word(Member::Number(entry.1)) == Some(entry.1), member => self.word(member) == Some(entry.1) }
    }
    pub open spec fn word(self, member: Member) -> Option<u64> {
        match (self, member) {
            (Self::F64, Member::Number(bits)) => Some(bits),
            (Self::Bool, Member::Boolean(truth)) => Some(truth as u64),
            (Self::Ref, Member::Reference(_, address)) => Some(address as u64),
            (Self::Boxed, Member::Number(bits)) => Some(packed(NUMBER_HEAD, bits)),
            (Self::Boxed, Member::Boolean(truth)) => Some(packed(member_head(crate::json::ValueClass::Boolean)->0, truth as u64)),
            (Self::Boxed, Member::Reference(class, address)) => match member_head(class) { Some(head) => Some(packed(head, address as u64)), None => None },
            (_, Member::Absent(absent)) => match absent.bits(self) { Some(word) => Some(word.payload()), None => None },
            _ => None,
        }
    }
}
pub open spec fn packed(head: u32, payload: u64) -> u64 { (head * 0x1_0000_0000 + payload) as u64 }
pub open spec fn names_a_boxed_member(head: u32) -> bool { FIRST_HEAD <= head < FIRST_HEAD + HEADS }
pub proof fn a_union_word_shows_its_class_and_reference(member: Member, word: u64)
    requires Repr::VALUE_UNION.stores(true, true, (member, word)),
    ensures
        match member {
            Member::Reference(class, address) => member_head(class) == Some(word_head(word)) && names_a_boxed_member(word_head(word)) && word % 0x1_0000_0000 == address,
            Member::Boolean(truth) => member_head(crate::json::ValueClass::Boolean) == Some(word_head(word)) && names_a_boxed_member(word_head(word)) && word % 0x1_0000_0000 == truth as u32,
            _ => !names_a_boxed_member(word_head(word)),
        },
{}
pub proof fn a_slot_identifies_its_member(repr: Repr, optional: bool, quiets: bool)
    requires repr.marks_numbers(optional) ==> quiets,
    ensures
        faithful(|e: (Member, u64)| e.1, |a: (Member, u64), b: (Member, u64)|
            repr.stores(optional, quiets, a) && repr.stores(optional, quiets, b) && (repr == Repr::VALUE_UNION || a.0.typed_like(b.0)) ==> a.0.same(b.0)),
        forall |member: Member| member.is_live() ==> #[trigger] Repr::VALUE_UNION.word(member) is Some,
{}
pub proof fn unquieted_numbers_collide(repr: Repr, optional: bool) -> (r: ((Member, u64), (Member, u64)))
    requires repr.marks_numbers(optional),
    ensures repr.stores(optional, false, r.0), repr.stores(optional, false, r.1), r.0.1 == r.1.1, !r.0.0.same(r.1.0),
{
    let other = if optional { Member::Absent(Absent::Undefined) } else { Member::Boolean(false) };
    let word = repr.word(other)->0;
    ((other, word), (Member::Number(word), word))
}
impl Absent {
    pub open spec fn stored(self, repr: Repr, bits: u64) -> bool {
        match self.bits(repr) { Some(word) => bits == word.payload(), None => false }
    }
}
pub open spec fn encoded(value: Absent, position: i32) -> Option<Absent> {
    if value is Null || position == COPY_ELEMENT { Some(Absent::Null) } else if position == COPY_FIELD { Some(Absent::Omitted) } else { None }
}
}
