verus! {
use crate::json::ValueClass;
pub open spec fn held(total: int, unit: StringUnit) -> Option<u32> {
    if total <= match unit { StringUnit::Bytes => u32::MAX as int / 4, StringUnit::Utf16 => MAX_STRING_UNITS as int } { Some(total as u32) } else { None }
}
/// An allocation can hold this many slots of a dense array.
pub open spec fn stored(slots: int) -> bool { (slots * 8 + 8 + 1023) / 1024 * 1024 <= i32::MAX }
/// The interval has exactly the lengths, or the indices if each needs one more slot.
pub open spec fn dense(i: Interval, needed: int) -> bool { i.lower == 0 && i.upper >= 0 && stored(i.upper + needed) && !stored(i.upper + needed + 1) }
pub enum Member { Number(u64), Boolean(bool), Reference(ValueClass, u32), Absent(Absent) }
pub open spec fn is_nan(bits: u64) -> bool { bits % 0x8000_0000_0000_0000 > 0x7ff0_0000_0000_0000 }
pub open spec fn packed(head: u32, payload: u64) -> u64 { (head * 0x1_0000_0000 + payload) as u64 }
impl Repr {
    /// Whether the slot has this word for the member. Quieting can change the bits of a NaN.
    pub open spec fn stores(self, optional: bool, quiets: bool, member: Member, word: u64) -> bool {
        match member {
            Member::Number(bits) => (self is F64 || self is Boxed) && if quiets && is_nan(bits) { word % 0x8000_0000_0000_0000 >= 0x7ff8_0000_0000_0000 } else { word == packed(NUMBER_HEAD, bits) },
            Member::Boolean(truth) => if self is Boxed { word == packed(member_head(ValueClass::Boolean)->0, truth as u64) } else { self is Bool && word == truth as u64 },
            Member::Reference(class, address) => address > Absent::Omitted as u32 && (class is String || class is BigInt || class is Object)
                && if self is Boxed { member_head(class) matches Some(head) && word == packed(head, address as u64) } else { self is Ref && word == address },
            Member::Absent(absent) => optional && absent.stored(self, word),
        }
    }
}
/// Every NaN is one number. A union also tells the class of a boolean or a reference.
pub proof fn a_word_identifies_its_member(repr: Repr, optional: bool, quiets: bool, a: Member, b: Member, word: u64)
    requires repr.marks_numbers(optional) ==> quiets, repr.stores(optional, quiets, a, word), repr.stores(optional, quiets, b, word),
    ensures
        match (a, b) { (Member::Number(x), Member::Number(y)) if is_nan(x) => is_nan(y), (Member::Reference(_, x), Member::Reference(_, y)) if repr is Ref => x == y, _ => a == b },
        forall |class: ValueClass| class is Boolean || class is String || class is BigInt || class is Object ==> #[trigger] member_head(class) is Some,
        repr == Repr::VALUE_UNION ==> match a {
            Member::Reference(class, address) => member_head(class) == Some(word_head(word)) && word % 0x1_0000_0000 == address,
            Member::Boolean(truth) => member_head(ValueClass::Boolean) == Some(word_head(word)) && word % 0x1_0000_0000 == truth as u32,
            _ => true,
        } && (a is Reference || a is Boolean <==> FIRST_HEAD <= word_head(word) < FIRST_HEAD + HEADS),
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
