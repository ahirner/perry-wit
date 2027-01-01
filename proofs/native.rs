verus! {
use crate::{json::ValueClass, law::Order as _, numeric::doubles};
pub open spec fn held(total: int, unit: StringUnit) -> Option<u32> {
    if total <= match unit { StringUnit::Bytes => u32::MAX as int / 4, StringUnit::Utf16 => MAX_STRING_UNITS as int } { Some(total as u32) } else { None }
}
pub open spec fn stored(slots: int) -> bool { (slots * 8 + 8 + 1023) / 1024 * 1024 <= i32::MAX }
pub open spec fn dense(i: Interval, needed: int) -> bool { i.lower == 0 && i.upper >= 0 && stored(i.upper + needed) && !stored(i.upper + needed + 1) }
type Arms = Seq<[u32; 2]>;

pub proof fn json_class(b:u8, tag: u32)
    requires match tag {
        crate::json::kind::NULL => b == b'n',
        crate::json::kind::BOOLEAN => b == b't' || b == b'f',
        crate::json::kind::NUMBER => b == b'-' || b'0' <= b <= b'9',
        crate::json::kind::STRING => b == b'"',
        crate::json::kind::ARRAY => b == b'[',
        crate::json::kind::OBJECT => b == b'{',
        _ => false,
    },
    ensures UnionKey::Token(b).head() == UnionKey::Graph(tag).head(),
        UnionKey::Graph(tag).head() == member_head(ValueClass::from_tag(tag)->0),
        ValueClass::from_token(b) == ValueClass::from_tag(tag),
        ValueClass::from_token(b) matches Some(c) && (member_head(c) is Some <==> tag != crate::json::kind::NULL),
{}

pub open spec fn first(arms: Arms, head: Option<u32>, start: int, i: int) -> bool {
    &&& start <= i <= arms.len()
    &&& i < arms.len() ==> Some(arms[i][0]) == head
    &&& forall |j:int| start <= j < i ==> Some((#[trigger] arms[j])[0]) != head
}

// Each ordinal denotes one converted path in lexicographic order on this input.
pub open spec fn follows(a: Seq<int>, n: int, b: Seq<int>, m: int) -> bool {
    n < a.len() ==> forall |i:int| 0 <= i < m ==> #[trigger] b[i] < a[n]
}

impl PathOrder {
    pub open spec fn compares(self, a: Seq<int>, n: int, b: Seq<int>, m: int, k: int) -> bool {
        &&& 0 <= k <= n <= a.len() && k <= m <= b.len()
        &&& a.take(k) == b.take(k)
        &&& match self {
            Self::Equal => k == n && k == m,
            Self::LeftPrefix => k == n && k < m,
            Self::RightPrefix => k < n && k == m,
            Self::LeftFirst => k < n && k < m && a[k] < b[k],
            Self::RightFirst => k < n && k < m && b[k] < a[k],
        }
    }
}

#[verifier::reject_recursive_types(T)]
pub struct Choices<T> {
    pub accepts: spec_fn(u32) -> Set<T>,
    pub rank: spec_fn(T) -> nat,
}

pub trait Judgments {
    spec fn choices<T>(&self) -> Choices<T>;
    spec fn tested(&self) -> Seq<u32>;
}

impl<T> Choices<T> {
    pub open spec fn selects(self, arm: u32, result: Option<T>) -> bool {
        &&& result matches Some(r) ==> (self.accepts)(arm).contains(r)
        &&& forall |v| #[trigger] (self.accepts)(arm).contains(v) ==> (result matches Some(r) && (self.rank)(r) <= (self.rank)(v))
    }

    pub open spec fn classified(self, arms: Arms, head: Option<u32>) -> bool {
        forall |i:int| 0 <= i < arms.len() && (self.accepts)((#[trigger] arms[i])[1]) != Set::empty() ==> Some(arms[i][0]) == head
    }

    pub open spec fn wins(self, arms: Arms, n: int, result: Option<T>) -> bool {
        &&& result matches Some(r) ==> exists |i:int| 0 <= i < n && (self.accepts)((#[trigger] arms[i])[1]).contains(r)
        &&& forall |i:int, v| 0 <= i < n && #[trigger] (self.accepts)(arms[i][1]).contains(v)
            ==> (result matches Some(r) && (self.rank)(r) <= (self.rank)(v))
    }
}

pub open spec fn visits(arms: Arms, head: Option<u32>, n: int) -> Seq<u32> decreases n {
    if n <= 0 || head is None { Seq::empty() } else {
        let v = visits(arms, head, n-1);
        if Some(arms[n-1][0]) == head { v.push(arms[n-1][1]) } else { v }
    }
}

impl Repr {
    pub open spec fn can_store(self, tag: u32, marker: bool) -> bool {
        use crate::json::kind::*;
        match self {
            Self::Ref => true,
            Self::Integer(_) => false,
            _ if tag == NULL => marker,
            Self::Bool => tag == BOOLEAN,
            Self::F64 => tag == NUMBER,
            Self::Boxed => tag == NUMBER || tag == BOOLEAN || tag == STRING || tag == BIGINT,
        }
    }

    pub open spec fn reads_node(self, tag: u32, marker: bool, node: u32, data: u64, word: u64) -> bool {
        use crate::json::kind::*;
        if marker && tag == NULL { Absent::Null.stored(self, word) }
        else if self is Ref { word == node }
        else {
            self.stores(marker, true, match tag {
                NUMBER => Member::Number(data),
                BOOLEAN => Member::Boolean(data as u32 != 0),
                BIGINT => Member::Reference(ValueClass::BigInt, data as u32),
                _ => Member::Reference(ValueClass::String, node),
            }, word)
        }
    }
}
pub enum Member { Number(u64), Boolean(bool), Reference(ValueClass, u32), Absent(Absent) }
pub open spec fn is_nan(bits: u64) -> bool { bits % 0x8000_0000_0000_0000 > 0x7ff0_0000_0000_0000 }
pub open spec fn packed(head: u32, payload: u64) -> u64 { (head * 0x1_0000_0000 + payload) as u64 }
impl Repr {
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
pub proof fn a_word_identifies_its_member(repr: Repr, optional: bool, quiets: bool, a: Member, b: Member, word: u64)
    requires repr.marks_numbers(optional) ==> quiets, repr.stores(optional, quiets, a, word), repr.stores(optional, quiets, b, word),
    ensures
        match (a, b) { (Member::Number(x), Member::Number(y)) if is_nan(x) => is_nan(y), (Member::Reference(_, x), Member::Reference(_, y)) if repr is Ref => x == y, _ => a == b },
        forall |absent: Absent| #[trigger] absent.bits(repr) is None ==> repr is Integer,
        repr == Repr::VALUE_UNION ==> match a {
            Member::Reference(class, address) => unbox_word(word) == (member_head(class)->0, address as u64),
            Member::Boolean(truth) => unbox_word(word) == (member_head(ValueClass::Boolean)->0, truth as u64),
            Member::Number(_) => unbox_word(word) == (NUMBER_HEAD,word),
            _ => true,
        } && (a is Reference || a is Boolean <==> FIRST_HEAD <= unbox_word(word).0 < FIRST_HEAD + HEADS),
{}
pub open spec fn roundtrip(c: ValueClass, p: u64) -> bool {
    member_head(c) matches Some(h) && (h == NUMBER_HEAD || p <= u32::MAX)
        && unbox_word(packed(h, p)) == (h, p)
}

pub open spec fn preserves(out: Option<Member>, expected: Option<Member>) -> bool {
    &&& out == expected
    &&& expected matches Some(m) ==> match m {
        Member::Number(p) => !is_nan(p) || p % 0x8000_0000_0000_0000 >= 0x7ff8_0000_0000_0000 ==> roundtrip(ValueClass::Number,p),
        Member::Boolean(v) => roundtrip(ValueClass::Boolean,v as u64),
        Member::Reference(c,p) => c is String || c is Object || c is BigInt ==> roundtrip(c,p as u64),
        Member::Absent(a) => a.bits(Repr::Boxed) matches Some(w) && a.stored(Repr::Boxed,w.payload()),
    }
}

pub proof fn union_readback()
    ensures
        forall |h| #[trigger] UnionKey::Native(h).head() == Some(h),
        forall |class: ValueClass| class is Number || class is Boolean || class is String || class is BigInt || class is Object ==> #[trigger] member_head(class) is Some,
        forall |a: ValueClass, b: ValueClass| #[trigger] member_head(a) == #[trigger] member_head(b) ==> a == b || member_head(a) is None,
        forall |a,b| a == b ==> #[trigger] preserves(a,b),
        forall |w| { let h = (#[trigger] unbox_word(w)).0; h == NUMBER_HEAD || FIRST_HEAD <= h < FIRST_HEAD + HEADS },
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
