use super::numeric::{Integer, Interval};
use crate::join::Monotone;
use crate::json::Absent;

pub const SLOT: u32 = 8;

/// Wasm32 heap pages round allocations up after the two-word header.
pub const ALLOCATION_PAGE: u32 = 1024;
pub const ALLOCATION_HEADER: u32 = 8;

/// Node's 64-bit `buffer.constants.MAX_STRING_LENGTH` counts UTF-16 code units.
pub const MAX_STRING_UNITS: u32 = 536_870_888;

#[derive(Clone, Copy)]
pub enum StringUnit {
    Bytes,
    Utf16,
}

impl StringUnit {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns held(prefix + count * width, self)))]
    pub fn extend(self, prefix: usize, count: u64, width: usize) -> Option<u32> {
        let total = count
            .checked_mul(width as u64)?
            .checked_add(prefix as u64)?;
        let limit = match self {
            Self::Bytes => u32::MAX / 4,
            Self::Utf16 => MAX_STRING_UNITS,
        };
        if total > limit as u64 {
            return None;
        }
        Some(total as u32)
    }
}

/// Slot representations passed to the runtime by generated code.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u32)]
pub enum Elements {
    /// Opaque f64, boolean or integer.
    Scalar = 0,
    /// A traced pointer in the low word.
    References = 1,
}

/// The largest allocation fits a signed pointer offset after either allocator adds metadata.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures dense(out, 0)))]
pub fn dense_lengths() -> Interval {
    let bytes = i32::MAX as u32 / ALLOCATION_PAGE * ALLOCATION_PAGE - ALLOCATION_HEADER;
    Interval {
        lower: 0,
        upper: (bytes / SLOT) as i128,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures dense(out, 1)))]
pub fn dense_indices() -> Interval {
    Interval {
        lower: 0,
        upper: dense_lengths().upper - 1,
    }
}

pub fn byte_lengths() -> Interval {
    Interval {
        lower: 0,
        upper: i32::MAX as i128,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures match out { Some(n) => length <= n && stored(n as int) && (stored(2 * current) ==> 2 * current <= n), None => !stored(length as int) }))]
pub fn dense_capacity(current: u32, length: u32) -> Option<u32> {
    let limit = dense_lengths().upper as u32;
    if length > limit {
        return None;
    }
    Some(length.max(current.saturating_mul(2).min(limit)))
}

/// An overwrite keeps the prefix, an append grows it once, and a gap needs a property.
#[cfg_attr(verus_keep_ghost, verus_spec(returns if index > end || index == u32::MAX { None } else if index == end { Some((end + 1) as u32) } else { Some(end) }))]
pub fn length_after_write(end: u32, index: u32) -> Option<u32> {
    if index > end {
        return None;
    }
    Some(end.max(index.checked_add(1)?))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Repr {
    F64,
    Bool,
    Ref,
    Boxed,
    Integer(Integer),
}

pub enum Sentinel {
    FloatBits(u64),
    Word(i32),
}

impl Sentinel {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.payload()))]
    pub fn payload(self) -> u64 {
        match self {
            Self::FloatBits(bits) => bits,
            Self::Word(word) => word as u64,
        }
    }
}

pub const COPY_ROOT: i32 = 0;
pub const COPY_FIELD: i32 = 1;
pub const COPY_ELEMENT: i32 = 2;

/// JSON numbers have one zero. Nonfinite binary64 values become null.
#[cfg_attr(verus_keep_ghost, verus_spec(returns (if bits == 0x8000_0000_0000_0000 { Some(0u64) } else if bits % 0x8000_0000_0000_0000 < 0x7ff0_0000_0000_0000 { Some(bits) } else { None })))]
pub fn json_float(bits: u64) -> Option<u64> {
    match bits % 0x8000_0000_0000_0000 {
        0 => Some(0),
        0x7ff0_0000_0000_0000.. => None,
        _ => Some(bits),
    }
}

impl Repr {
    /// Pack a validated JSON element. A reference keeps the original node.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires self.can_store(tag, marker), node > 2,
            tag == crate::json::kind::NUMBER ==> !is_nan(data),
            tag == crate::json::kind::BOOLEAN ==> data as u32 <= 1,
            tag == crate::json::kind::BIGINT ==> data as u32 > 2,
        ensures self.reads_node(tag, marker, node, data, out)))]
    pub fn json_element(self, tag: u32, marker: bool, node: u32, data: u64) -> u64 {
        use crate::json::kind::*;
        if tag == NULL && marker {
            return Absent::Null.bits(self).unwrap().payload();
        }
        if matches!(self, Self::Ref) {
            return node as u64;
        }
        let bits = match tag {
            NUMBER => data,
            BOOLEAN | BIGINT => data as u32 as u64,
            _ => node as u64,
        };
        if matches!(self, Self::Boxed) {
            boxed_word(UnionKey::Graph(tag).head().unwrap(), bits)
        } else {
            bits
        }
    }
    pub const VALUE_UNION: Self = Self::Boxed;

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self is Boxed || self is F64 && optional))]
    pub fn marks_numbers(self, optional: bool) -> bool {
        match self {
            Self::F64 => optional,
            Self::Boxed => true,
            Self::Ref | Self::Bool | Self::Integer(_) => false,
        }
    }
}

impl Repr {
    /// Whether this storage can represent every integer in the source domain exactly.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns match self { Self::Integer(target) => domain.limits().le(target.limits()), Self::F64 => domain.limits().le(doubles()), _ => false }))]
    pub fn holds(self, domain: Integer) -> bool {
        match self {
            Self::Integer(target) => domain.limits().is_subset_of(target.limits()),
            Self::F64 => domain.limits().is_subset_of(Interval::CONSECUTIVE_DOUBLES),
            Self::Ref | Self::Bool | Self::Boxed => false,
        }
    }
}

#[derive(Clone, Copy)]
pub enum UnionKey {
    Token(u8),
    Graph(u32),
    Native(u32),
}

impl UnionKey {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.head()))]
    #[inline(always)]
    pub fn head(&self) -> Option<u32> {
        use crate::json::ValueClass;
        match *self {
            Self::Native(head) => Some(head),
            Self::Token(b) => match ValueClass::from_token(b) {
                Some(c) => member_head(c),
                None => None,
            },
            Self::Graph(t) => match ValueClass::from_tag(t) {
                Some(c) => member_head(c),
                None => None,
            },
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(i => requires start <= members.len(), ensures first(members@, self.head(), start as int, i as int), visits(members@, self.head(), start as int) == visits(members@, self.head(), i as int)))]
    #[inline(always)]
    pub fn next_member(self, members: &[[u32; 2]], start: usize) -> usize {
        let Some(head) = self.head() else {
            return members.len();
        };
        let mut i = start;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant start <= i <= members.len(), visits(members@, self.head(), start as int) == visits(members@, self.head(), i as int),
            forall |j:int| start <= j < i ==> (#[trigger] members@[j])[0] != head,
            decreases members.len() - i))]
        while i < members.len() && members[i][0] != head {
            i += 1;
        }
        i
    }
}

/// Lexicographic order of the integer paths below the first differing key.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PathOrder {
    Equal,
    LeftPrefix,
    RightPrefix,
    LeftFirst,
    RightFirst,
}

impl PathOrder {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures forall |a:Seq<int>, b:Seq<int>, i:int, j:int, k:int|
            #[trigger] self.compares(a, i, b, j, k) && follows(a, i, b, j) && follows(b, j, a, i)
            && left == (i < a.len()) && right == (j < b.len()) && !(self is Equal)
            ==> out.compares(a, a.len() as int, b, b.len() as int, k)))]
    pub fn with_suffix(self, left: bool, right: bool) -> Self {
        match self {
            Self::LeftPrefix if left => Self::RightFirst,
            Self::RightPrefix if right => Self::LeftFirst,
            _ => self,
        }
    }
}

#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as Judgments;

/// The input and descriptors stay fixed while tests share validated children.
pub trait Alternatives<T: Copy>: Judgments {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures final(self).choices::<T>() == old(self).choices::<T>(),
            final(self).tested() == old(self).tested().push(schema),
            old(self).choices().selects(schema, out)))]
    fn test(&mut self, schema: u32) -> Option<T>;

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures (out is LeftFirst || out is LeftPrefix) == ((self.choices().rank)(a) < (self.choices().rank)(b))))]
    fn compare(&self, a: T, b: T) -> PathOrder;

    #[cfg_attr(verus_keep_ghost, verus_spec(returns (self.choices().rank)(a) == 0))]
    fn unchanged(&self, a: T) -> bool;
}

impl UnionKey {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(reader).choices::<T>().classified(members@, self.head()),
        ensures old(reader).choices().wins(members@, members@.len() as int, out),
            final(reader).tested().len() <= old(reader).tested().len() + members.len(),
            exists |n:int| 0 <= n <= members.len()
                && final(reader).tested() == old(reader).tested() + #[trigger] visits(members@, self.head(), n)
                && (n == members.len() || (out matches Some(r) && (old(reader).choices().rank)(r) == 0))))]
    #[inline(always)]
    pub fn select<T: Copy>(
        self,
        members: &[[u32; 2]],
        reader: &mut impl Alternatives<T>,
    ) -> Option<T> {
        let mut i = 0;
        let mut best = None;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            i <= members.len(), reader.choices::<T>() == old(reader).choices::<T>(),
            reader.tested() == old(reader).tested() + visits(members@, self.head(), i as int),
            reader.tested().len() <= old(reader).tested().len() + i,
            old(reader).choices().wins(members@, i as int, best),
            decreases members.len() - i))]
        loop {
            let at = self.next_member(members, i);
            if at == members.len() {
                break;
            }
            let child = members[at][1];
            let answer = reader.test(child);
            #[cfg(verus_keep_ghost)]
            proof! { assert(reader.tested() =~= old(reader).tested() + visits(members@, self.head(), at + 1)); }
            if let Some(result) = answer {
                if reader.unchanged(result) {
                    return Some(result);
                }
                if match best {
                    Some(prior) => matches!(
                        reader.compare(result, prior),
                        PathOrder::LeftFirst | PathOrder::LeftPrefix
                    ),
                    None => true,
                } {
                    best = Some(result);
                }
            }
            i = at + 1;
        }
        best
    }
}

pub const NUMBER_HEAD: u32 = 0;
pub const FIRST_HEAD: u32 = 0x7ff0_0001;
pub const HEADS: u32 = 4;

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns member_head(class)))]
pub fn member_head(class: crate::json::ValueClass) -> Option<u32> {
    use crate::json::ValueClass;
    match class {
        ValueClass::Number => Some(NUMBER_HEAD),
        ValueClass::Boolean => Some(FIRST_HEAD),
        ValueClass::String => Some(FIRST_HEAD + 1),
        ValueClass::BigInt => Some(FIRST_HEAD + 2),
        ValueClass::Object => Some(FIRST_HEAD + 3),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires head == NUMBER_HEAD || payload <= u32::MAX, ensures out == packed(head, payload), if head == NUMBER_HEAD { out == payload } else { out / 0x1_0000_0000 == head && out % 0x1_0000_0000 == payload }))]
pub fn boxed_word(head: u32, payload: u64) -> u64 {
    head as u64 * 0x1_0000_0000 + payload
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns unbox_word(word)))]
pub fn unbox_word(word: u64) -> (u32, u64) {
    let head = (word / 0x1_0000_0000) as u32;
    if head.wrapping_sub(FIRST_HEAD) < HEADS {
        (head, word % 0x1_0000_0000)
    } else {
        (NUMBER_HEAD, word)
    }
}

pub const UNDEFINED_BITS: u64 = 0x7ff0_0000_0000_0001;
pub const UNDEFINED_BOOL: i32 = 2;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Absent {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns encoded(self, position)))]
    pub fn serialized(self, position: i32) -> Option<Self> {
        match (self.class(), position) {
            (crate::json::ValueClass::Null, _) | (_, COPY_ELEMENT) => Some(Self::Null),
            (_, COPY_FIELD) => Some(Self::Omitted),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns Self::from_offset(offset)))]
    pub fn from_offset(offset: u64) -> Option<Self> {
        match offset {
            0 => Some(Self::Undefined),
            1 => Some(Self::Null),
            2 => Some(Self::Omitted),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |a: Self| (out == Some(a)) == #[trigger] a.stored(repr, bits)))]
    pub(super) fn decode(repr: Repr, bits: u64) -> Option<Self> {
        let base = Self::Undefined.bits(repr)?.payload();
        Self::from_offset(bits.wrapping_sub(base))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.bits(repr)))]
    pub fn bits(self, repr: Repr) -> Option<Sentinel> {
        match repr {
            Repr::F64 | Repr::Boxed => Some(Sentinel::FloatBits(UNDEFINED_BITS + self as u64)),
            Repr::Bool => Some(Sentinel::Word(UNDEFINED_BOOL + self as i32)),
            Repr::Ref => Some(Sentinel::Word(self as i32)),
            Repr::Integer(_) => None,
        }
    }
}
