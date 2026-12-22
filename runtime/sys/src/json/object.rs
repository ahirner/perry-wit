//! Objects as an archetype layout plus their own slots, and arrays as an element array.
//!
//! An `OBJECT` node points to a layout of its keys and to a slot array of its values. Objects
//! built alike share one immutable layout (an archetype): sibling objects of a parsed document,
//! and instances of one constructor, which begin from the layout of its previous instance. The
//! first key or attribute change gives an object its own copy. Layout entries are in ECMAScript property order: array-index
//! keys ascending, then string keys, then symbol keys, each in creation order. Every key appears
//! once, so lookup stops at the first match. An `ARRAY` node points to its element array, where
//! a hole is the static `ABSENT` node. Parents hold children only through these traced arrays,
//! which start inline after the node and move out when they outgrow it.
use super::{NODE_BYTES, SHARED_INTEGERS, address, kind::*, member, pointer, set_word, word};

/// `OBJECT`: its layout. `ARRAY`: the capacity of its element array.
const LAYOUT: usize = 8;
/// `OBJECT`: its slots. `ARRAY`: its elements.
const SLOTS: usize = 16;
/// `OBJECT`: its member count. `ARRAY`: its length.
const COUNT: usize = super::MEMBER_COUNT;
/// An `ARRAY`'s element capacity.
const ARRAY_CAPACITY: usize = 8;
/// The capacity of the slots or elements stored inline after the node.
const INLINE: usize = super::RESUME_INDEX;
/// The private slot immediately precedes the inline slots. Both are traced.
static OBJECT_SHAPE: [u32; 5] = [
    crate::TAIL | super::METADATA as u32,
    3,
    LAYOUT as u32,
    super::PROTOTYPE_OFFSET as u32,
    SLOTS as u32,
];
static ARRAY_SHAPE: [u32; 4] = [
    crate::TAIL | NODE_BYTES,
    2,
    super::PROTOTYPE_OFFSET as u32,
    SLOTS as u32,
];

/// A layout shared by several objects; it never changes.
const SHARED: u32 = 1 << 31;
/// Layout header: `[count, 0, capacity | SHARED, 0]`, then entries `[meta, key]` where `meta` is
/// the key's byte length above its attribute bits. The stride traces each entry's key.
const HEADER: usize = 16;
static LAYOUT_SHAPE: [u32; 3] = [8, 1, 4];
static POINTERS: [u32; 3] = [4, 1, 0];
/// Attribute bits of the `member::*` flags an entry stores.
const ATTRIBUTES: u32 = 0x7f;
/// Attribute bits of a canonical array-index key and of an atom key.
const INDEX: u32 = 1 << 7;
const ATOM: u32 = 1 << 8;
/// The position of the key length above the attribute bits.
const LENGTH_SHIFT: u32 = 9;
/// Key lengths a layout entry records; longer keys compare their bytes.
const LENGTHS: u32 = u32::MAX >> LENGTH_SHIFT;

/// Immutable shared nodes: the `ABSENT` node marking an array hole, and the booleans.
#[repr(C, align(8))]
struct Static([u32; 8]);
static HOLE: Static = Static([ABSENT, 0, 0, 0, 0, 0, 0, 0]);
static BOOLEANS: [Static; 2] = [
    Static([BOOLEAN, 0, 0, 0, 0, 0, 0, 0]),
    Static([BOOLEAN, 0, 1, 0, 0, 0, 0, 0]),
];

pub fn hole() -> *mut u8 {
    (&raw const HOLE).cast::<u8>().cast_mut()
}

/// Shared integer nodes take no data until first used.
static mut INTEGERS: [Static; SHARED_INTEGERS] = [const { Static([0; 8]) }; SHARED_INTEGERS];

/// The shared node of a small non-negative integer, which nothing writes.
pub fn small_integer(value: f64) -> Option<*mut u8> {
    let index = super::shared_integer(value)?;
    // SAFETY: the index is in bounds, and the single guest thread fills a node before sharing
    // it, with the value its position fixes.
    unsafe {
        let node = (&raw mut INTEGERS).cast::<Static>().add(index).cast::<u8>();
        if word(node, 0) == 0 {
            node.add(8).cast::<u64>().write(value.to_bits());
            set_word(node, 0, NUMBER);
        }
        Some(node)
    }
}

/// The shared node of a boolean, which nothing writes.
pub fn boolean(value: bool) -> *mut u8 {
    (&raw const BOOLEANS[usize::from(value)])
        .cast::<u8>()
        .cast_mut()
}

/// Property names compare by UTF-8 bytes and symbols by identity.
#[derive(Clone, Copy)]
pub struct Name<'a> {
    bytes: Option<&'a [u8]>,
    node: *mut u8,
    meta: u32,
}

impl<'a> Name<'a> {
    pub fn from_bytes(bytes: &'a [u8]) -> Self {
        Self {
            bytes: Some(bytes),
            node: core::ptr::null_mut(),
            meta: (bytes.len().min(LENGTHS as usize) as u32) << LENGTH_SHIFT,
        }
    }

    /// # Safety
    /// `node` is a live string or symbol for the lifetime of the lookup.
    pub unsafe fn of(node: *mut u8) -> Self {
        unsafe {
            if word(node, 0) == SYMBOL {
                return Self {
                    bytes: None,
                    node,
                    meta: member::SYMBOL_KEY,
                };
            }
            let flags = word(node, super::STRING_FLAGS);
            let bytes = crate::bytes(node);
            let meta = ((bytes.len() as u32).min(LENGTHS) << LENGTH_SHIFT)
                | if flags & super::ATOM != 0 { ATOM } else { 0 };
            Self {
                bytes: Some(bytes),
                node,
                meta,
            }
        }
    }

    pub fn bytes(self) -> Option<&'a [u8]> {
        self.bytes
    }

    pub fn node(self) -> *mut u8 {
        self.node
    }

    /// Both names are live. Layout metadata rules out mismatched lengths and distinct atoms.
    unsafe fn matches(self, other: *mut u8, meta: u32) -> bool {
        if self.node == other {
            return true;
        }
        if (self.meta ^ meta) & (!0 << LENGTH_SHIFT | member::SYMBOL_KEY) != 0
            || self.meta & meta & ATOM != 0
        {
            return false;
        }
        unsafe {
            if let Some(bytes) = self.bytes {
                crate::bytes(other) == bytes
            } else {
                word(self.node, 8) == word(other, 8)
            }
        }
    }
}

/// A member position of one object, valid until that object's keys change.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Member(u32);

/// A zeroed block of `header` bytes and `count` items of `stride` bytes. A size past the
/// address space saturates, which the allocator rejects like exhausted memory.
fn allocate(header: u32, count: u32, stride: u32, shape: &'static [u32]) -> *mut u8 {
    let size = count.saturating_mul(stride).saturating_add(header);
    // SAFETY: the static shapes describe the pointer words of layouts and pointer arrays.
    unsafe { crate::alloc_zeroed(size, shape) }
}

fn new_layout(capacity: u32) -> *mut u8 {
    let layout = allocate(HEADER as u32, capacity, 8, &LAYOUT_SHAPE);
    unsafe { set_word(layout, 8, capacity) };
    layout
}

fn new_pointers(capacity: u32) -> *mut u8 {
    allocate(0, capacity, 4, &POINTERS)
}

/// The members of an object in property order.
///
/// # Safety
/// `object` is a live `OBJECT` node.
pub unsafe fn members(object: *mut u8) -> impl Iterator<Item = Member> {
    (0..unsafe { word(object, COUNT) }).map(Member)
}

/// The member at position `index`, if the object has that many.
///
/// # Safety
/// `object` is a live `OBJECT` node.
pub unsafe fn member(object: *mut u8, index: u32) -> Option<Member> {
    (index < unsafe { word(object, COUNT) }).then_some(Member(index))
}

/// # Safety
/// `object` is a live `OBJECT` node with a member at `member`.
pub unsafe fn key(object: *mut u8, member: Member) -> *mut u8 {
    unsafe { pointer(pointer(object, LAYOUT), HEADER + 8 * member.0 as usize + 4) }
}

/// The member's attributes (`member::*` flags).
///
/// # Safety
/// As [key].
pub unsafe fn attributes(object: *mut u8, member: Member) -> u32 {
    unsafe { word(pointer(object, LAYOUT), HEADER + 8 * member.0 as usize) & ATTRIBUTES }
}

/// The member's slot: its value, or for an accessor its `MEMBER` getter/setter pair.
///
/// # Safety
/// As [key].
pub unsafe fn slot(object: *mut u8, member: Member) -> *mut u8 {
    unsafe { pointer(pointer(object, SLOTS), 4 * member.0 as usize) }
}

/// # Safety
/// As [key]; `value` is a live node or null.
unsafe fn set_slot(object: *mut u8, member: Member, value: *mut u8) {
    unsafe {
        set_word(
            pointer(object, SLOTS),
            4 * member.0 as usize,
            address(value),
        )
    }
}

/// The member `name` names, if any.
///
/// # Safety
/// `object` is a live `OBJECT` node.
#[inline(never)]
pub unsafe fn find(object: *mut u8, name: Name) -> Option<Member> {
    unsafe {
        let layout = pointer(object, LAYOUT);
        (0..word(object, COUNT)).map(Member).find(|member| {
            let at = HEADER + 8 * member.0 as usize;
            let stored = pointer(layout, at + 4);
            name.matches(stored, word(layout, at))
        })
    }
}

/// The numeric index of an indexed property.
///
/// # Safety
/// As [key].
pub unsafe fn member_index(object: *mut u8, member: Member) -> Option<u32> {
    unsafe {
        if word(pointer(object, LAYOUT), HEADER + 8 * member.0 as usize) & INDEX == 0 {
            return None;
        }
        super::array_index(crate::bytes(key(object, member)))
    }
}

/// Last array-index key before `end`. Index keys are the sorted prefix of the layout.
///
/// # Safety
/// `object` is a live, finished `OBJECT`.
pub unsafe fn last_index(object: *mut u8, end: u32) -> Option<(u32, Member)> {
    unsafe {
        let rank = position(pointer(object, LAYOUT), word(object, COUNT), Some(end));
        let member = Member(rank.checked_sub(1)?);
        Some((member_index(object, member)?, member))
    }
}

/// Give `object` a layout of its own with room for `extra` more members.
///
/// # Safety
/// `object` is a live `OBJECT` node; `extra` is 0 or 1, so the count of members, which
/// their allocated entries bound, cannot overflow.
unsafe fn own_layout(object: *mut u8, extra: u32) -> *mut u8 {
    unsafe {
        let layout = pointer(object, LAYOUT);
        let count = word(object, COUNT);
        let needed = count + extra;
        if !layout.is_null() && word(layout, 8) & SHARED == 0 && word(layout, 8) >= needed {
            return layout;
        }
        let capacity = needed.max(4).next_power_of_two();
        let fresh = new_layout(capacity);
        if count != 0 {
            core::ptr::copy_nonoverlapping(
                layout.add(HEADER),
                fresh.add(HEADER),
                8 * count as usize,
            );
        }
        let slots = if word(object, INLINE) >= capacity
            && !super::ObjectSlot::Generator.matches(word(object, super::NODE_FLAGS))
        {
            inline(object)
        } else {
            new_pointers(capacity)
        };
        move_slots(object, slots, count);
        set_word(fresh, 0, count);
        set_word(object, LAYOUT, address(fresh));
        fresh
    }
}

/// The position a new key takes in property order.
///
/// # Safety
/// `layout` holds `count` entries.
unsafe fn position(layout: *mut u8, count: u32, index: Option<u32>) -> u32 {
    if count == 0 {
        return 0;
    }
    let entries = unsafe {
        core::slice::from_raw_parts(layout.add(HEADER).cast::<[u32; 2]>(), count as usize)
    };
    match index {
        Some(index) => entries.partition_point(|&[meta, key]| {
            meta & INDEX != 0
                && unsafe { super::array_index(crate::bytes(super::node(key))) }
                    .is_some_and(|other| other < index)
        }) as u32,
        None => match entries.last() {
            Some(&[meta, _]) if meta & member::SYMBOL_KEY != 0 => {
                entries.partition_point(|&[meta, _]| meta & member::SYMBOL_KEY == 0) as u32
            }
            _ => count,
        },
    }
}

/// Insert a member in property order, or append it for a parser that orders at close.
///
/// # Safety
/// `object` is a live object, `key` is a live string or symbol,
/// and `value` is a live node or null.
unsafe fn insert(object: *mut u8, key: *mut u8, attributes: u32, value: *mut u8, append: bool) {
    unsafe {
        let layout = own_layout(object, 1);
        let count = word(object, COUNT);
        let name = Name::of(key);
        let index = name.bytes.and_then(super::array_index);
        let at = if append || name.meta & member::SYMBOL_KEY != 0 {
            count
        } else {
            position(layout, count, index)
        } as usize;
        let entries = layout.add(HEADER);
        let slots = pointer(object, SLOTS);
        shift(entries, slots, at, at + 1, count as usize - at);
        let meta = name.meta | stored(attributes) | if index.is_some() { INDEX } else { 0 };
        set_word(entries, 8 * at, meta);
        set_word(entries, 8 * at + 4, address(key));
        set_word(slots, 4 * at, address(value));
        set_word(layout, 0, count + 1);
        set_word(object, COUNT, count + 1);
    }
}

/// Move `moved` members at index `from` to index `to`, keys and slots alike.
///
/// # Safety
/// `entries` and `slots` are an object's own layout entries and slots, with room for both
/// ranges.
unsafe fn shift(entries: *mut u8, slots: *mut u8, from: usize, to: usize, moved: usize) {
    unsafe {
        core::ptr::copy(entries.add(8 * from), entries.add(8 * to), 8 * moved);
        core::ptr::copy(slots.add(4 * from), slots.add(4 * to), 4 * moved);
    }
}

/// Remove a member.
///
/// # Safety
/// `object` is a live `OBJECT` node with a member at `member`.
pub unsafe fn remove(object: *mut u8, member: Member) {
    unsafe {
        let layout = own_layout(object, 0);
        let last = word(object, COUNT) - 1;
        let entries = layout.add(HEADER);
        let slots = pointer(object, SLOTS);
        let at = member.0 as usize;
        shift(entries, slots, at + 1, at, last as usize - at);
        set_word(entries, 8 * last as usize + 4, 0);
        set_word(slots, 4 * last as usize, 0);
        set_word(layout, 0, last);
        set_word(object, COUNT, last);
    }
}

/// The member flags an entry stores of `attributes`; whether a key is a symbol comes from it.
fn stored(attributes: u32) -> u32 {
    attributes & ATTRIBUTES & !member::SYMBOL_KEY
}

/// Replace a member's attributes, keeping its key-derived bits.
///
/// # Safety
/// As [remove].
unsafe fn set_attributes(object: *mut u8, member: Member, attributes: u32) {
    unsafe {
        if stored(self::attributes(object, member)) == stored(attributes) {
            return;
        }
        let layout = own_layout(object, 0);
        let at = HEADER + 8 * member.0 as usize;
        let meta = word(layout, at);
        set_word(
            layout,
            at,
            meta & !(ATTRIBUTES & !member::SYMBOL_KEY) | stored(attributes),
        );
    }
}

/// Set the member named by `key`, which [find] gives as `prior`, adding it in property order
/// when absent.
///
/// # Safety
/// `object` is a live object, `key` is a string or symbol and `prior` is its position if
/// present. `value` is a live node or null.
pub unsafe fn put(
    object: *mut u8,
    prior: Option<Member>,
    key: *mut u8,
    attributes: u32,
    value: *mut u8,
) {
    unsafe {
        match prior {
            Some(member) => {
                set_attributes(object, member, attributes);
                set_slot(object, member, value);
            }
            None if follow(object, key, attributes, value).is_none() => {
                insert(object, key, attributes, value, false);
            }
            None => {}
        }
    }
}

/// Begin an object with `prototype`, built member by member, following `archetype` while its
/// keys arrive in the archetype's order.
///
/// # Safety
/// `archetype` is null or a live shared layout; `prototype` is null or a live object.
pub unsafe fn building(archetype: *mut u8, prototype: *mut u8) -> *mut u8 {
    if archetype.is_null() {
        return new_object(prototype);
    }
    unsafe {
        let object = container(OBJECT, word(archetype, 0));
        set_word(object, LAYOUT, address(archetype));
        set_word(object, super::PROTOTYPE_OFFSET, address(prototype));
        object
    }
}

/// Add `key` as the next member of an object begun with [building] when the archetype names it
/// next with the same attributes: only its slot fills, and the layout stays shared.
///
/// # Safety
/// As [insert].
unsafe fn follow(object: *mut u8, key: *mut u8, attributes: u32, value: *mut u8) -> Option<Member> {
    unsafe {
        let count = word(object, COUNT);
        let layout = pointer(object, LAYOUT);
        if layout.is_null() || word(layout, 8) & SHARED == 0 || count >= word(layout, 0) {
            return None;
        }
        let at = HEADER + 8 * count as usize;
        let named = pointer(layout, at + 4);
        if !Name::of(key).matches(named, word(layout, at))
            || stored(word(layout, at)) != stored(attributes)
        {
            return None;
        }
        set_word(pointer(object, SLOTS), 4 * count as usize, address(value));
        set_word(object, COUNT, count + 1);
        Some(Member(count))
    }
}

/// Small objects stay ordered as they are built. Larger parsed objects append any unmatched
/// keys and resolve their order and duplicates together at the closing brace.
const SMALL_OBJECT: u32 = 16;

/// # Safety
/// `object` is an unpublished parser object, `key` is a string and `value` is a node or null.
/// The parser must call [finish_parsed] before exposing the object's members.
pub unsafe fn build(object: *mut u8, key: *mut u8, attributes: u32, value: *mut u8) {
    unsafe {
        if follow(object, key, attributes, value).is_some() {
            return;
        }
        let count = word(object, COUNT);
        if count < SMALL_OBJECT {
            put(object, find(object, Name::of(key)), key, attributes, value);
        } else {
            insert(object, key, attributes, value, true);
        }
    }
}

/// A member of a wide parsed object while the closing brace orders it. Its rank is first its
/// position, then its rank in property order.
#[derive(Clone, Copy)]
struct ParsedMember {
    rank: u32,
    key: u32,
    meta: u32,
    value: u32,
}

/// An order of parsed members.
#[derive(Clone, Copy)]
enum Sort {
    /// Equal keys together, the first occurrence first.
    ByKey,
    /// Property order: array indices ascending, then string keys in creation order.
    Property,
}

impl ParsedMember {
    fn key(&self) -> &'static [u8] {
        // SAFETY: a parsed member's key is a live string node.
        unsafe { crate::bytes(super::node(self.key)) }
    }

    // One copy serves both orders.
    #[inline(never)]
    fn before(&self, other: &Self, sort: Sort) -> bool {
        match sort {
            Sort::ByKey => (self.key(), self.rank) < (other.key(), other.rank),
            Sort::Property => {
                (self.meta & INDEX == 0, self.rank) < (other.meta & INDEX == 0, other.rank)
            }
        }
    }
}

/// Move the member at `root` down until no child sorts after it. Both heapsort passes share
/// one copy.
#[inline(never)]
fn sift(heap: &mut [ParsedMember], mut root: usize, sort: Sort) {
    loop {
        let left = 2 * root + 1;
        let child = match (heap.get(left), heap.get(left + 1)) {
            (Some(first), Some(second)) if first.before(second, sort) => left + 1,
            (Some(_), _) => left,
            (None, _) => return,
        };
        match (heap.get(root), heap.get(child)) {
            (Some(parent), Some(larger)) if parent.before(larger, sort) => heap.swap(root, child),
            _ => return,
        }
        root = child;
    }
}

/// Heapsort keeps the guest parser's stack use bounded.
fn heapsort(members: &mut [ParsedMember], sort: Sort) {
    for root in (0..members.len() / 2).rev() {
        sift(members, root, sort);
    }
    for end in (1..members.len()).rev() {
        members.swap(0, end);
        if let Some(heap) = members.get_mut(..end) {
            sift(heap, 0, sort);
        }
    }
}

/// Merge a wide object's repeated keys and put its members in property order. Sorting by key
/// brings repeats together, and each keeps its first position with its last key and value.
///
/// # Safety
/// `layout` is the private layout of a parser object, with `count` initialized entries.
unsafe fn order_parsed(object: *mut u8, layout: *mut u8, count: u32) {
    unsafe {
        let Some(size) = count.checked_mul(size_of::<ParsedMember>() as u32) else {
            panic!("JSON object too large");
        };
        // Scratch holds integers only, and no collection runs inside a parse.
        let scratch = crate::alloc(size).cast::<ParsedMember>();
        let slots = pointer(object, SLOTS);
        for i in 0..count {
            let at = HEADER + 8 * i as usize;
            scratch.add(i as usize).write(ParsedMember {
                rank: i,
                key: word(layout, at + 4),
                meta: word(layout, at),
                value: word(slots, 4 * i as usize),
            });
        }
        let members = core::slice::from_raw_parts_mut(scratch, count as usize);
        heapsort(members, Sort::ByKey);
        let mut unique = 0usize;
        for read in 0..members.len() {
            let Some(&member) = members.get(read) else {
                break;
            };
            match unique.checked_sub(1).and_then(|last| members.get_mut(last)) {
                Some(kept) if kept.key() == member.key() => {
                    *kept = ParsedMember {
                        rank: kept.rank,
                        ..member
                    };
                }
                _ => {
                    if let Some(kept) = members.get_mut(unique) {
                        *kept = member;
                    }
                    unique += 1;
                }
            }
        }
        let members = core::slice::from_raw_parts_mut(scratch, unique);
        for member in members.iter_mut() {
            if member.meta & INDEX != 0
                && let Some(index) = super::array_index(member.key())
            {
                member.rank = index;
            }
        }
        heapsort(members, Sort::Property);
        for (i, member) in members.iter().enumerate() {
            set_word(layout, HEADER + 8 * i, member.meta);
            set_word(layout, HEADER + 8 * i + 4, member.key);
            set_word(slots, 4 * i, member.value);
        }
        let removed = count as usize - unique;
        core::ptr::write_bytes(layout.add(HEADER + 8 * unique), 0, 8 * removed);
        core::ptr::write_bytes(slots.add(4 * unique), 0, 4 * removed);
        set_word(layout, 0, unique as u32);
        set_word(object, COUNT, unique as u32);
    }
}

/// Finish a parsed object and return its canonical layout for subsequent siblings.
///
/// # Safety
/// `object` was populated exclusively through [build].
pub unsafe fn finish_parsed(object: *mut u8) -> *mut u8 {
    unsafe {
        let count = word(object, COUNT);
        let layout = pointer(object, LAYOUT);
        if count > SMALL_OBJECT && word(layout, 8) & SHARED == 0 {
            order_parsed(object, layout, count);
        }
        finish(object)
    }
}

/// Finish an object begun with [building] and return its layout as the next archetype.
///
/// # Safety
/// As [build].
pub unsafe fn finish(object: *mut u8) -> *mut u8 {
    unsafe {
        let layout = pointer(object, LAYOUT);
        if !layout.is_null()
            && word(layout, 8) & SHARED != 0
            && word(object, COUNT) < word(layout, 0)
        {
            // Fewer keys than the archetype: keep the matched prefix in an own layout.
            own_layout(object, 0);
        }
        share(object)
    }
}

/// A fresh zeroed `OBJECT` or `ARRAY` node with room for `capacity` inline slots.
fn container(kind: u32, capacity: u32) -> *mut u8 {
    let shape: &'static [u32] = if kind == OBJECT {
        &OBJECT_SHAPE
    } else {
        &ARRAY_SHAPE
    };
    let node = allocate(NODE_BYTES, capacity, 4, shape);
    unsafe {
        set_word(node, 0, kind);
        if capacity != 0 {
            set_word(node, SLOTS, address(inline(node)));
            set_word(node, INLINE, capacity);
        }
    }
    node
}

/// The slots stored inline after a node.
fn inline(node: *mut u8) -> *mut u8 {
    node.wrapping_add(NODE_BYTES as usize)
}

/// Move a node's first `count` slots to `slots`. Inline slots left behind are cleared, so they
/// retain nothing.
///
/// # Safety
/// `node` is a live `OBJECT` or `ARRAY` node with `count` slots; `slots` has room for them.
unsafe fn move_slots(node: *mut u8, slots: *mut u8, count: u32) {
    unsafe {
        let old = pointer(node, SLOTS);
        if slots != old && count != 0 {
            core::ptr::copy_nonoverlapping(old, slots, 4 * count as usize);
            if old == inline(node) {
                core::ptr::write_bytes(old, 0, 4 * count as usize);
            }
        }
        set_word(node, SLOTS, address(slots));
    }
}

/// A fresh object with the given prototype and no members yet, with inline room for four.
pub fn new_object(prototype: *mut u8) -> *mut u8 {
    new_with_capacity(prototype, 4)
}

pub fn new_with_capacity(prototype: *mut u8, capacity: u32) -> *mut u8 {
    let object = container(OBJECT, capacity);
    unsafe { set_word(object, super::PROTOTYPE_OFFSET, address(prototype)) };
    object
}

/// A fresh object with `members`, enumerable and in order, and no prototype: a builder that
/// leaves the general [put] path out of modules that only build such objects.
///
/// # Safety
/// The keys are distinct live `STRING` nodes that name no array index, so their order is
/// property order; the values are live nodes or null.
pub unsafe fn literal<const N: usize>(members: [(*mut u8, *mut u8); N]) -> *mut u8 {
    unsafe { from_layout(new_layout(N as u32), members) }
}

/// Each result owns its two slots. Key and attribute changes detach the shared layout.
pub fn iterator_result(value: *mut u8, done: bool) -> *mut u8 {
    use super::keys;

    static mut RESULT: [u32; HEADER / 4 + 4] = [0; HEADER / 4 + 4];
    // SAFETY: the single guest thread initializes the layout with static keys
    // before sharing it. SHARED forces a private copy on the first change.
    unsafe {
        let layout = (&raw mut RESULT).cast::<u8>();
        set_word(layout, 8, SHARED | 2);
        from_layout(
            layout,
            [
                (keys::VALUE.node(), value),
                (keys::DONE.node(), boolean(done)),
            ],
        )
    }
}

/// # Safety
/// The layout has space for the given keys and starts empty or already describes
/// the same keys in the same order. The members meet the requirements of [literal].
unsafe fn from_layout<const N: usize>(
    layout: *mut u8,
    members: [(*mut u8, *mut u8); N],
) -> *mut u8 {
    let count = N as u32;
    let object = container(OBJECT, count);
    let slots = inline(object);
    unsafe {
        if word(layout, 0) == 0 {
            for (i, &(key, _)) in members.iter().enumerate() {
                let meta = Name::from_bytes(crate::bytes(key)).meta | member::ENUMERABLE;
                set_word(layout, HEADER + 8 * i, meta);
                set_word(layout, HEADER + 8 * i + 4, address(key));
            }
            set_word(layout, 0, count);
        }
        for (i, (_, value)) in members.into_iter().enumerate() {
            set_word(slots, 4 * i, address(value));
        }
        set_word(object, LAYOUT, address(layout));
        set_word(object, COUNT, count);
    }
    object
}

/// The layout of an object, to share with objects built alike.
///
/// # Safety
/// `object` is a live `OBJECT` node.
unsafe fn share(object: *mut u8) -> *mut u8 {
    unsafe {
        let layout = pointer(object, LAYOUT);
        if !layout.is_null() {
            set_word(layout, 8, word(layout, 8) | SHARED);
        }
        layout
    }
}

/// A copy of `object` and its prototype, sharing its layout until either changes its keys.
///
/// # Safety
/// `object` is a live, finished `OBJECT` node.
pub unsafe fn copy(object: *mut u8) -> *mut u8 {
    unsafe {
        let count = word(object, COUNT);
        let copy = container(OBJECT, count);
        set_word(
            copy,
            super::PROTOTYPE_OFFSET,
            word(object, super::PROTOTYPE_OFFSET),
        );
        if count != 0 {
            core::ptr::copy_nonoverlapping(
                pointer(object, SLOTS),
                inline(copy),
                4 * count as usize,
            );
        }
        set_word(copy, LAYOUT, address(share(object)));
        set_word(copy, COUNT, count);
        copy
    }
}

/// An empty array with room for `capacity` elements.
pub fn with_capacity(capacity: u32) -> *mut u8 {
    let array = container(ARRAY, capacity);
    unsafe { set_word(array, ARRAY_CAPACITY, capacity) };
    array
}

/// Materialized prefix of a live `ARRAY`. Higher indices can only occur in its property object.
///
/// # Safety
/// `array` is a live `ARRAY` node.
pub unsafe fn dense_length(array: *mut u8) -> u32 {
    unsafe { length(array).min(word(array, ARRAY_CAPACITY)) }
}

/// Dense element, or a hole for every index outside the materialized prefix.
///
/// # Safety
/// `array` is a live `ARRAY` node.
pub unsafe fn element(array: *mut u8, index: u32) -> *mut u8 {
    unsafe {
        if index >= dense_length(array) {
            return hole();
        }
        pointer(pointer(array, SLOTS), 4 * index as usize)
    }
}

/// A write that fits in the current buffer or its next geometric growth step.
/// A more distant index belongs in the array's ordered property object.
///
/// # Safety
/// `array` is a live `ARRAY`; `index` is below `u32::MAX`. `value` is a live node or null.
pub unsafe fn store_element(array: *mut u8, index: u32, value: *mut u8) -> bool {
    unsafe {
        let cap = word(array, ARRAY_CAPACITY);
        if index >= cap && (length(array) > cap || index >= cap.saturating_mul(2).max(4)) {
            return false;
        }
        write_dense(array, index, value);
        true
    }
}

unsafe fn write_dense(array: *mut u8, index: u32, value: *mut u8) {
    unsafe {
        let length = word(array, COUNT);
        if index >= length {
            let needed = index + 1;
            let capacity = word(array, ARRAY_CAPACITY);
            if needed > capacity {
                let grown = needed.max(capacity.saturating_mul(2)).max(4);
                move_slots(array, new_pointers(grown), length);
                set_word(array, ARRAY_CAPACITY, grown);
            }
            let elements = pointer(array, SLOTS);
            for i in length..index {
                set_word(elements, 4 * i as usize, address(hole()));
            }
            set_word(array, COUNT, needed);
        }
        set_word(pointer(array, SLOTS), 4 * index as usize, address(value));
    }
}

/// Make an index absent in the dense prefix. Extend the logical length if needed.
///
/// # Safety
/// `array` is a live `ARRAY`; `index` is below `u32::MAX`.
pub unsafe fn make_hole(array: *mut u8, index: u32) {
    unsafe {
        if index >= length(array) {
            set_length(array, index + 1);
        } else if index < dense_length(array) {
            write_dense(array, index, hole());
        }
    }
}

/// Resize without allocating storage for holes outside the dense prefix.
///
/// # Safety
/// `array` is a live `ARRAY`; any truncated properties have already been removed.
pub unsafe fn set_length(array: *mut u8, len: u32) {
    unsafe {
        for i in length(array)..len.min(word(array, ARRAY_CAPACITY)) {
            set_word(pointer(array, SLOTS), 4 * i as usize, address(hole()));
        }
        set_word(array, COUNT, len);
    }
}

/// Append to an array under construction.
///
/// # Safety
/// The live `ARRAY` has only dense elements, and room in its length for one more.
pub unsafe fn push(array: *mut u8, value: *mut u8) {
    unsafe { write_dense(array, length(array), value) }
}

/// The array's length.
///
/// # Safety
/// `array` is a live `ARRAY` node.
pub unsafe fn length(array: *mut u8) -> u32 {
    unsafe { word(array, COUNT) }
}

/// Lazy ordinary-property object attached to an `ARRAY` node at offset 12 (traced by
/// `ARRAY_SHAPE`), holding sparse and reconfigured indices, named properties and any overridden prototype.
///
/// # Safety
/// `array` is a live `ARRAY` node.
pub unsafe fn array_properties(array: *mut u8, create: bool) -> *mut u8 {
    unsafe {
        let existing = pointer(array, super::PROTOTYPE_OFFSET);
        if !existing.is_null() || !create {
            return existing;
        }
        let object = new_object(core::ptr::null_mut());
        set_word(array, super::PROTOTYPE_OFFSET, address(object));
        object
    }
}
