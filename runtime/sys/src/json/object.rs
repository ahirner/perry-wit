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
use super::{NODE_BYTES, address, kind::*, member, pointer, set_word, word};

/// `OBJECT`: its layout. `ARRAY`: the capacity of its element array.
pub const LAYOUT: usize = 8;
/// `OBJECT`: its slots. `ARRAY`: its elements.
pub const SLOTS: usize = 16;
/// `OBJECT`: its member count. `ARRAY`: its length.
pub const COUNT: usize = super::MEMBER_COUNT;
/// An `ARRAY`'s element capacity.
const ARRAY_CAPACITY: usize = 8;
/// The capacity of the slots or elements stored inline after the node.
const INLINE: usize = 24;
/// Nodes trace their layout, prototype and out-of-line slots, then every inline slot.
static OBJECT_SHAPE: [u32; 5] = [
    crate::TAIL | NODE_BYTES,
    3,
    LAYOUT as u32,
    super::PROTOTYPE_OFFSET as u32,
    SLOTS as u32,
];
static ARRAY_SHAPE: [u32; 3] = [crate::TAIL | NODE_BYTES, 1, SLOTS as u32];

/// A layout shared by several objects; it never changes.
const SHARED: u32 = 1 << 31;
/// Layout header: `[count, 0, capacity | SHARED, 0]`, then entries `[meta, key]` where `meta` is
/// the key's byte length above its attribute byte. The stride traces each entry's key.
const HEADER: usize = 16;
static LAYOUT_SHAPE: [u32; 3] = [8, 1, 4];
static POINTERS: [u32; 3] = [4, 1, 0];
/// Attribute byte bits of a canonical array-index key and of an atom key.
const INDEX: u32 = 1 << 6;
const ATOM: u32 = 1 << 7;
/// Key lengths a layout entry records; longer keys compare their bytes.
const LENGTHS: u32 = 0x00ff_ffff;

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

/// Shared nodes of the integers below 256, zeroed (so they take no data) until first used.
static mut INTEGERS: [Static; 256] = [const { Static([0; 8]) }; 256];

/// The shared node of a small non-negative integer, which nothing writes.
pub fn small_integer(value: f64) -> Option<*mut u8> {
    let index = value as u32;
    if index >= 256 || f64::from(index).to_bits() != value.to_bits() {
        return None;
    }
    // SAFETY: the index is in bounds, and the single guest thread fills a node before sharing
    // it, with the value its position fixes.
    unsafe {
        let node = (&raw mut INTEGERS)
            .cast::<Static>()
            .add(index as usize)
            .cast::<u8>();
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

/// A property key: string bytes or a symbol's identity.
#[derive(Clone, Copy)]
pub enum Key<'a> {
    String(&'a [u8]),
    Symbol(u32),
}

impl<'a> Key<'a> {
    /// The key a `STRING` or `SYMBOL` node names.
    ///
    /// # Safety
    /// `key` is a live `STRING` or `SYMBOL` node.
    pub unsafe fn of(key: *mut u8) -> Key<'static> {
        unsafe {
            if word(key, 0) == SYMBOL {
                Key::Symbol(word(key, 8))
            } else {
                Key::String(string_bytes(key))
            }
        }
    }

    /// The length a layout entry records for the key.
    fn length(self) -> u32 {
        match self {
            Self::String(bytes) => u32::try_from(bytes.len()).map_or(LENGTHS, |n| n.min(LENGTHS)),
            Self::Symbol(_) => 0,
        }
    }

    /// # Safety
    /// `key` is a live `STRING` or `SYMBOL` node.
    unsafe fn names(self, key: *mut u8) -> bool {
        unsafe {
            match self {
                Self::String(name) => word(key, 0) == STRING && string_bytes(key) == name,
                Self::Symbol(id) => word(key, 0) == SYMBOL && word(key, 8) == id,
            }
        }
    }

    /// The attribute bits a layout derives from the key itself.
    fn bits(self) -> u32 {
        match self {
            Self::Symbol(_) => member::SYMBOL_KEY,
            Self::String(bytes) if super::array_index(bytes).is_some() => INDEX,
            Self::String(_) => 0,
        }
    }
}

/// A key with its node, derived once per property access. A layout entry holding the same node
/// matches by address; an atom differs from every other atom entry, and other entries match
/// only with the same recorded length and bytes.
#[derive(Clone, Copy)]
pub struct Name<'a> {
    key: Key<'a>,
    node: *mut u8,
    /// The entry meta bits that rule a key out: its length field mismatching, or both atoms.
    meta: u32,
}

impl Name<'static> {
    /// # Safety
    /// `node` is a live `STRING` or `SYMBOL` node.
    pub unsafe fn of(node: *mut u8) -> Self {
        unsafe {
            let key = Key::of(node);
            Self {
                key,
                node,
                meta: key.length() << 8 | atom(node),
            }
        }
    }
}

/// [ATOM] for a compiled property name.
///
/// # Safety
/// `node` is a live `STRING` or `SYMBOL` node.
unsafe fn atom(node: *mut u8) -> u32 {
    unsafe {
        if word(node, 0) == STRING && word(node, super::STRING_FLAGS) & super::ATOM != 0 {
            ATOM
        } else {
            0
        }
    }
}

impl<'a> Name<'a> {
    pub fn key(self) -> Key<'a> {
        self.key
    }
}

impl<'a> From<Key<'a>> for Name<'a> {
    fn from(key: Key<'a>) -> Self {
        Self {
            key,
            node: core::ptr::null_mut(),
            meta: key.length() << 8,
        }
    }
}

/// # Safety
/// `node` is a live `STRING` node.
unsafe fn string_bytes(node: *mut u8) -> &'static [u8] {
    unsafe { core::slice::from_raw_parts(pointer(node, 8), word(node, 12) as usize) }
}

/// A member position of one object, valid until that object's keys change.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Member(u32);

/// A zeroed block of `header` bytes and `count` items of `stride` bytes. A size past the
/// address space saturates, which the allocator rejects like exhausted memory.
fn allocate(header: u32, count: u32, stride: u32, shape: &'static [u32]) -> *mut u8 {
    let size = count.saturating_mul(stride).saturating_add(header);
    // SAFETY: the static shapes describe the pointer words of layouts and pointer arrays.
    let block = unsafe { crate::alloc_shaped(size, shape) };
    unsafe { core::ptr::write_bytes(block, 0, size as usize) };
    block
}

fn new_layout(capacity: u32) -> *mut u8 {
    let layout = allocate(HEADER as u32, capacity, 8, &LAYOUT_SHAPE);
    unsafe { set_word(layout, 8, capacity) };
    layout
}

fn new_pointers(capacity: u32) -> *mut u8 {
    if capacity == 0 {
        return core::ptr::null_mut();
    }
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
    unsafe { word(pointer(object, LAYOUT), HEADER + 8 * member.0 as usize) & 0x3f }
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
pub unsafe fn set_slot(object: *mut u8, member: Member, value: *mut u8) {
    unsafe {
        set_word(
            pointer(object, SLOTS),
            4 * member.0 as usize,
            address(value),
        )
    }
}

/// The member named `key`, if any.
///
/// # Safety
/// `object` is a live `OBJECT` node.
pub unsafe fn find(object: *mut u8, name: Name) -> Option<Member> {
    unsafe {
        let layout = pointer(object, LAYOUT);
        (0..word(object, COUNT)).map(Member).find(|member| {
            let at = HEADER + 8 * member.0 as usize;
            let stored = pointer(layout, at + 4);
            stored == name.node || {
                let meta = word(layout, at);
                meta >> 8 == name.meta >> 8
                    && meta & name.meta & ATOM == 0
                    && name.key.names(stored)
            }
        })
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
        let old = pointer(object, SLOTS);
        let slots = if word(object, INLINE) >= capacity {
            inline(object)
        } else {
            new_pointers(capacity)
        };
        if count != 0 {
            core::ptr::copy_nonoverlapping(
                layout.add(HEADER),
                fresh.add(HEADER),
                8 * count as usize,
            );
            if slots != old {
                core::ptr::copy_nonoverlapping(old, slots, 4 * count as usize);
            }
        }
        abandon(object, old, slots, count);
        set_word(fresh, 0, count);
        set_word(object, LAYOUT, address(fresh));
        set_word(object, SLOTS, address(slots));
        fresh
    }
}

/// The position a new key takes in property order.
///
/// # Safety
/// `layout` holds `count` entries.
unsafe fn position(layout: *mut u8, count: u32, key: Key) -> u32 {
    let bits = |i: u32| unsafe { word(layout, HEADER + 8 * i as usize) };
    match key {
        Key::Symbol(_) => count,
        Key::String(bytes) => match super::array_index(bytes) {
            Some(index) => (0..count)
                .find(|&i| {
                    bits(i) & INDEX == 0
                        || unsafe {
                            super::array_index(string_bytes(pointer(
                                layout,
                                HEADER + 8 * i as usize + 4,
                            )))
                        }
                        .is_some_and(|other| other > index)
                })
                .unwrap_or(count),
            None => (0..count)
                .find(|&i| bits(i) & member::SYMBOL_KEY != 0)
                .unwrap_or(count),
        },
    }
}

/// Add a member that `object` does not have yet, in property order.
///
/// # Safety
/// `object` is a live `OBJECT` node without a member named by `key`, a live `STRING` or `SYMBOL`
/// node; `value` is a live node or null.
pub unsafe fn insert(object: *mut u8, key: *mut u8, attributes: u32, value: *mut u8) -> Member {
    unsafe {
        if let Some(member) = follow(object, key, attributes, value) {
            return member;
        }
        let layout = own_layout(object, 1);
        let count = word(object, COUNT);
        let name = Name::of(key);
        let at = position(layout, count, name.key);
        let entries = layout.add(HEADER);
        let slots = pointer(object, SLOTS);
        core::ptr::copy(
            entries.add(8 * at as usize),
            entries.add(8 * (at as usize + 1)),
            8 * (count - at) as usize,
        );
        core::ptr::copy(
            slots.add(4 * at as usize),
            slots.add(4 * (at as usize + 1)),
            4 * (count - at) as usize,
        );
        let meta = name.meta | (attributes & 0x3f & !member::SYMBOL_KEY) | name.key.bits();
        set_word(entries, 8 * at as usize, meta);
        set_word(entries, 8 * at as usize + 4, address(key));
        set_word(slots, 4 * at as usize, address(value));
        set_word(layout, 0, count + 1);
        set_word(object, COUNT, count + 1);
        Member(at)
    }
}

/// Remove a member.
///
/// # Safety
/// `object` is a live `OBJECT` node with a member at `member`.
pub unsafe fn remove(object: *mut u8, member: Member) {
    unsafe {
        let layout = own_layout(object, 0);
        let count = word(object, COUNT);
        let at = member.0 as usize;
        let entries = layout.add(HEADER);
        let slots = pointer(object, SLOTS);
        core::ptr::copy(
            entries.add(8 * (at + 1)),
            entries.add(8 * at),
            8 * (count as usize - at - 1),
        );
        core::ptr::copy(
            slots.add(4 * (at + 1)),
            slots.add(4 * at),
            4 * (count as usize - at - 1),
        );
        set_word(layout, 0, count - 1);
        set_word(object, COUNT, count - 1);
    }
}

/// Replace a member's attributes, keeping its key-derived bits.
///
/// # Safety
/// As [remove].
pub unsafe fn set_attributes(object: *mut u8, member: Member, attributes: u32) {
    unsafe {
        if self::attributes(object, member) == attributes & 0x3f {
            return;
        }
        let layout = own_layout(object, 0);
        let at = HEADER + 8 * member.0 as usize;
        let meta = word(layout, at);
        let derived = meta & (INDEX | ATOM | member::SYMBOL_KEY);
        set_word(
            layout,
            at,
            meta & !0xff | derived | (attributes & 0x3f & !member::SYMBOL_KEY),
        );
    }
}

/// Set the member named by `key`, adding it in property order when absent.
///
/// # Safety
/// As [insert], except that `object` may already have the member.
pub unsafe fn put(object: *mut u8, key: *mut u8, attributes: u32, value: *mut u8) -> Member {
    unsafe {
        match find(object, Name::of(key)) {
            Some(member) => {
                set_attributes(object, member, attributes);
                set_slot(object, member, value);
                member
            }
            None => insert(object, key, attributes, value),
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
        let stored = pointer(layout, at + 4);
        let flags = |bits: u32| bits & 0x3f & !member::SYMBOL_KEY;
        if !(stored == key || Key::of(key).names(stored))
            || flags(word(layout, at)) != flags(attributes)
        {
            return None;
        }
        set_word(pointer(object, SLOTS), 4 * count as usize, address(value));
        set_word(object, COUNT, count + 1);
        Some(Member(count))
    }
}

/// Set a member of an object begun with [building]: the archetype's next key with the same
/// attributes only fills its slot, and any other key gives the object its own layout.
///
/// # Safety
/// As [put]; an object following an archetype is unfinished.
pub unsafe fn build(object: *mut u8, key: *mut u8, attributes: u32, value: *mut u8) {
    unsafe {
        if follow(object, key, attributes, value).is_none() {
            put(object, key, attributes, value);
        }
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
pub(super) fn container(kind: u32, capacity: u32) -> *mut u8 {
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

/// Clear the `count` inline slots a node left for `slots`, so they retain nothing.
///
/// # Safety
/// `node` is a live `OBJECT` or `ARRAY` node whose slots were `old`.
unsafe fn abandon(node: *mut u8, old: *mut u8, slots: *mut u8, count: u32) {
    if old == inline(node) && slots != old {
        unsafe { core::ptr::write_bytes(old, 0, 4 * count as usize) };
    }
}

/// A fresh object with the given prototype and no members yet, with inline room for four.
pub fn new_object(prototype: *mut u8) -> *mut u8 {
    let object = container(OBJECT, 4);
    unsafe { set_word(object, super::PROTOTYPE_OFFSET, address(prototype)) };
    object
}

/// A fresh object with `members`, enumerable and in order, and no prototype.
///
/// # Safety
/// The keys are distinct live `STRING` nodes that name no array index, so their order is
/// property order; the values are live nodes or null.
pub unsafe fn literal<const N: usize>(members: [(*mut u8, *mut u8); N]) -> *mut u8 {
    let count = N as u32;
    let object = container(OBJECT, count);
    let layout = new_layout(count);
    let slots = inline(object);
    unsafe {
        for (i, (key, value)) in members.into_iter().enumerate() {
            let meta = Key::of(key).length() << 8 | member::ENUMERABLE;
            set_word(layout, HEADER + 8 * i, meta);
            set_word(layout, HEADER + 8 * i + 4, address(key));
            set_word(slots, 4 * i, address(value));
        }
        set_word(layout, 0, count);
        set_word(object, LAYOUT, address(layout));
        set_word(object, COUNT, count);
    }
    object
}

/// The layout of an object, to share with objects built alike.
///
/// # Safety
/// `object` is a live `OBJECT` node.
pub unsafe fn share(object: *mut u8) -> *mut u8 {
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

/// A fresh array of `length` elements, all holes until set.
pub fn new_array(length: u32) -> *mut u8 {
    let array = with_capacity(length);
    unsafe {
        let elements = pointer(array, SLOTS);
        for i in 0..length as usize {
            set_word(elements, 4 * i, address(hole()));
        }
        set_word(array, COUNT, length);
    }
    array
}

/// An array's element at `index`, a hole being the `ABSENT` node; null past the end.
///
/// # Safety
/// `array` is a live `ARRAY` node.
pub unsafe fn element(array: *mut u8, index: u32) -> *mut u8 {
    unsafe {
        if index >= word(array, COUNT) {
            return core::ptr::null_mut();
        }
        pointer(pointer(array, SLOTS), 4 * index as usize)
    }
}

/// Set element `index`, growing the array with holes; `value` is a live node, null for
/// `undefined`, or [hole] to delete.
///
/// # Safety
/// `array` is a live `ARRAY` node; `index` is an array index, below `u32::MAX`.
pub unsafe fn set_element(array: *mut u8, index: u32, value: *mut u8) {
    unsafe {
        let length = word(array, COUNT);
        if index >= length {
            let needed = index + 1;
            let capacity = word(array, ARRAY_CAPACITY);
            if needed > capacity {
                let grown = needed.max(capacity.saturating_mul(2)).max(4);
                let elements = new_pointers(grown);
                let old = pointer(array, SLOTS);
                if length != 0 {
                    core::ptr::copy_nonoverlapping(old, elements, 4 * length as usize);
                }
                abandon(array, old, elements, length);
                set_word(array, ARRAY_CAPACITY, grown);
                set_word(array, SLOTS, address(elements));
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

/// Append an element.
///
/// # Safety
/// As [set_element].
pub unsafe fn push(array: *mut u8, value: *mut u8) {
    unsafe { set_element(array, word(array, COUNT), value) }
}

/// The array's length.
///
/// # Safety
/// `array` is a live `ARRAY` node.
pub unsafe fn length(array: *mut u8) -> u32 {
    unsafe { word(array, COUNT) }
}
