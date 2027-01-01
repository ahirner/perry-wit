//! Select a single member on the fresh parsed tree, before allocating native storage.
use alloc::{boxed::Box, collections::BTreeMap, vec::Vec};
use perry_rt_sys::{
    bytes,
    json::{
        field_index, integer_token, key_cmp,
        kind::*,
        node, object,
        sequence::{Bounds, Event},
        word,
    },
    layout::descriptor as d,
};

type Node = *mut u8;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Edits(core::num::NonZeroUsize);

impl Edits {
    const KEEP: Self = Self(core::num::NonZeroUsize::MIN);
}

#[derive(Clone, Copy)]
enum Change {
    Integer { bits: u64, signed: bool },
    Child(Edge),
}

#[derive(Clone, Copy)]
struct Edge {
    index: u32,
    key: Node,
    edits: Edits,
    previous: Edits,
}

impl Edge {
    fn before(self, other: Self) -> bool {
        if self.key.is_null() {
            self.index < other.index
        } else {
            unsafe { bytes(self.key) < bytes(other.key) }
        }
    }
}

#[derive(Default)]
struct Selector {
    changes: Vec<Change>,
    nested: BTreeMap<(u32, Node), Option<Edits>>,
}

impl d::Alternatives<Edits> for (&mut Selector, Node) {
    fn test(&mut self, schema: u32) -> Option<Edits> {
        self.0.check(schema, self.1, false)
    }

    fn unchanged(&self, edits: Edits) -> bool {
        edits == Edits::KEEP
    }

    fn compare(&self, a: Edits, b: Edits) -> d::PathOrder {
        self.0.difference(a, b)
    }
}

impl Selector {
    fn add(&mut self, change: Change) -> Edits {
        self.changes.push(change);
        Edits(core::num::NonZeroUsize::new(self.changes.len() + 1).unwrap())
    }

    fn change(&self, edits: Edits) -> Option<Change> {
        Some(self.changes[edits.0.get().checked_sub(2)?])
    }

    fn head(&self, edits: Edits) -> Option<Edge> {
        match self.change(edits) {
            Some(Change::Child(edge)) => Some(edge),
            _ => None,
        }
    }

    /// Siblings are in input order. The first differing path decides unless
    /// the other list ended at the common prefix.
    fn difference(&self, mut a: Edits, mut b: Edits) -> d::PathOrder {
        use d::PathOrder::*;
        if a == b {
            return Equal;
        }
        if a == Edits::KEEP {
            return LeftPrefix;
        }
        if b == Edits::KEEP {
            return RightPrefix;
        }
        let mut first: Option<Edge> = None;
        let mut last_a = None;
        let mut last_b = None;
        let mut result = Equal;
        loop {
            let (left, right) = (self.head(a), self.head(b));
            let (edge, diff) = match (left, right) {
                (Some(l), Some(r)) if l.index == r.index => (l, self.difference(l.edits, r.edits)),
                (Some(l), r) if r.is_none_or(|r| r.index < l.index) => (l, RightPrefix),
                (_, Some(r)) => (r, LeftPrefix),
                _ => break,
            };
            let advance = |head: Option<Edge>, at: &mut Edits, last: &mut Option<Edge>| {
                if let Some(next) = head
                    && next.index == edge.index
                {
                    *at = next.previous;
                    if last.is_none_or(|x| x.before(next)) {
                        *last = Some(next);
                    }
                }
            };
            advance(left, &mut a, &mut last_a);
            advance(right, &mut b, &mut last_b);
            if diff != Equal && first.is_none_or(|x| edge.before(x)) {
                first = Some(edge);
                result = diff;
            }
        }
        let Some(key) = first else { return Equal };
        result.with_suffix(
            last_a.is_some_and(|x| key.before(x)),
            last_b.is_some_and(|x| key.before(x)),
        )
    }

    fn extend(&mut self, previous: Edits, index: u32, key: Node, edits: Edits) -> Edits {
        if edits == Edits::KEEP {
            return previous;
        }
        self.add(Change::Child(Edge {
            index,
            key,
            edits,
            previous,
        }))
    }

    // Keep tree insertion off the recursive Wasm shadow stack.
    #[inline(never)]
    fn save(&mut self, schema: u32, value: Node, result: Option<Edits>) {
        self.nested.insert((schema, value), result);
    }

    fn select(&mut self, schema: u32, value: Node) -> Option<Match<'_>> {
        self.changes.clear();
        self.nested.clear();
        let edits = self.choose(schema, value)?;
        let table = schema as *const u32;
        // The layout belongs to the whole union. Its element descriptor follows the member table.
        let output = match unsafe { table.add(2 + 2 * d::union_members(table).len()).read() } {
            0 => Output::Graph,
            item => Output::Array {
                repr: unsafe { d::header(item) }.1,
                null_marker: item & d::NULL_ALLOWED != 0,
            },
        };
        Some(Match {
            selector: self,
            value,
            edits,
            output,
        })
    }

    #[inline(always)]
    fn choose(&mut self, schema: u32, value: Node) -> Option<Edits> {
        if value.is_null() {
            return None;
        }
        let members = unsafe { d::union_members(schema as *const u32) };
        let tag = unsafe { word(value, 0) };
        d::UnionKey::Graph(tag).select(members, &mut (self, value))
    }

    fn check(&mut self, mut schema: u32, value: Node, shared: bool) -> Option<Edits> {
        let tag = if value.is_null() {
            UNDEFINED
        } else {
            unsafe { word(value, 0) }
        };
        let (desc, kind) = loop {
            let desc = node(schema & d::SCHEMA_MASK as u32);
            if tag == NULL && schema & d::NULL_ALLOWED != 0
                || tag == UNDEFINED && schema & d::UNDEFINED_ALLOWED != 0
            {
                return Some(Edits::KEEP);
            }
            let kind = unsafe { word(desc, 0) };
            match kind {
                d::JSON_VALUE => {
                    schema = unsafe { word(desc, 4) };
                    if schema == 0 {
                        return Some(Edits::KEEP);
                    }
                }
                d::JSON_VALUE_UNION => {
                    let arms = unsafe { d::union_members(desc.cast()) };
                    let i = d::UnionKey::Graph(tag).next_member(arms, 0);
                    schema = arms.get(i)?[1];
                }
                d::JSON_CHOICE => break (desc, kind),
                d::ARRAY | d::RECORD | d::JSON_DICTIONARY | d::JSON_VARIANT if shared => {
                    break (desc, kind);
                }
                _ => return self.validate(desc, value, kind, tag),
            }
        };
        let key = (desc as u32, value);
        if let Some(answer) = self.nested.get(&key) {
            return *answer;
        }
        let answer = if kind == d::JSON_CHOICE {
            self.choose(key.0, value)
        } else {
            self.validate(desc, value, kind, tag)
        };
        self.save(key.0, value, answer);
        answer
    }

    fn validate(&mut self, desc: Node, value: Node, kind: u32, tag: u32) -> Option<Edits> {
        let null = core::ptr::null_mut();
        let mut edits = Edits::KEEP;
        unsafe {
            let n = word(desc, 4);
            let field = |i: u32| desc.add(8 + i as usize * 12);
            match (kind, tag) {
                (d::NUMBER, NUMBER) | (d::BOOLEAN, BOOLEAN) => {}
                (d::STRING, STRING) if n == 0 || bytes(value) == bytes(node(n)) => {}
                (d::SIGNED_INT | d::UNSIGNED_INT, NUMBER) => {
                    let signed = kind == d::SIGNED_INT;
                    let bits = integer_token(value).read().bits(signed)?;
                    return Some(self.add(Change::Integer { bits, signed }));
                }
                (d::ARRAY, ARRAY) => {
                    let length = object::length(value) as usize;
                    let types = core::slice::from_raw_parts(
                        desc.add(24).cast::<u32>(),
                        word(desc, 12) as usize,
                    );
                    let bounds = Bounds {
                        required: word(desc, 16),
                        rest: word(desc, 20),
                    };
                    if bounds.next(types, length, length, Event::End) == 0 {
                        return None;
                    }
                    for i in 0..length {
                        let child = bounds.next(types, i, length, Event::Item);
                        if child == 0 {
                            return None;
                        }
                        let changes = self.check(child, object::element(value, i as u32), true)?;
                        edits = self.extend(edits, i as u32, null, changes);
                    }
                }
                (d::RECORD | d::JSON_DICTIONARY, OBJECT) => {
                    let mut needed = if kind == d::RECORD {
                        word(field(n), 12)
                    } else {
                        0
                    };
                    for (i, m) in object::members(value).enumerate() {
                        let key = object::key(value, m);
                        let child = if kind == d::RECORD {
                            let j = field_index(word(field(n), 8) as *const u32, n, |s| {
                                key_cmp(bytes(key), s)
                            });
                            if j == n {
                                continue;
                            }
                            let child = word(field(j), 4);
                            let ty = node(child & d::SCHEMA_MASK as u32);
                            if child & d::UNDEFINED_ALLOWED == 0
                                && !(word(ty, 0) == d::JSON_VALUE && word(ty, 4) == 0)
                            {
                                needed -= 1
                            }
                            child
                        } else {
                            word(node(n), d::DICTIONARY_VALUE_SCHEMA as usize)
                        };
                        let changes = self.check(child, object::slot(value, m), true)?;
                        edits = self.extend(edits, i as u32, key, changes);
                    }
                    if needed != 0 {
                        return None;
                    }
                }
                (d::JSON_VARIANT, OBJECT) => {
                    let mut name = null;
                    let mut payload = (0, null, null);
                    for (i, m) in object::members(value).enumerate() {
                        let key = object::key(value, m);
                        match bytes(key) {
                            b"tag" => name = object::slot(value, m),
                            b"val" => payload = (i as u32, key, object::slot(value, m)),
                            _ => {}
                        }
                    }
                    if name.is_null() || word(name, 0) != STRING {
                        return None;
                    }
                    for i in 0..n {
                        if bytes(node(word(field(i), 0))) == bytes(name) {
                            let child = word(field(i), 4);
                            if child != 0 {
                                let changes = self.check(child, payload.2, true)?;
                                edits = self.extend(edits, payload.0, payload.1, changes);
                            }
                            return Some(edits);
                        }
                    }
                    return None;
                }
                _ => return None,
            }
        }
        Some(edits)
    }

    fn apply(&self, value: Node, mut edits: Edits) -> Node {
        unsafe {
            if let Some(Change::Integer { bits, signed }) = self.change(edits) {
                return perry_rt_sys::json::declared_integer(bits, signed);
            }
            while let Some(edge) = self.head(edits) {
                if edge.key.is_null() {
                    let new = self.apply(object::element(value, edge.index), edge.edits);
                    object::store_element(value, edge.index, new);
                } else {
                    let member = object::member(value, edge.index).unwrap();
                    let new = self.apply(object::slot(value, member), edge.edits);
                    object::set_slot(value, member, new);
                }
                edits = edge.previous;
            }
        }
        value
    }
}

type State = Option<Box<Selector>>;

enum Output {
    Graph,
    Array { repr: d::Repr, null_marker: bool },
}

struct Match<'a> {
    selector: &'a Selector,
    value: Node,
    edits: Edits,
    output: Output,
}

impl Match<'_> {
    fn materialize(self) -> Node {
        let Self {
            selector,
            value,
            mut edits,
            output,
        } = self;
        let Output::Array { repr, null_marker } = output else {
            return selector.apply(value, edits);
        };
        // Array edits run from the last changed element back to the first.
        unsafe {
            perry_rt_sys::dense_array(repr.elements(), object::length(value), |i| {
                let mut child = object::element(value, i);
                if let Some(edge) = selector.head(edits)
                    && edge.index == i
                {
                    edits = edge.previous;
                    if let d::Repr::Integer(_) = repr
                        && let Some(Change::Integer { bits, .. }) = selector.change(edge.edits)
                    {
                        return bits;
                    }
                    child = selector.apply(child, edge.edits);
                }
                // All parsed headers carry at least 16 bytes. Only numbers, booleans and
                // bigints use the payload at byte 8. String headers can be word-aligned.
                let data = child.add(8).cast::<u64>().read_unaligned();
                repr.json_element(word(child, 0), null_marker, child as u32, data)
            })
        }
    }
}

/// # Safety
/// The schema and input tree stay live through selection. The parsed tree is
/// exclusively owned by this decode, so only the winner may update its slots.
#[unsafe(no_mangle)]
unsafe extern "C" fn perry_json_select(state: &mut State, schema: u32, value: Node) -> Node {
    state
        .get_or_insert_default()
        .select(schema, value)
        .map_or(core::ptr::null_mut(), Match::materialize)
}

#[unsafe(no_mangle)]
extern "C" fn perry_json_finish(state: &mut State) {
    *state = None;
}
