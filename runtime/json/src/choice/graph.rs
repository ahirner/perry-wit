use alloc::boxed::Box;
use perry_rt_sys::{
    bytes,
    json::{
        field_descriptor, integer_token,
        kind::{self, *},
        lookup_field, node, object, record_meta,
        sequence::Event,
        variant_case, word,
    },
    layout::descriptor::{self as d, Codec, UnionKey},
};

use super::{Change, Edits, Node, PathOrder, Selector};

fn matches_text(value: Node, detail: u32) -> bool {
    detail == 0 || unsafe { bytes(value) == bytes(node(detail)) }
}

impl Selector {
    // Keep tree insertion off the recursive Wasm shadow stack.
    #[inline(never)]
    fn save(&mut self, schema: u32, value: Node, result: Option<Edits>) {
        self.nested.insert((schema, value), result);
    }

    #[inline(always)]
    fn choose(&mut self, schema: u32, value: Node) -> Option<Edits> {
        if value.is_null() {
            return None;
        }
        let members = unsafe { d::union_members(schema as *const u32) };
        let tag = unsafe { word(value, 0) };
        let key = UnionKey::Graph(tag);
        let mut i = 0;
        let mut best = None;
        loop {
            let at = key.next_member(members, i);
            if at == members.len() {
                break;
            }
            let child = members[at][1];
            if let Some(result) = self.check(child, value, false) {
                if result.empty() {
                    return Some(result);
                }
                if match best {
                    Some(prior) => matches!(
                        self.difference(result, prior),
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

    fn scalar(&mut self, kind: u32, detail: u32, tag: u32, value: Node) -> Option<Edits> {
        match (Codec::of(kind), tag, detail) {
            (Codec::Number, kind::NUMBER, _) | (Codec::Boolean, kind::BOOLEAN, _) => {}
            (Codec::String, kind::STRING, _) if matches_text(value, detail) => {}
            (codec @ (Codec::Signed | Codec::Unsigned), kind::NUMBER, 64) => {
                let signed = matches!(codec, Codec::Signed);
                let bits = unsafe { integer_token(value).read() }.bits(signed)?;
                return Some(self.add(Change::Integer { bits, signed }));
            }
            _ => return None,
        }
        Some(Edits::keep())
    }

    fn check(&mut self, mut schema: u32, value: Node, shared: bool) -> Option<Edits> {
        let tag = if value.is_null() {
            UNDEFINED
        } else {
            unsafe { word(value, 0) }
        };
        let (desc, kind) = loop {
            let desc = node(schema & d::SCHEMA_MASK);
            if tag == NULL && d::Absent::Null.allowed(schema)
                || tag == UNDEFINED && d::Absent::Undefined.allowed(schema)
            {
                return Some(Edits::keep());
            }
            let kind = unsafe { word(desc, 0) };
            match kind {
                d::JSON_VALUE => {
                    schema = unsafe { word(desc, 4) };
                    if schema == 0 {
                        return Some(Edits::keep());
                    }
                }
                d::JSON_VALUE_UNION => {
                    let arms = unsafe { d::union_members(desc.cast()) };
                    let i = UnionKey::Graph(tag).next_member(arms, 0);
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
        let mut edits = Edits::keep();
        unsafe {
            let n = word(desc, 4);
            match (kind, tag) {
                (d::ARRAY, ARRAY) => {
                    let length = object::length(value) as usize;
                    let (bounds, types) = d::sequence_fields(desc.cast());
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
                    let record = (kind == d::RECORD).then(|| record_meta(desc, n));
                    let mut supplied = 0;
                    for (i, m) in object::members(value).enumerate() {
                        let key = object::key(value, m);
                        let child = if let Some(&[_, _, table, _]) = record {
                            let j = lookup_field(table as *const u32, n, bytes(key));
                            if j == n {
                                continue;
                            }
                            let child = field_descriptor(desc, j)[1];
                            supplied = d::count_input(supplied, child);
                            child
                        } else {
                            word(node(n), d::DICTIONARY_VALUE_SCHEMA as usize)
                        };
                        let changes = self.check(child, object::slot(value, m), true)?;
                        edits = self.extend(edits, i as u32, key, changes);
                    }
                    if record.is_some_and(|meta| supplied != meta[3]) {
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
                    let case = variant_case(desc, name)?;
                    let child = case[1];
                    if child != 0 {
                        let changes = self.check(child, payload.2, true)?;
                        edits = self.extend(edits, payload.0, payload.1, changes);
                    }
                }
                _ => return self.scalar(kind, n, tag, value),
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

    fn decode(&mut self, schema: u32, value: Node) -> Option<Node> {
        self.changes.clear();
        self.nested.clear();
        let mut edits = self.choose(schema, value)?;
        let table = schema as *const u32;
        // The array layout follows the members and belongs to the whole union.
        unsafe {
            let item = table.add(2 + 2 * d::union_members(table).len()).read();
            if item == 0 {
                return Some(self.apply(value, edits));
            }
            let repr = d::header(item).1;
            let null_marker = d::Absent::Null.allowed(item);
            // Both the edits and the array builder visit the last element first.
            Some(perry_rt_sys::dense_array(
                repr.elements(),
                object::length(value),
                |i| {
                    let mut child = object::element(value, i);
                    if let Some(edge) = self.head(edits)
                        && edge.index == i
                    {
                        edits = edge.previous;
                        if let d::Repr::Integer(_) = repr
                            && let Some(Change::Integer { bits, .. }) = self.change(edge.edits)
                        {
                            return bits;
                        }
                        child = self.apply(child, edge.edits);
                    }
                    // All parsed headers carry at least 16 bytes. Only numbers, booleans and
                    // bigints use the payload at byte 8. String headers can be word-aligned.
                    let data = child.add(8).cast::<u64>().read_unaligned();
                    repr.json_element(word(child, 0), null_marker, child as u32, data)
                },
            ))
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn perry_json_literal(detail: u32, value: Node) -> bool {
    matches_text(value, detail)
}

type State = Option<Box<Selector>>;

/// # Safety
/// The schema and input tree stay live through selection. The parsed tree is
/// exclusively owned by this decode, so only the winner may update its slots.
#[unsafe(no_mangle)]
unsafe extern "C" fn perry_json_select(state: &mut State, schema: u32, value: Node) -> Node {
    state
        .get_or_insert_default()
        .decode(schema, value)
        .unwrap_or(core::ptr::null_mut())
}

#[unsafe(no_mangle)]
extern "C" fn perry_json_finish(state: &mut State) {
    *state = None;
}
