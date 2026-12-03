//! Record headers carry compact field order or a graph retaining interleaved extra keys.
use super::{
    address, members, new_node, node, pointer, set_word, std_json_assign, string_bytes, word,
};
use perry_rt_sys::json::{
    PACKED_FIELDS, PROTOTYPE_OFFSET, append_field, field_index, field_name, key_cmp,
    kind::OBJECT,
    member::{self, ENUMERABLE, NATIVE_FIELD},
    object, remove_field,
};
use perry_rt_sys::layout::record;

unsafe fn native_fields(native: *mut u8, count: u32) -> impl Iterator<Item = u32> {
    let mut order = unsafe { word(native, record::ORDER as usize) };
    let mut position = 0;
    core::iter::from_fn(move || unsafe {
        if order == 0 {
            None
        } else if count as usize <= PACKED_FIELDS {
            let field = (order & 15) - 1;
            order >>= 4;
            Some(field)
        } else if position < word(node(order), 0) {
            position += 1;
            Some(word(node(order), 4 * position as usize))
        } else {
            None
        }
    })
}

pub(super) unsafe fn field_present(native: *mut u8, count: u32, index: u32, key: &[u8]) -> bool {
    unsafe {
        let graph = pointer(native, record::JSON as usize);
        if graph.is_null() {
            return native_fields(native, count).any(|field| field == index);
        }
        super::properties::own(graph, super::Key::String(key).into()).is_some()
    }
}

pub(super) unsafe fn lookup_field(table: *const u32, count: u32, key: &[u8]) -> u32 {
    unsafe { field_index(table, count, |name| key_cmp(key, name)) }
}

/// The record order of a record that borrows its graph from the value it was decoded from. Its
/// declared data members read from native slots, and a write copies the graph first. Compact
/// orders and order addresses never take this value.
const BORROWED: u32 = u32::MAX;

pub(super) unsafe fn borrows(native: *mut u8) -> bool {
    unsafe { word(native, record::ORDER as usize) == BORROWED }
}

/// The compact order of a graph holding only declared enumerable data members. A borrowed graph
/// leaves those members unmarked.
unsafe fn packed_order(
    graph: *mut u8,
    table: *const u32,
    count: u32,
    borrowed: bool,
) -> Option<u32> {
    unsafe {
        if graph.is_null() {
            return Some(0);
        }
        if count as usize > PACKED_FIELDS || word(graph, PROTOTYPE_OFFSET) != 0 {
            return None;
        }
        members(graph).try_fold(0, |order, (member, entry)| {
            let flags = entry.attributes;
            if flags != (ENUMERABLE | NATIVE_FIELD) && !(borrowed && flags == ENUMERABLE) {
                return None;
            }
            let key = string_bytes(object::key(graph, member));
            let index = lookup_field(table, count, key);
            (index < count).then(|| append_field(order, index))
        })
    }
}

/// A record decoded from a property object borrows its graph for key order and extra members.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_record_retain(
    native: *mut u8,
    graph: *mut u8,
    table: *const u32,
    count: u32,
) {
    unsafe {
        let (order, graph) = match packed_order(graph, table, count, true) {
            Some(order) => (order, core::ptr::null_mut()),
            None => (BORROWED, graph),
        };
        set_word(native, record::ORDER as usize, order);
        set_word(native, record::JSON as usize, address(graph));
    }
}

/// The graph a write may change. A borrowed graph is copied first, with its declared data
/// members marked native.
pub(super) unsafe fn owned_graph(native: *mut u8, table: *const u32, count: u32) -> *mut u8 {
    unsafe {
        let graph = order_graph(native, table, count);
        let owned = if borrows(native) {
            let owned = object::copy(graph);
            for (member, entry) in members(graph) {
                let flags = entry.attributes;
                let key = object::key(graph, member);
                if flags & (member::SYMBOL_KEY | member::ACCESSOR) == 0
                    && lookup_field(table, count, string_bytes(key)) < count
                {
                    let native = flags | NATIVE_FIELD;
                    object::put(owned, Some(member), key, native, core::ptr::null_mut());
                }
            }
            set_word(native, record::ORDER as usize, 0);
            owned
        } else {
            graph
        };
        set_word(native, record::JSON as usize, address(owned));
        owned
    }
}

fn native_member(graph: *mut u8, key: *mut u8) {
    super::properties::put_member(graph, key, core::ptr::null_mut(), ENUMERABLE | NATIVE_FIELD);
}

/// Materialize keys only when a record outgrows compact order or carries extra members.
pub(super) unsafe fn order_graph(native: *mut u8, table: *const u32, count: u32) -> *mut u8 {
    unsafe {
        let graph = pointer(native, record::JSON as usize);
        if !graph.is_null() {
            return graph;
        }
        let graph = new_node(OBJECT);
        for index in native_fields(native, count) {
            native_member(graph, field_name(table, count, index));
        }
        graph
    }
}

/// Merge instance order while native field storage supplies the overlaid values.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_record_spread(
    target: *mut u8,
    source: *mut u8,
    table: *const u32,
    count: u32,
    source_table: *const u32,
    source_count: u32,
) {
    unsafe {
        if count as usize <= PACKED_FIELDS
            && source_count as usize <= PACKED_FIELDS
            && word(target, record::JSON as usize) == 0
            && word(source, record::JSON as usize) == 0
        {
            let mut order = word(target, record::ORDER as usize);
            for field in native_fields(source, source_count) {
                let key = crate::runtime::bytes(field_name(source_table, source_count, field));
                let index = lookup_field(table, count, key);
                if index < count {
                    order = append_field(order, index);
                }
            }
            set_word(target, record::ORDER as usize, order);
            return;
        }
        let base = order_graph(target, table, count);
        let source = order_graph(source, source_table, source_count);
        let graph = perry_rt_sys::json::object::copy(base);
        std_json_assign(graph, source);
        std_json_record_retain(target, graph, table, count);
    }
}

/// Insert or remove a property without changing the positions of existing properties.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_record_field(
    native: *mut u8,
    table: *const u32,
    count: u32,
    key: *mut u8,
    present: u32,
) {
    unsafe {
        let name = crate::runtime::bytes(key);
        let index = lookup_field(table, count, name);
        if count as usize <= PACKED_FIELDS
            && index < count
            && word(native, record::JSON as usize) == 0
        {
            let order = word(native, record::ORDER as usize);
            let order = if present != 0 {
                append_field(order, index)
            } else {
                remove_field(order, index)
            };
            set_word(native, record::ORDER as usize, order);
            return;
        }
        let graph = order_graph(native, table, count);
        if present != 0 && super::properties::own(graph, super::Key::String(name).into()).is_some()
        {
            return;
        }
        let graph = perry_rt_sys::json::object::copy(graph);
        if present == 0 {
            super::properties::std_json_delete(graph, key);
        } else {
            native_member(graph, key);
        }
        if let Some(order) = packed_order(graph, table, count, borrows(native)) {
            set_word(native, record::ORDER as usize, order);
            set_word(native, record::JSON as usize, 0);
        } else {
            set_word(native, record::JSON as usize, address(graph));
        }
    }
}
