//! Record headers carry compact field order or a graph retaining interleaved extra keys.
use super::{
    Entry, address, members, new_node, node, pointer, set_word, std_json_assign, string_bytes,
    string_node, word,
};
use perry_rt_sys::json::{
    PACKED_FIELDS, PROTOTYPE_OFFSET, append_field, field_index, field_name, key_cmp, kind::OBJECT,
    remove_field,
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

/// A fully decoded small record can discard its graph when every key is declared.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_record_retain(
    native: *mut u8,
    graph: *mut u8,
    table: *const u32,
    count: u32,
) {
    unsafe {
        let order = if graph.is_null() {
            Some(0)
        } else if count as usize <= PACKED_FIELDS && word(graph, PROTOTYPE_OFFSET) == 0 {
            use perry_rt_sys::json::member::{ENUMERABLE, NATIVE_FIELD};
            members(graph).try_fold(0, |order, entry| {
                let Entry::Member(_, member) = entry else {
                    return None;
                };
                if entry.attributes() & !NATIVE_FIELD != ENUMERABLE {
                    return None;
                }
                let key = string_bytes(perry_rt_sys::json::object::key(graph, member));
                let index = lookup_field(table, count, key);
                (index < count).then(|| append_field(order, index))
            })
        } else {
            None
        };
        if let Some(order) = order {
            set_word(native, record::ORDER as usize, order);
            set_word(native, record::JSON as usize, 0);
        } else {
            set_word(native, record::JSON as usize, address(graph));
        }
    }
}

fn native_member(graph: *mut u8, key: *mut u8) {
    use perry_rt_sys::json::{kind::UNDEFINED, member};
    super::properties::put_member(
        graph,
        key,
        new_node(UNDEFINED),
        member::ENUMERABLE | member::NATIVE_FIELD,
    );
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
            let key = crate::runtime::bytes(field_name(table, count, index));
            native_member(graph, string_node(key));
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
        let key = string_node(name);
        if present == 0 {
            super::properties::std_json_delete(graph, key);
        } else {
            native_member(graph, key);
        }
        std_json_record_retain(native, graph, table, count);
    }
}
