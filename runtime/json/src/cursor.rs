//! Single-pass lexical cursor for unpublished schema-specific MIR construction.
//! A syntax failure supplies closing delimiters while generated decoders unwind.
//! Dummy values remain inside the atomic construction group, and `finish` raises before publication.
use super::{
    Error, MAX_DEPTH,
    pool::{self, Residue, Shapes, Text},
    reader::Reader,
};
use arrayvec::ArrayVec;
use core::mem::offset_of;
use perry_rt_sys::json::{
    PACKED_FIELDS, ValueClass, append_field, field_index, field_name, member, object, set_word,
};
use perry_rt_sys::{self as runtime, layout::descriptor as d};

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_member(
    schema: *const u32,
    observed: u32,
    cursor: bool,
    from: usize,
) -> usize {
    let key = if cursor {
        d::UnionKey::Token(observed as u8)
    } else {
        d::UnionKey::Graph(observed)
    };
    key.next_member(unsafe { d::union_members(schema) }, from)
}

struct Container {
    delimiter: u8,
    order: u32,
    graph: *mut u8,
    /// The layout of the last record graph finished inside this container, which the next
    /// record graph there follows.
    archetype: *mut u8,
}

#[repr(C)]
struct Cursor {
    input: *mut u8,
    text: &'static str,
    position: usize,
    key: Option<Text<'static>>,
    residue: Residue,
    shapes: Shapes,
    containers: ArrayVec<Container, { MAX_DEPTH + 1 }>,
    error: Option<Error>,
    scalar_failed: bool,
}
impl Cursor {
    fn reader(&self) -> Reader<'static> {
        let mut reader = Reader::new(self.text);
        reader.position = self.position;
        reader
    }
    fn fail(&mut self, error: Error) {
        self.error.get_or_insert(error);
    }
    fn scalar_depth(&mut self) {
        if self.containers.len() >= MAX_DEPTH {
            self.fail(Error::Depth(self.position));
        }
    }
    fn read_token<T>(
        &mut self,
        fallback: T,
        parse: impl FnOnce(&mut Reader<'static>) -> Result<T, Error>,
    ) -> T {
        if self.error.is_some() {
            return fallback;
        }
        let mut reader = self.reader();
        let result = parse(&mut reader);
        self.position = reader.position;
        match result {
            Ok(value) => value,
            Err(error) => {
                self.fail(error);
                fallback
            }
        }
    }
    fn scalar<T: Default>(
        &mut self,
        token: ValueClass,
        parse: impl FnOnce(&mut Reader<'static>) -> Result<Option<T>, Error>,
    ) -> T {
        let accepted = self.read_token(false, |r| {
            r.whitespace();
            Ok(r.peek().and_then(ValueClass::from_token) == Some(token))
        });
        self.scalar_depth();
        if !accepted {
            self.discard();
            self.scalar_failed = true;
            return T::default();
        }
        let value = self.read_token(Some(T::default()), parse);
        self.scalar_failed = value.is_none();
        value.unwrap_or_default()
    }
    fn discard(&mut self) {
        if self.error.is_some() {
            return;
        }
        match super::parse::skip(self.text, self.position, self.containers.len()) {
            Ok(end) => self.position = end,
            Err(error) => self.fail(error),
        }
    }
    fn value(&mut self) -> *mut u8 {
        if self.error.is_some() {
            return core::ptr::null_mut();
        }
        match super::parse::pooled(
            self.text,
            self.position,
            false,
            self.containers.len(),
            &mut self.residue,
            &mut self.shapes,
        ) {
            Ok((value, end)) => {
                self.position = end;
                value
            }
            Err(error) => {
                self.fail(error);
                core::ptr::null_mut()
            }
        }
    }
}
unsafe fn cursor<'a>(value: u32) -> &'a mut Cursor {
    unsafe { &mut *(value as usize as *mut Cursor) }
}

/// # Safety
/// `input` is a live Perry string with immutable UTF-8 bytes.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_begin(input: *mut u8) -> u32 {
    // SAFETY: a Perry string owns immutable UTF-8 for the task lifetime.
    let text = unsafe { core::str::from_utf8_unchecked(runtime::bytes(input)) };
    static SHAPE: [u32; 4] = [
        0,
        2,
        offset_of!(Cursor, input) as u32,
        (offset_of!(Cursor, residue) + offset_of!(Residue, data)) as u32,
    ];
    let result = unsafe { runtime::alloc_shaped(core::mem::size_of::<Cursor>() as u32, &SHAPE) }
        as *mut Cursor;
    unsafe {
        result.write(Cursor {
            input,
            text,
            position: 0,
            key: None,
            residue: Residue::new(text),
            shapes: Shapes::new(),
            containers: ArrayVec::new(),
            error: None,
            scalar_failed: false,
        })
    };
    result as usize as u32
}
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_byte(value: u32) -> u32 {
    let c = unsafe { cursor(value) };
    if c.error.is_some() {
        return u32::from(
            c.containers
                .last()
                .map_or(0, |frame| if frame.delimiter == b'{' { b'}' } else { b']' }),
        );
    }
    c.read_token(0, |r| {
        r.whitespace();
        Ok(u32::from(r.peek().unwrap_or(0)))
    })
}
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_consume(value: u32, byte: u32) {
    let c = unsafe { cursor(value) };
    let byte = byte as u8;
    if matches!(byte, b'{' | b'[') {
        c.scalar_depth();
    }
    c.read_token((), |r| {
        r.expect(byte)?;
        if byte == b',' {
            r.whitespace();
            if matches!(r.peek(), Some(b']' | b'}')) {
                return Err(Error::Syntax(r.position));
            }
        }
        Ok(())
    });
    match byte {
        b'{' | b'[' => {
            if c.containers
                .try_push(Container {
                    delimiter: byte,
                    order: 0,
                    graph: core::ptr::null_mut(),
                    archetype: core::ptr::null_mut(),
                })
                .is_err()
            {
                c.fail(Error::Depth(c.position));
            }
        }
        b'}' | b']'
            if c.containers.pop().map(|frame| frame.delimiter)
                != Some(if byte == b'}' { b'{' } else { b'[' }) =>
        {
            c.fail(Error::Syntax(c.position));
        }
        _ => {}
    }
}
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_number(value: u32) -> f64 {
    unsafe { cursor(value) }.scalar(ValueClass::Number, |r| r.numeric().map(Some))
}
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_i64(value: u32) -> i64 {
    unsafe { cursor(value) }.scalar(ValueClass::Number, Reader::signed_integer)
}
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_u64(value: u32) -> u64 {
    unsafe { cursor(value) }.scalar(ValueClass::Number, Reader::unsigned_integer)
}
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_failed(value: u32) -> u32 {
    u32::from(core::mem::take(&mut unsafe { cursor(value) }.scalar_failed))
}
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_boolean(value: u32) -> u32 {
    unsafe { cursor(value) }.scalar(ValueClass::Boolean, |r| {
        let yes = r.peek() == Some(b't');
        r.keyword(if yes { b"true" } else { b"false" })?;
        Ok(Some(u32::from(yes)))
    })
}
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_string(value: u32) -> u32 {
    unsafe { cursor(value) }.scalar(ValueClass::String, |r| {
        Ok(Some(pool::text::<true>(r)?.decoded() as usize as u32))
    })
}
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_key(value: u32, table: *const u32, count: u32) -> u32 {
    let c = unsafe { cursor(value) };
    c.key = c.read_token(None, |r| {
        r.whitespace();
        let key = pool::text::<false>(r)?;
        r.whitespace();
        r.expect(b':')?;
        Ok(Some(key))
    });
    let Some(key) = c.key else {
        return count;
    };
    let index = unsafe { field_index(table, count, |bytes| key.compare(bytes)) };
    let frame = c.containers.last_mut().expect("record key inside object");
    if frame.graph.is_null() && count as usize <= PACKED_FIELDS && index < count {
        frame.order = append_field(frame.order, index);
    } else {
        let graph = unsafe { c.key_graph(table, count) };
        if index < count {
            let name = pool::json_text(key, &mut c.residue);
            unsafe { object::build(graph, name, DECLARED, core::ptr::null_mut()) };
        }
    }
    index
}

// The declared fields store values natively. This graph only records their order.
const DECLARED: u32 = member::ENUMERABLE | member::NATIVE_FIELD;

impl Cursor {
    unsafe fn key_graph(&mut self, table: *const u32, count: u32) -> *mut u8 {
        let (frame, outer) = self.containers.split_last_mut().expect("object frame");
        if frame.graph.is_null() {
            let archetype = outer
                .last()
                .map_or(core::ptr::null_mut(), |up| up.archetype);
            frame.graph = unsafe { object::building(archetype, core::ptr::null_mut()) };
            while frame.order != 0 {
                let name = unsafe { field_name(table, count, (frame.order & 15) - 1) };
                unsafe { object::build(frame.graph, name, DECLARED, core::ptr::null_mut()) };
                frame.order >>= 4;
            }
        }
        frame.graph
    }
}

/// A payload that the final tag does not declare is an ordinary extra member.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_extra(value: u32, variant: *const u32) {
    let c = unsafe { cursor(value) };
    let key = c.key;
    let item = c.value();
    if c.error.is_some() {
        return;
    }
    let (graph, name) = if variant.is_null() {
        let graph = c.containers.last().expect("object frame").graph;
        (
            graph,
            pool::json_text(key.expect("current member key"), &mut c.residue),
        )
    } else {
        unsafe { (c.key_graph(variant, 2), field_name(variant, 2, 1)) }
    };
    unsafe { object::build(graph, name, member::ENUMERABLE, item) };
}

/// Finish this record or variant's extra properties before its closing brace pops the frame.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_graph(value: u32, variant: *const u32) -> *mut u8 {
    let c = unsafe { cursor(value) };
    // Variants omit the packed order word. Preserve a leading payload in the graph.
    if !variant.is_null()
        && c.containers
            .last()
            .is_some_and(|frame| frame.order & 15 == 2)
    {
        unsafe { c.key_graph(variant, 2) };
    }
    let (frame, outer) = c.containers.split_last_mut().expect("object frame");
    if !frame.graph.is_null() {
        let archetype = unsafe { object::finish_parsed(frame.graph) };
        if let Some(up) = outer.last_mut() {
            up.archetype = archetype;
        }
    }
    frame.graph
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_record(value: u32, native: *mut u8) {
    unsafe {
        let graph = json_cursor_graph(value, core::ptr::null());
        let frame = cursor(value).containers.last().expect("record frame");
        set_word(native, runtime::layout::record::ORDER as usize, frame.order);
        set_word(
            native,
            runtime::layout::record::JSON as usize,
            graph as usize as u32,
        );
    }
}
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_value(value: u32) -> u32 {
    unsafe { cursor(value) }.value() as usize as u32
}
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_discard(value: u32) {
    unsafe { cursor(value) }.discard();
}
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_finish(value: u32, failed: u32) {
    let c = unsafe { cursor(value) };
    if c.error.is_none() {
        let mut r = c.reader();
        r.whitespace();
        if r.position != r.input.len() || !c.containers.is_empty() {
            c.fail(Error::Syntax(r.position));
        }
    }
    if let Some(error) = c.error {
        pool::raise_error(c.text, error);
    } else if failed != 0 {
        runtime::raise(
            runtime::TYPE_ERROR,
            runtime::static_text!(runtime::layout::descriptor::SCHEMA_MISMATCH),
        );
    }
}
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_cursor_seek(value: u32, position: u32) -> u32 {
    let c = unsafe { cursor(value) };
    let old = c.position as u32;
    if position != u32::MAX {
        c.position = position as usize;
    }
    old
}
