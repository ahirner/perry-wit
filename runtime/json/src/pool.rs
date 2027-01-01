//! Pooled graph storage for dynamic JSON and undeclared typed members.
use super::{
    Error, MAX_DEPTH,
    reader::Reader,
    storage::{Depth, GraphStorage},
};
use perry_rt_sys as runtime;
use perry_rt_sys::json::{NODE_BYTES, address, kind, member::ENUMERABLE, object, set_word};

#[derive(Clone, Copy)]
pub(super) struct Text<'a> {
    literal: &'a str,
    bytes: u32,
    scalars: Option<u32>,
    escaped: bool,
}
impl Text<'_> {
    fn raw(&self) -> &str {
        &self.literal[1..self.literal.len() - 1]
    }
    fn data_in(self, allocate: impl FnOnce(u32) -> *mut u8) -> *mut u8 {
        if !self.escaped {
            self.raw().as_ptr().cast_mut()
        } else {
            let data = allocate(self.bytes);
            let mut at = 0;
            let mut reader = Reader::new(self.literal);
            reader
                .string::<false>(|chunk| {
                    unsafe {
                        core::ptr::copy_nonoverlapping(chunk.as_ptr(), data.add(at), chunk.len())
                    };
                    at += chunk.len();
                    Ok(())
                })
                .expect("input was validated");
            data
        }
    }
    pub(super) fn decoded(self) -> *mut u8 {
        unsafe {
            runtime::adopt_counted(
                self.data_in(runtime::alloc),
                self.bytes,
                self.scalar_count(),
            )
        }
    }
    fn scalar_count(self) -> u32 {
        if let Some(count) = self.scalars {
            return count;
        }
        if !self.escaped {
            return runtime::scalars_length(self.raw().as_bytes());
        }
        let mut reader = Reader::new(self.literal);
        reader
            .string::<true>(|_| Ok(()))
            .expect("key was validated")
            .scalars
            .unwrap()
    }
    pub(super) unsafe fn lookup(self, table: *const u32, count: u32) -> u32 {
        if self.escaped {
            unsafe {
                runtime::layout::descriptor::field_index(table, count, |name| {
                    self.compare_escaped(name)
                })
            }
        } else {
            unsafe { runtime::json::lookup_field(table, count, self.raw().as_bytes()) }
        }
    }

    fn compare_escaped(self, mut expected: &[u8]) -> core::cmp::Ordering {
        let length = (self.bytes as usize).cmp(&expected.len());
        if !length.is_eq() {
            return length;
        }
        let mut ordering = core::cmp::Ordering::Equal;
        let mut reader = Reader::new(self.literal);
        reader
            .string::<false>(|chunk| {
                let (head, rest) = expected.split_at(chunk.len());
                expected = rest;
                if ordering.is_eq() {
                    ordering = chunk.cmp(head);
                }
                Ok(())
            })
            .expect("key was validated");
        ordering
    }
}

pub(super) fn text<'a, const COUNT: bool>(reader: &mut Reader<'a>) -> Result<Text<'a>, Error> {
    let start = reader.position;
    let facts = reader.string::<COUNT>(|_| Ok(()))?;
    let end = reader.position;
    Ok(Text {
        literal: &reader.input[start..end],
        bytes: facts.bytes,
        scalars: facts.scalars,
        escaped: facts.escaped,
    })
}

pub(super) struct Residue {
    input: *const u8,
    pub(super) data: *mut u8,
    used: u32,
    capacity: u32,
    hint: u32,
}
impl Residue {
    pub(super) fn new(input: &str) -> Self {
        Self {
            input: input.as_ptr(),
            data: core::ptr::null_mut(),
            used: 0,
            capacity: 0,
            hint: u32::try_from(input.len())
                .expect("Wasm input size")
                .clamp(128, 512),
        }
    }
    pub(super) fn alloc(&mut self, size: u32, align: u32) -> *mut u8 {
        self.used = (self.used + align - 1) & !(align - 1);
        let end = self.used.checked_add(size).expect("residue size");
        if self.data.is_null() || end > self.capacity {
            static OWNER: [u32; 5] = [0, 3, 0, 4, 8];
            let capacity = size
                .checked_add(16)
                .expect("residue size")
                .max(self.hint)
                .max(self.capacity.saturating_mul(2));
            let data = unsafe { runtime::alloc_shaped(capacity, &OWNER) };
            unsafe {
                set_word(data, 0, 0);
                set_word(data, 4, 0);
                set_word(data, 8, self.data as usize as u32);
                if !self.data.is_null() {
                    set_word(self.data, 4, data as usize as u32);
                }
            }
            self.data = data;
            self.capacity = capacity;
            self.used = 16;
        }
        let out = unsafe { self.data.add(self.used as usize) };
        self.used += size;
        out
    }
}
/// A string in the residue: its header, followed by its bytes when they were escaped, and
/// otherwise over the input, which the residue then retains.
pub(super) fn json_text(value: Text<'_>, residue: &mut Residue) -> *mut u8 {
    const HEADER: u32 = runtime::layout::string::SIZE;
    let size = HEADER
        .checked_add(if value.escaped { value.bytes } else { 0 })
        .expect("string size");
    let node = residue.alloc(size, 8);
    let data = value.data_in(|_| unsafe { node.add(HEADER as usize) });
    let header = runtime::layout::string::Header::new(
        data,
        value.bytes,
        value.scalar_count(),
        core::ptr::null_mut(),
        data,
    );
    unsafe {
        node.cast::<runtime::layout::string::Header>().write(header);
        if !value.escaped && value.bytes != 0 {
            set_word(residue.data, 0, residue.input as usize as u32);
        }
    }
    node
}

/// The shape of the containers last closed at one depth, which the next ones there take: an
/// object follows the archetype layout until a key differs, so objects at one depth share a
/// layout, and an array reserves the length.
#[derive(Clone, Copy)]
struct Shape {
    archetype: *mut u8,
    length: u32,
}

/// The [Shape] at each depth.
pub(super) struct Shapes([Shape; MAX_DEPTH]);
impl Shapes {
    pub(super) const fn new() -> Self {
        Self(
            [Shape {
                archetype: core::ptr::null_mut(),
                length: 0,
            }; MAX_DEPTH],
        )
    }
    fn at(&mut self, depth: Depth) -> &mut Shape {
        &mut self.0[depth.index()]
    }
}

/// Graph storage for `JSON.parse`: leaves in the residue, arrays and objects on the traced heap.
pub(super) struct Pooled<'a, const EXACT: bool> {
    pub(super) residue: &'a mut Residue,
    pub(super) shapes: &'a mut Shapes,
}
impl<const EXACT: bool> Pooled<'_, EXACT> {
    fn scalar(&mut self, tag: u32, bits: u64) -> *mut u8 {
        let node = self.residue.alloc(NODE_BYTES, 8);
        unsafe {
            core::ptr::write_bytes(node, 0, NODE_BYTES as usize);
            set_word(node, 0, tag);
            node.add(8).cast::<u64>().write(bits);
        }
        node
    }
}

impl<const EXACT: bool> GraphStorage for Pooled<'_, EXACT> {
    type Node = *mut u8;

    fn literal(&mut self, value: Option<bool>) -> Self::Node {
        match value {
            None => self.scalar(kind::NULL, 0),
            Some(truth) => self.scalar(kind::BOOLEAN, u64::from(truth)),
        }
    }
    fn number(&mut self, reader: &mut Reader<'_>) -> Result<Self::Node, Error> {
        if !EXACT {
            return Ok(self.scalar(kind::NUMBER, reader.numeric()?.to_bits()));
        }
        let (literal, negative) = reader.scan_number::<true>()?;
        let value = literal
            .float(negative)
            .ok_or(Error::Syntax(reader.position))?;
        let node = self.scalar(kind::NUMBER, value.to_bits());
        unsafe { runtime::json::integer_token(node).write(literal.integer(negative)) };
        Ok(node)
    }
    fn string(&mut self, reader: &mut Reader<'_>) -> Result<Self::Node, Error> {
        Ok(json_text(text::<true>(reader)?, self.residue))
    }
    fn open(&mut self, object: bool, depth: Depth) -> Self::Node {
        let shape = *self.shapes.at(depth);
        if object {
            // SAFETY: archetypes are layouts of objects this parse finished.
            unsafe { object::building(shape.archetype, core::ptr::null_mut()) }
        } else {
            object::with_capacity(shape.length)
        }
    }
    fn add(&mut self, container: Self::Node, key: Option<Self::Node>, value: Self::Node) {
        // SAFETY: the parser adds parsed nodes to the containers it opened and has not closed.
        unsafe {
            match key {
                Some(key) => object::build(container, key, ENUMERABLE, value),
                None => object::push(container, value),
            }
        }
    }
    fn close(&mut self, container: Self::Node, object: bool, depth: Depth) {
        let shape = self.shapes.at(depth);
        // SAFETY: as in `add`.
        unsafe {
            if object {
                shape.archetype = object::finish_parsed(container);
            } else {
                shape.length = object::length(container);
            }
        }
    }
}

pub(super) fn raise_error(input: &str, error: Error) {
    let message = runtime::json_syntax_message(input.as_bytes(), error_offset(error) as u32);
    runtime::raise_string(runtime::SYNTAX_ERROR, message);
}

/// Parse a Perry string into a traced graph for `Response.json()`: the root, or a set high
/// word with the byte offset of the failure.
///
/// # Safety
/// `string` is a live Perry string with immutable UTF-8 bytes.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_parse_text(string: *mut u8) -> u64 {
    let input = unsafe { core::str::from_utf8_unchecked(runtime::bytes(string)) };
    match document::<false>(input) {
        Ok(value) => u64::from(value),
        Err(error) => 1 << 32 | u64::from(error_offset(error) as u32),
    }
}

/// A complete document parsed into a traced graph: its root.
fn document<const EXACT: bool>(input: &str) -> Result<u32, Error> {
    let mut residue = Residue::new(input);
    let mut shapes = Shapes::new();
    super::parse::pooled::<EXACT>(input, 0, true, 0, &mut residue, &mut shapes)
        .map(|(root, _)| address(root))
}

fn error_offset(error: Error) -> usize {
    match error {
        Error::Syntax(i) | Error::UnpairedSurrogate(i) | Error::Depth(i) => i,
        Error::Capacity => 0,
    }
}

/// # Safety
/// `string` is a live Perry string with immutable UTF-8 bytes.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_parse_string(string: *mut u8) -> u32 {
    unsafe { parse::<false>(string) }
}

/// # Safety
/// The guest string must be live and immutable through the decode.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_parse_integers(string: *mut u8) -> u32 {
    unsafe { parse::<true>(string) }
}

unsafe fn parse<const EXACT: bool>(string: *mut u8) -> u32 {
    let input = unsafe { core::str::from_utf8_unchecked(runtime::bytes(string)) };
    document::<EXACT>(input).unwrap_or_else(|error| {
        raise_error(input, error);
        0
    })
}
