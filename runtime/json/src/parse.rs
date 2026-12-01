use super::reader::Reader;
use super::{
    Error, MAX_DEPTH, NODE_BYTES,
    storage::{Depth, GraphStorage, Measure},
};
use arrayvec::ArrayVec;
use perry_rt_sys::json::{METADATA, address, kind};

/// Validates a document and computes the storage its leaf nodes and string data take.
#[cfg(target_arch = "wasm32")]
pub(super) fn measure(input: &str) -> Result<usize, Error> {
    let mut parser = Parser {
        reader: Reader::new(input),
        initial_depth: 0,
        output: Measure { length: 0 },
    };
    parser.document(true)?;
    Ok(parser.output.length)
}

pub(super) fn skip(input: &str, start: usize, initial_depth: usize) -> Result<usize, Error> {
    let mut reader = Reader::new(input);
    reader.position = start;
    let mut parser = Parser {
        reader,
        initial_depth,
        output: Measure { length: 0 },
    };
    parser.document(false)?;
    Ok(parser.reader.position)
}

struct Parser<'a, S> {
    reader: Reader<'a>,
    initial_depth: usize,
    output: S,
}

/// An array or object being parsed: its node, its depth and (objects) the key node of the
/// member being parsed.
#[derive(Clone, Copy)]
struct Open {
    node: usize,
    depth: Depth,
    key: usize,
    object: bool,
}

impl<S: GraphStorage> Parser<'_, S> {
    /// Iterative loop over values using a fixed-capacity stack of open containers so the
    /// linker can bound the shadow stack of programs that parse JSON.
    fn document(&mut self, complete: bool) -> Result<usize, Error> {
        let mut stack = ArrayVec::<Open, MAX_DEPTH>::new();
        loop {
            let (mut node, opened) = self.value(self.initial_depth + stack.len())?;
            if let Some((object, depth)) = opened {
                let end = if object { b'}' } else { b']' };
                self.reader.whitespace();
                if self.reader.peek() != Some(end) {
                    let key = if object { self.key()? } else { 0 };
                    stack.push(Open {
                        node,
                        depth,
                        key,
                        object,
                    });
                    continue;
                }
                self.reader.position += 1;
                self.output.close(node, object, depth)?;
            }
            // `node` is complete: add it to its container, closing containers it ends.
            loop {
                let Some(open) = stack.last_mut() else {
                    self.reader.whitespace();
                    if complete && self.reader.position != self.reader.input.len() {
                        return Err(Error::Syntax(self.reader.position));
                    }
                    return Ok(node);
                };
                self.output
                    .add(open.node, open.object.then_some(open.key), node)?;
                self.reader.whitespace();
                let end = if open.object { b'}' } else { b']' };
                if self.reader.peek() == Some(end) {
                    self.reader.position += 1;
                    let closed = *open;
                    stack.pop();
                    self.output
                        .close(closed.node, closed.object, closed.depth)?;
                    node = closed.node;
                    continue;
                }
                self.reader.expect(b',')?;
                if open.object {
                    open.key = self.key()?;
                }
                break;
            }
        }
    }

    /// An object member's key and colon: the key's string node.
    fn key(&mut self) -> Result<usize, Error> {
        self.reader.whitespace();
        let key = self.output.string(&mut self.reader)?;
        self.reader.whitespace();
        self.reader.expect(b':')?;
        Ok(key)
    }

    /// Parse a scalar value, or open an array or object and consume its opening bracket so
    /// [Parser::document] can parse its members. Returns the node and, for a container,
    /// whether it is an object and its depth.
    fn value(&mut self, depth: usize) -> Result<(usize, Option<(bool, Depth)>), Error> {
        self.reader.whitespace();
        let Some(depth) = Depth::new(depth) else {
            return Err(Error::Depth(self.reader.position));
        };
        match self.reader.peek() {
            Some(b'"') => return Ok((self.output.string(&mut self.reader)?, None)),
            Some(open @ (b'[' | b'{')) => {
                let object = open == b'{';
                self.reader.position += 1;
                return Ok((self.output.open(object, depth)?, Some((object, depth))));
            }
            _ => {}
        }
        let node = self.output.reserve(NODE_BYTES, 8)?;
        self.word(node + METADATA, 0)?;
        match self.reader.peek() {
            Some(b'n') => {
                self.reader.keyword(b"null")?;
                self.word(node, kind::NULL)?;
            }
            Some(b't') | Some(b'f') => {
                let truth = self.reader.peek() == Some(b't');
                self.reader
                    .keyword(if truth { b"true" } else { b"false" })?;
                self.word(node, kind::BOOLEAN)?;
                self.word(node + 8, u32::from(truth))?;
            }
            Some(b'-' | b'0'..=b'9') => {
                self.word(node, kind::NUMBER)?;
                if S::STORE {
                    let value = self.reader.numeric()?;
                    self.output.write(node + 8, &value.to_le_bytes())?;
                } else {
                    self.reader.number()?;
                }
            }
            _ => return Err(Error::Syntax(self.reader.position)),
        }
        Ok((node, None))
    }

    fn word(&mut self, position: usize, word: u32) -> Result<(), Error> {
        self.output.write(position, &word.to_le_bytes())
    }
}

pub(super) fn pooled(
    input: &str,
    start: usize,
    complete: bool,
    initial_depth: usize,
    residue: &mut super::pool::Residue,
    shapes: &mut super::pool::Shapes,
) -> Result<(u32, usize), Error> {
    let mut reader = Reader::new(input);
    reader.position = start;
    let mut parser = Parser {
        reader,
        initial_depth,
        output: super::pool::Pooled { residue, shapes },
    };
    let root = parser.document(complete)?;
    Ok((address(root as *mut u8), parser.reader.position))
}
