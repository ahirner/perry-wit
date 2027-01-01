use super::reader::Reader;
use super::{
    Error, MAX_DEPTH,
    storage::{Depth, GraphStorage, Skip},
};
use arrayvec::ArrayVec;

pub(super) fn skip(input: &str, start: usize, initial_depth: usize) -> Result<usize, Error> {
    let mut reader = Reader::new(input);
    reader.position = start;
    let mut parser = Parser {
        reader,
        initial_depth,
        output: Skip,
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
struct Open<N> {
    node: N,
    depth: Depth,
    key: Option<N>,
}

impl<S: GraphStorage> Parser<'_, S> {
    /// Iterative loop over values using a fixed-capacity stack of open containers so the
    /// linker can bound the shadow stack of programs that parse JSON.
    fn document(&mut self, complete: bool) -> Result<S::Node, Error> {
        let mut stack = ArrayVec::<Open<S::Node>, MAX_DEPTH>::new();
        loop {
            self.reader.whitespace();
            let depth = Depth::new(self.initial_depth + stack.len())
                .ok_or(Error::Depth(self.reader.position))?;
            let mut node = match self.reader.peek() {
                Some(open @ (b'[' | b'{')) => {
                    let object = open == b'{';
                    self.reader.position += 1;
                    let node = self.output.open(object, depth);
                    let end = if object { b'}' } else { b']' };
                    self.reader.whitespace();
                    if self.reader.peek() != Some(end) {
                        let key = object.then(|| self.key()).transpose()?;
                        stack.push(Open { node, depth, key });
                        continue;
                    }
                    self.reader.position += 1;
                    self.output.close(node, object, depth);
                    node
                }
                byte => self.scalar(byte)?,
            };
            // `node` is complete: add it to its container, closing containers it ends.
            loop {
                let Some(open) = stack.last_mut() else {
                    self.reader.whitespace();
                    if complete && self.reader.position != self.reader.input.len() {
                        return Err(Error::Syntax(self.reader.position));
                    }
                    return Ok(node);
                };
                self.output.add(open.node, open.key, node);
                self.reader.whitespace();
                let end = if open.key.is_some() { b'}' } else { b']' };
                if self.reader.peek() == Some(end) {
                    self.reader.position += 1;
                    let closed = *open;
                    stack.pop();
                    self.output
                        .close(closed.node, closed.key.is_some(), closed.depth);
                    node = closed.node;
                    continue;
                }
                self.reader.expect(b',')?;
                if open.key.is_some() {
                    open.key = Some(self.key()?);
                }
                break;
            }
        }
    }

    /// An object member's key and colon: the key's string node.
    fn key(&mut self) -> Result<S::Node, Error> {
        self.reader.whitespace();
        let key = self.output.string(&mut self.reader)?;
        self.reader.whitespace();
        self.reader.expect(b':')?;
        Ok(key)
    }

    fn scalar(&mut self, byte: Option<u8>) -> Result<S::Node, Error> {
        Ok(match byte {
            Some(b'"') => self.output.string(&mut self.reader)?,
            Some(b'n') => {
                self.reader.keyword(b"null")?;
                self.output.literal(None)
            }
            Some(byte @ (b't' | b'f')) => {
                let truth = byte == b't';
                self.reader
                    .keyword(if truth { b"true" } else { b"false" })?;
                self.output.literal(Some(truth))
            }
            Some(b'-' | b'0'..=b'9') => self.output.number(&mut self.reader)?,
            _ => return Err(Error::Syntax(self.reader.position)),
        })
    }
}

pub(super) fn pooled<const EXACT: bool>(
    input: &str,
    start: usize,
    complete: bool,
    initial_depth: usize,
    residue: &mut super::pool::Residue,
    shapes: &mut super::pool::Shapes,
) -> Result<(*mut u8, usize), Error> {
    let mut reader = Reader::new(input);
    reader.position = start;
    let mut parser = Parser {
        reader,
        initial_depth,
        output: super::pool::Pooled::<EXACT> { residue, shapes },
    };
    let root = parser.document(complete)?;
    Ok((root, parser.reader.position))
}
