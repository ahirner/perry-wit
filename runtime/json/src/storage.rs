use super::{Error, MAX_DEPTH, NODE_BYTES, reader::Reader};

/// A container nesting depth below [MAX_DEPTH], the bound the parser enforces.
#[derive(Clone, Copy)]
pub(super) struct Depth(usize);

impl Depth {
    pub(super) fn new(depth: usize) -> Option<Self> {
        (depth < MAX_DEPTH).then_some(Self(depth))
    }

    pub(super) fn index(self) -> usize {
        self.0
    }
}

/// Validation without storage: counts the bytes a graph's leaf nodes and string data take.
pub(super) struct Measure {
    pub(super) length: usize,
}

/// Storage policy for the shared JSON graph traversal. Leaves (strings, numbers and literals)
/// are reserved and written as nodes; arrays and objects are built through the container calls.
pub(super) trait GraphStorage {
    const STORE: bool;
    fn reserve(&mut self, size: usize, alignment: usize) -> Result<usize, Error>;
    fn write(&mut self, position: usize, bytes: &[u8]) -> Result<(), Error>;
    fn string(&mut self, reader: &mut Reader<'_>) -> Result<usize, Error>;
    /// Open an array or object at `depth`.
    fn open(&mut self, object: bool, depth: Depth) -> Result<usize, Error>;
    /// Add a parsed value to an open container: an object member also takes its key node.
    fn add(&mut self, container: usize, key: Option<usize>, value: usize) -> Result<(), Error>;
    /// Close a container opened at `depth`.
    fn close(&mut self, container: usize, object: bool, depth: Depth) -> Result<(), Error>;
}

impl Measure {
    fn grow(&mut self, size: usize) -> Result<(), Error> {
        let end = self.length.checked_add(size).ok_or(Error::Capacity)?;
        u32::try_from(end).map_err(|_| Error::Capacity)?;
        self.length = end;
        Ok(())
    }
}

impl GraphStorage for Measure {
    const STORE: bool = false;
    fn reserve(&mut self, size: usize, alignment: usize) -> Result<usize, Error> {
        let start = self
            .length
            .checked_add(alignment - 1)
            .ok_or(Error::Capacity)?
            & !(alignment - 1);
        self.length = start;
        self.grow(size)?;
        Ok(start)
    }

    fn write(&mut self, _: usize, _: &[u8]) -> Result<(), Error> {
        Ok(())
    }

    fn string(&mut self, reader: &mut Reader<'_>) -> Result<usize, Error> {
        let node = self.reserve(NODE_BYTES, 8)?;
        reader.string::<false>(|bytes| self.grow(bytes.len()))?;
        Ok(node)
    }

    fn open(&mut self, _: bool, _: Depth) -> Result<usize, Error> {
        Ok(0)
    }

    fn add(&mut self, _: usize, _: Option<usize>, _: usize) -> Result<(), Error> {
        Ok(())
    }

    fn close(&mut self, _: usize, _: bool, _: Depth) -> Result<(), Error> {
        Ok(())
    }
}
