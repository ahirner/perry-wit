use super::{Error, MAX_DEPTH, reader::Reader};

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

/// Validation without storage, to skip a value.
pub(super) struct Skip;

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

impl GraphStorage for Skip {
    const STORE: bool = false;
    fn reserve(&mut self, _: usize, _: usize) -> Result<usize, Error> {
        Ok(0)
    }

    fn write(&mut self, _: usize, _: &[u8]) -> Result<(), Error> {
        Ok(())
    }

    fn string(&mut self, reader: &mut Reader<'_>) -> Result<usize, Error> {
        reader.string::<false>(|_| Ok(()))?;
        Ok(0)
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
