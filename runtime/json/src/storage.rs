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

/// The grammar produces traced nodes when building a graph and unit when skipping a value.
pub(super) trait GraphStorage {
    type Node: Copy;

    fn literal(&mut self, value: Option<bool>) -> Self::Node;
    fn number(&mut self, reader: &mut Reader<'_>) -> Result<Self::Node, Error>;
    fn string(&mut self, reader: &mut Reader<'_>) -> Result<Self::Node, Error>;
    fn open(&mut self, object: bool, depth: Depth) -> Self::Node;
    fn add(&mut self, container: Self::Node, key: Option<Self::Node>, value: Self::Node);
    fn close(&mut self, container: Self::Node, object: bool, depth: Depth);
}

impl GraphStorage for Skip {
    type Node = ();

    fn literal(&mut self, _: Option<bool>) {}
    fn number(&mut self, reader: &mut Reader<'_>) -> Result<(), Error> {
        reader.number()
    }
    fn string(&mut self, reader: &mut Reader<'_>) -> Result<(), Error> {
        reader.string::<false>(|_| Ok(())).map(|_| ())
    }
    fn open(&mut self, _: bool, _: Depth) {}
    fn add(&mut self, _: (), _: Option<()>, _: ()) {}
    fn close(&mut self, _: (), _: bool, _: Depth) {}
}
