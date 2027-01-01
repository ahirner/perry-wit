// Select a single member on the fresh parsed tree, before allocating native storage.
use alloc::{collections::BTreeMap, vec::Vec};
use perry_rt_sys::bytes;

mod graph;

type Node = *mut u8;

/// Lexicographic order of the integer paths below the first differing key.
#[derive(Clone, Copy, PartialEq, Eq)]
enum PathOrder {
    Equal,
    LeftPrefix,
    RightPrefix,
    LeftFirst,
    RightFirst,
}

impl PathOrder {
    fn with_suffix(self, left: bool, right: bool) -> Self {
        match self {
            Self::LeftPrefix if left => Self::RightFirst,
            Self::RightPrefix if right => Self::LeftFirst,
            _ => self,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Edits(core::num::NonZeroUsize);

impl Edits {
    fn keep() -> Self {
        Self(core::num::NonZeroUsize::new(1).unwrap())
    }

    fn empty(self) -> bool {
        self.0 == Self::keep().0
    }
}

#[derive(Clone, Copy)]
enum Change {
    Integer { bits: u64, signed: bool },
    Child(Edge),
}

#[derive(Clone, Copy)]
struct Edge {
    index: u32,
    key: Node,
    edits: Edits,
    previous: Edits,
}

#[derive(Default)]
struct Selector {
    changes: Vec<Change>,
    nested: BTreeMap<(u32, Node), Option<Edits>>,
}

impl Selector {
    fn add(&mut self, change: Change) -> Edits {
        self.changes.push(change);
        Edits(core::num::NonZeroUsize::new(self.changes.len() + 1).unwrap())
    }

    fn change(&self, edits: Edits) -> Option<Change> {
        Some(self.changes[edits.0.get().checked_sub(2)?])
    }

    fn head(&self, edits: Edits) -> Option<Edge> {
        match self.change(edits) {
            Some(Change::Child(edge)) => Some(edge),
            _ => None,
        }
    }

    fn before(a: Edge, b: Edge) -> bool {
        if a.key.is_null() {
            !b.key.is_null() || a.index < b.index
        } else {
            !b.key.is_null() && unsafe { bytes(a.key) < bytes(b.key) }
        }
    }

    /// Siblings are in input order. The first differing path decides unless
    /// the other list ended at the common prefix.
    fn difference(&self, x: Edits, y: Edits) -> PathOrder {
        use PathOrder::*;
        let (mut a, mut b) = (x, y);
        if a.0 == b.0 {
            return Equal;
        }
        if a.empty() {
            return LeftPrefix;
        }
        if b.empty() {
            return RightPrefix;
        }
        let mut first: Option<Edge> = None;
        let mut last_a = None;
        let mut last_b = None;
        let mut result = Equal;
        loop {
            let (left, right) = (self.head(a), self.head(b));
            let (edge, diff, left, right) = match (left, right) {
                (Some(l), Some(r)) if l.index == r.index => {
                    (l, self.difference(l.edits, r.edits), left, right)
                }
                (Some(l), r) if !matches!(r, Some(x) if x.index > l.index) => {
                    (l, RightPrefix, left, None)
                }
                (_, Some(r)) => (r, LeftPrefix, None, right),
                _ => break,
            };
            if let Some(l) = left {
                a = l.previous;
                if !matches!(last_a, Some(x) if !Self::before(x, l)) {
                    last_a = Some(l);
                }
            }
            if let Some(h) = right {
                b = h.previous;
                if !matches!(last_b, Some(x) if !Self::before(x, h)) {
                    last_b = Some(h);
                }
            }
            if !matches!(diff, Equal) && !matches!(first, Some(x) if !Self::before(edge, x)) {
                first = Some(edge);
                result = diff;
            }
        }
        let Some(key) = first else { return Equal };
        result.with_suffix(
            matches!(last_a, Some(x) if Self::before(key, x)),
            matches!(last_b, Some(x) if Self::before(key, x)),
        )
    }

    fn extend(&mut self, previous: Edits, index: u32, key: Node, edits: Edits) -> Edits {
        if edits.empty() {
            return previous;
        }
        self.add(Change::Child(Edge {
            index,
            key,
            edits,
            previous,
        }))
    }
}

#[test]
fn a_later_sibling_breaks_a_nested_conversion_prefix() {
    let mut selector = Selector::default();
    let array = core::ptr::null_mut();
    let integer = selector.add(Change::Integer {
        bits: 7,
        signed: false,
    });
    let first = selector.extend(Edits::keep(), 0, array, integer);
    let both = selector.extend(first, 1, array, integer);
    let prefix = selector.extend(Edits::keep(), 0, array, first);
    let longer = selector.extend(Edits::keep(), 0, array, both);
    let later = selector.extend(prefix, 1, array, integer);
    assert!(matches!(
        selector.difference(prefix, longer),
        PathOrder::LeftPrefix
    ));
    assert!(matches!(
        selector.difference(later, longer),
        PathOrder::RightFirst
    ));
}
