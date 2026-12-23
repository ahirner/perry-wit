use super::Members;
use crate::engine::types::{Bitmap, Idx, OriginId, OriginNode, OriginWord};

pub(super) struct OriginDag<'a> {
    pub(super) nodes: &'a [OriginNode],
    pub(super) words: &'a [OriginWord],
}

pub(super) trait ExposeTarget {
    fn is_exposed(&self, id: OriginId) -> bool;

    fn expose_object(&mut self, id: OriginId, outgoing: &mut Vec<Members>);
}

fn expand_leaf<T: ExposeTarget>(
    words: &[OriginWord],
    target: &T,
    start: usize,
    end: usize,
    pending: &mut Vec<OriginId>,
) {
    for mut word in words[start..end].iter().copied() {
        while let Some(id) = word.pop() {
            if !target.is_exposed(id) {
                pending.push(id);
            }
        }
    }
}

// Only the Patricia tree recurses. Each fork consumes a different bit of the word index.
fn expand<T: ExposeTarget>(
    dag: &OriginDag<'_>,
    marks: &mut Bitmap,
    target: &T,
    member: Members,
    pending: &mut Vec<OriginId>,
) {
    let current = match member {
        Members::Empty => return,
        Members::One(id) => {
            if !target.is_exposed(id) {
                pending.push(id);
            }
            return;
        }
        Members::Set(id) => id,
    };
    if !marks.insert(current.index()) {
        return;
    }
    match dag.nodes[current.index()] {
        OriginNode::Words((start, end)) => {
            expand_leaf(dag.words, target, start, end, pending);
        }
        OriginNode::Fork(_, [left, right]) => {
            expand(dag, marks, target, Members::Set(left), pending);
            expand(dag, marks, target, Members::Set(right), pending);
        }
    }
}

pub(super) fn close<T: ExposeTarget>(
    dag: &OriginDag<'_>,
    marks: &mut Bitmap,
    target: &mut T,
    root: Members,
) {
    let mut pending_objects = Vec::new();
    let mut outgoing = Vec::new();
    expand(dag, marks, target, root, &mut pending_objects);
    while let Some(id) = pending_objects.pop() {
        if target.is_exposed(id) {
            continue;
        }
        target.expose_object(id, &mut outgoing);
        while let Some(next) = outgoing.pop() {
            expand(dag, marks, target, next, &mut pending_objects);
        }
    }
}

pub(super) fn expose_written<T: ExposeTarget>(
    dag: &OriginDag<'_>,
    marks: &mut Bitmap,
    target: &mut T,
    base: OriginId,
    written: Members,
) -> bool {
    if !target.is_exposed(base) {
        return false;
    }
    close(dag, marks, target, written);
    true
}
