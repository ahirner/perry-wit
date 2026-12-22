use super::Members;
use crate::engine::types::{Bitmap, Idx, OriginId, OriginNode, OriginWord};
use perry_mir::worklist::ReadSlice;

#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as ExposeModel;

pub(super) struct OriginDag<'a> {
    pub(super) nodes: ReadSlice<'a, OriginNode>,
    pub(super) words: ReadSlice<'a, OriginWord>,
}

pub(super) trait ExposeTarget: ExposeModel {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.exposed().contains(id)))]
    fn is_exposed(&self, id: OriginId) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(requires !old(self).exposed().contains(id), ensures exposed_step(old(self), final(self), id, old(outgoing)@, final(outgoing)@)))]
    fn expose_object(&mut self, id: OriginId, outgoing: &mut Vec<Members>);
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires leaf_pre(old(words).items(), start, end), ensures leaf_inv(old(words).items(), target.exposed(), old(pending)@, final(pending)@, start, end, end - start, *old(words), *final(words))))]
fn expand_leaf<T: ExposeTarget>(
    words: &mut ReadSlice<'_, OriginWord>,
    target: &T,
    start: usize,
    end: usize,
    pending: &mut Vec<OriginId>,
) {
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant leaf_inv(old(words).items(), target.exposed(), old(pending)@, pending@, start, end, it.index@, *old(words), *words)))]
    for i in start..end {
        let mut word = words.get(i);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant word_inv(old(words).items(), target.exposed(), old(pending)@, pending@, start, i, word), decreases word.bits))]
        while let Some(id) = word.pop() {
            if !target.is_exposed(id) {
                pending.push(id);
            }
        }
    }
}

// Only the Patricia tree recurses. Each fork consumes a different bit of the word index.
#[cfg_attr(verus_keep_ghost, verus_spec(requires expand_pre(old(dag).view(), *old(marks), target.exposed(), member, old(pending)@), ensures expand_post(old(dag).view(), *old(marks), *final(marks), target.exposed(), member, old(pending)@, final(pending)@, *old(dag), *final(dag)), decreases rank(member)))]
fn expand<T: ExposeTarget>(
    dag: &mut OriginDag<'_>,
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
    proof! { if work() { mark_set_cost(dag.nodes.items(), *old(marks), *marks, current); } }
    match dag.nodes.get(current.index()) {
        OriginNode::Words((start, end)) => {
            expand_leaf(&mut dag.words, target, start, end, pending);
        }
        OriginNode::Fork(_, [left, right]) => {
            expand(dag, marks, target, Members::Set(left), pending);
            expand(dag, marks, target, Members::Set(right), pending);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires close_pre(old(dag).view(), *old(marks), old(target), root), ensures close_post(old(dag).view(), *old(marks), *final(marks), old(target), final(target), root, *old(dag), *final(dag))))]
pub(super) fn close<T: ExposeTarget>(
    dag: &mut OriginDag<'_>,
    marks: &mut Bitmap,
    target: &mut T,
    root: Members,
) {
    let mut pending_objects = Vec::new();
    let mut outgoing = Vec::new();
    expand(dag, marks, target, root, &mut pending_objects);
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant close_state(old(dag).view(), *old(marks), *marks, old(target), target, root, None, pending_objects@, outgoing@, *old(dag), *dag), decreases remaining_objects(target.exposed()), pending_objects@.len()))]
    while let Some(id) = pending_objects.pop() {
        if target.is_exposed(id) {
            continue;
        }
        proof_decl! { let ghost before = target.exposed(); }
        target.expose_object(id, &mut outgoing);
        proof! { begin_drain(dag.view(), old(target), target, root, id, before, pending_objects@, outgoing@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant target.exposed() == before.insert(id), close_state(old(dag).view(), *old(marks), *marks, old(target), target, root, Some(id), pending_objects@, outgoing@, *old(dag), *dag), decreases outgoing@.len()))]
        while let Some(next) = outgoing.pop() {
            proof_decl! { let ghost bo = pending_objects@; }
            expand(dag, marks, target, next, &mut pending_objects);
            proof! { step_drain(dag.view(), old(target), target, root, id, next, bo, pending_objects@, outgoing@); }
        }
    }
    proof! { closure(old(dag).view(), old(target), root).finish(target.exposed()); }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires write_pre(old(dag).view(), *old(marks), old(target), base, written), ensures out == old(target).exposed().contains(base), write_post(old(dag).view(), *old(marks), *final(marks), old(target), final(target), base, written, *old(dag), *final(dag))))]
pub(super) fn expose_written<T: ExposeTarget>(
    dag: &mut OriginDag<'_>,
    marks: &mut Bitmap,
    target: &mut T,
    base: OriginId,
    written: Members,
) -> bool {
    if !target.is_exposed(base) {
        return false;
    }
    close(dag, marks, target, written);
    proof! { closure(old(dag).view(), old(target), written).incremental_write(target.exposed(), base); }
    true
}
