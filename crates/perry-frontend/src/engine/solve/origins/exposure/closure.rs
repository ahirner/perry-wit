use super::Members;
use crate::engine::types::{Bitmap, Idx, OriginId, OriginNode, OriginSetId, OriginWord};
use perry_mir::worklist::Reads;

#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as ExposeModel;

#[derive(Clone, Copy)]
pub(super) struct OriginDag<'a> {
    pub(super) nodes: &'a [OriginNode],
    pub(super) words: &'a [OriginWord],
}

pub(super) struct Visits {
    pub(super) nodes: Reads,
    pub(super) words: Reads,
}

impl Visits {
    pub(super) fn empty() -> Self {
        Self {
            nodes: Reads::EMPTY,
            words: Reads::EMPTY,
        }
    }
}

pub(super) trait ExposeTarget: ExposeModel {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.exposed().contains(id)))]
    fn is_exposed(&self, id: OriginId) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(requires !old(self).exposed().contains(id), ensures exposed_step(old(self), final(self), id, old(outgoing)@, final(outgoing)@)))]
    fn expose_object(&mut self, id: OriginId, outgoing: &mut Vec<Members>);
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires leaf_pre(words@, start, end), ensures leaf_inv(words@, target.exposed(), old(pending_objects)@, final(pending_objects)@, start, end, end - start, *old(reads), *final(reads))))]
fn expand_leaf<T: ExposeTarget>(
    words: &[OriginWord],
    target: &T,
    start: usize,
    end: usize,
    pending_objects: &mut Vec<OriginId>,
    reads: &mut Reads,
) {
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant leaf_inv(words@, target.exposed(), old(pending_objects)@, pending_objects@, start, end, it.index@, *old(reads), *reads)))]
    for i in start..end {
        let mut word = words[reads.at(i).index()];
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant word_inv(words@, target.exposed(), old(pending_objects)@, pending_objects@, start, i, word), decreases word.bits))]
        while let Some(id) = word.pop() {
            if !target.is_exposed(id) {
                pending_objects.push(id);
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires expand_pre(dag.view(), *old(marks), target.exposed(), member, old(pending_sets)@, old(pending_objects)@), ensures expand_post(dag.view(), *old(marks), *final(marks), target.exposed(), member, old(pending_objects)@, final(pending_objects)@, final(pending_sets)@, *old(visits), *final(visits))))]
fn expand<T: ExposeTarget>(
    dag: OriginDag<'_>,
    marks: &mut Bitmap,
    target: &T,
    member: Members,
    pending_sets: &mut Vec<OriginSetId>,
    pending_objects: &mut Vec<OriginId>,
    visits: &mut Visits,
) {
    let mut current = match member {
        Members::Empty => return,
        Members::One(id) => {
            if !target.is_exposed(id) {
                pending_objects.push(id);
            }
            return;
        }
        Members::Set(id) => id,
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant expand_inv(dag.view(), *old(marks), *marks, target.exposed(), member, old(pending_objects)@, pending_sets@, current, pending_objects@, *old(visits), *visits), decreases stack_weight(dag.nodes@, pending_sets@.push(current))))]
    loop {
        proof_decl! { let ghost (w, prev) = (walk(dag.view(), *old(marks), target.exposed(), member, old(pending_objects)@, *old(visits)), Snap { marks: *marks, pending: pending_objects@, visits: *visits }); }
        let fresh = marks.insert(current.index());
        if fresh {
            match dag.nodes[visits.nodes.at(current.index()).index()] {
                OriginNode::Words((start, end)) => {
                    expand_leaf(
                        dag.words,
                        target,
                        start,
                        end,
                        pending_objects,
                        &mut visits.words,
                    );
                    proof! { w.step_leaf(prev, Snap { marks: *marks, pending: pending_objects@, visits: *visits }, pending_sets@, current, start, end); }
                }
                OriginNode::Fork(_, [left, right]) => {
                    proof! { w.step_fork(prev, Snap { marks: *marks, pending: pending_objects@, visits: *visits }, pending_sets@, current, left, right); }
                    pending_sets.push(right);
                    current = left;
                    continue;
                }
            }
        }
        proof! { if !fresh { w.step_skip(prev, pending_sets@, current); } }
        let Some(next) = pending_sets.pop() else {
            return;
        };
        current = next;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires close_pre(dag.view(), *old(marks), old(target), root), ensures close_post(dag.view(), *old(marks), *final(marks), old(target), final(target), root, *old(visits), *final(visits))))]
pub(super) fn close<T: ExposeTarget>(
    dag: OriginDag<'_>,
    marks: &mut Bitmap,
    target: &mut T,
    root: Members,
    visits: &mut Visits,
) {
    let mut pending_sets = Vec::new();
    let mut pending_objects = Vec::new();
    let mut outgoing = Vec::new();
    expand(
        dag,
        marks,
        target,
        root,
        &mut pending_sets,
        &mut pending_objects,
        visits,
    );
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant close_state(dag.view(), *old(marks), *marks, old(target), target, root, None, pending_sets@, pending_objects@, outgoing@, *old(visits), *visits), decreases remaining_objects(target.exposed()), pending_objects@.len()))]
    while let Some(id) = pending_objects.pop() {
        if target.is_exposed(id) {
            continue;
        }
        proof_decl! { let ghost before = target.exposed(); }
        target.expose_object(id, &mut outgoing);
        proof! { begin_drain(dag.view(), old(target), target, root, id, before, pending_objects@, outgoing@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant target.exposed() == before.insert(id), close_state(dag.view(), *old(marks), *marks, old(target), target, root, Some(id), pending_sets@, pending_objects@, outgoing@, *old(visits), *visits), decreases outgoing@.len()))]
        while let Some(next) = outgoing.pop() {
            proof_decl! { let ghost bo = pending_objects@; }
            expand(
                dag,
                marks,
                target,
                next,
                &mut pending_sets,
                &mut pending_objects,
                visits,
            );
            proof! { step_drain(dag.view(), old(target), target, root, id, next, bo, pending_objects@, outgoing@); }
        }
    }
    proof! { closure(dag.view(), old(target), root).finish(target.exposed()); }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires write_pre(dag.view(), *old(marks), old(target), base, written), ensures out == old(target).exposed().contains(base), write_post(dag.view(), *old(marks), *final(marks), old(target), final(target), base, written, *old(visits), *final(visits))))]
pub(super) fn expose_written<T: ExposeTarget>(
    dag: OriginDag<'_>,
    marks: &mut Bitmap,
    target: &mut T,
    base: OriginId,
    written: Members,
    visits: &mut Visits,
) -> bool {
    if !target.is_exposed(base) {
        return false;
    }
    close(dag, marks, target, written, visits);
    proof! { closure(dag.view(), old(target), written).incremental_write(target.exposed(), base); }
    true
}
