use super::Members;
use crate::engine::types::{Idx, OriginId, OriginNode, OriginSetId, OriginWord, materialize};
use perry_mir::worklist::{Position, Reads};

#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as ExposeModel;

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
    #[cfg_attr(verus_keep_ghost, verus_spec(requires pos.offset() < self.nodes().len(), returns self.nodes()[pos.offset() as int]))]
    fn node(&self, pos: Position) -> OriginNode;

    #[cfg_attr(verus_keep_ghost, verus_spec(requires pos.offset() < self.words().len(), returns self.words()[pos.offset() as int]))]
    fn word(&self, pos: Position) -> OriginWord;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures marks_mut(old(self), final(self), out@, final(out)@)))]
    fn exposed_sets(&mut self) -> &mut Vec<bool>;

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.exposed().contains(id)))]
    fn is_exposed(&self, id: OriginId) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(requires !old(self).exposed().contains(id), ensures exposed_step(old(self), final(self), id, old(outgoing)@, final(outgoing)@)))]
    fn expose_object(&mut self, id: OriginId, outgoing: &mut Vec<Members>);
}

#[cfg_attr(verus_keep_ghost, verus_spec(returns false))]
fn unmarked() -> bool {
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires id.0 < usize::MAX, ensures set_marked(old(marks)@, final(marks)@, id, out)))]
fn mark_set(marks: &mut Vec<bool>, id: OriginSetId) -> bool {
    let slot = materialize(marks, id.index(), unmarked);
    if *slot {
        return false;
    }
    *slot = true;
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires leaf_pre(target, start, end), ensures leaf_inv(target, old(pending_objects)@, final(pending_objects)@, start, end, end - start, *old(words), *final(words))))]
fn expand_leaf<T: ExposeTarget>(
    target: &T,
    start: usize,
    end: usize,
    pending_objects: &mut Vec<OriginId>,
    words: &mut Reads,
) {
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant leaf_inv(target, old(pending_objects)@, pending_objects@, start, end, it.index@, *old(words), *words)))]
    for i in start..end {
        let mut word = target.word(words.at(i));
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant word_inv(target, old(pending_objects)@, pending_objects@, start, i, word), decreases word.bits))]
        while let Some(id) = word.pop() {
            if !target.is_exposed(id) {
                pending_objects.push(id);
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires expand_pre(old(target), member, old(pending_sets)@, old(pending_objects)@), ensures expand_post(old(target), final(target), member, old(pending_objects)@, final(pending_objects)@, final(pending_sets)@, *old(visits), *final(visits))))]
fn expand<T: ExposeTarget>(
    target: &mut T,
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
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant expand_inv(old(target), target, member, old(pending_objects)@, pending_sets@, current, pending_objects@, *old(visits), *visits), decreases stack_weight(target.nodes(), pending_sets@.push(current))))]
    loop {
        proof_decl! { let ghost (w, prev) = (walk(old(target), member, old(pending_objects)@, *old(visits)), snap(target, pending_objects@, *visits)); }
        let fresh = mark_set(target.exposed_sets(), current);
        if fresh {
            match target.node(visits.nodes.at(current.index())) {
                OriginNode::Words((start, end)) => {
                    expand_leaf(target, start, end, pending_objects, &mut visits.words);
                    proof! { w.step_leaf(prev, snap(target, pending_objects@, *visits), pending_sets@, current, start, end); }
                }
                OriginNode::Fork(_, [left, right]) => {
                    proof! { w.step_fork(prev, snap(target, pending_objects@, *visits), pending_sets@, current, left, right); }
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

#[cfg_attr(verus_keep_ghost, verus_spec(requires close_pre(old(target), root), ensures close_post(old(target), final(target), root, *old(visits), *final(visits))))]
pub(super) fn close<T: ExposeTarget>(target: &mut T, root: Members, visits: &mut Visits) {
    let mut pending_sets = Vec::new();
    let mut pending_objects = Vec::new();
    let mut outgoing = Vec::new();
    expand(
        target,
        root,
        &mut pending_sets,
        &mut pending_objects,
        visits,
    );
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant close_state(old(target), target, root, None, pending_sets@, pending_objects@, outgoing@, *old(visits), *visits), decreases remaining_objects(target.exposed()), pending_objects@.len()))]
    while let Some(id) = pending_objects.pop() {
        if target.is_exposed(id) {
            continue;
        }
        proof_decl! { let ghost before = target.exposed(); }
        target.expose_object(id, &mut outgoing);
        proof! { begin_drain(old(target), target, root, id, before, pending_objects@, outgoing@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant target.exposed() == before.insert(id), close_state(old(target), target, root, Some(id), pending_sets@, pending_objects@, outgoing@, *old(visits), *visits), decreases outgoing@.len()))]
        while let Some(next) = outgoing.pop() {
            proof_decl! { let ghost bo = pending_objects@; }
            expand(
                target,
                next,
                &mut pending_sets,
                &mut pending_objects,
                visits,
            );
            proof! { step_drain(old(target), target, root, id, next, bo, pending_objects@, outgoing@); }
        }
    }
    proof! { closure(old(target), root).finish(target.exposed()); }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires write_pre(old(target), base, written), ensures out == old(target).exposed().contains(base), write_post(old(target), final(target), base, written, *old(visits), *final(visits))))]
pub(super) fn expose_written<T: ExposeTarget>(
    target: &mut T,
    base: OriginId,
    written: Members,
    visits: &mut Visits,
) -> bool {
    if !target.is_exposed(base) {
        return false;
    }
    close(target, written, visits);
    proof! { finish_exposed_write(old(target), target, base, written); }
    true
}
