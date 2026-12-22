use crate::engine::types::OriginSetId;
use crate::bitmap::word_members;
use crate::closure::{Closure, closed};
use crate::marks;
use crate::{space, work};

verus! {
broadcast use crate::coverage::stack_ops;

// --- Monotone bitmap potential & work accounting ---

pub(super) open spec fn marked(marks: Bitmap, id: OriginSetId) -> bool { marks.has(id.0 as usize) }
pub(super) open spec fn node_words(node: OriginNode) -> nat { match node { OriginNode::Words((s, e)) if s <= e => (e - s) as nat, _ => 0 } }
#[verifier::inline] pub(super) open spec fn word_weight(nodes: Seq<OriginNode>) -> spec_fn(int) -> nat {
    |i: int| if 0 <= i < nodes.len() { node_words(nodes[i]) } else { 0 }
}
pub(super) open spec fn work_bounded(nodes: Seq<OriginNode>, m0: Bitmap, m1: Bitmap, v0: OriginDag<'_>, v1: OriginDag<'_>) -> bool {
    marks::accounted(m0, m1, nodes.len(), marks::unit(), v0.nodes.reads(), v1.nodes.reads())
        && marks::accounted(m0, m1, nodes.len(), word_weight(nodes), v0.words.reads(), v1.words.reads())
}
proof fn mark_set_cost(nodes: Seq<OriginNode>, a: Bitmap, b: Bitmap, id: OriginSetId)
    requires id.0 < nodes.len(), nodes.len() <= usize::MAX, !marked(a, id), b.view() =~= a.view().insert(id.0 as usize),
    ensures
        marks::weighted(b.view(), nodes.len(), marks::unit()) == marks::weighted(a.view(), nodes.len(), marks::unit()) + 1,
        marks::weighted(b.view(), nodes.len(), word_weight(nodes)) == marks::weighted(a.view(), nodes.len(), word_weight(nodes)) + node_words(nodes[id.0 as int]),
{
    marks::insert_weight(a, b, id.0 as usize, nodes.len(), marks::unit());
    marks::insert_weight(a, b, id.0 as usize, nodes.len(), word_weight(nodes));
}

// --- Immutable topological DAG, target model & termination ---

pub(super) struct Dag { pub(super) nodes: Seq<OriginNode>, pub(super) words: Seq<OriginWord> }
impl OriginDag<'_> {
    #[verifier::inline] pub(super) open spec fn view(self) -> Dag { Dag { nodes: self.nodes.items(), words: self.words.items() } }
}
impl Dag {
    pub(super) open spec fn valid(self) -> bool {
        self.nodes.len() <= usize::MAX && self.words.len() <= usize::MAX
            && (forall |i: int| 0 <= i < self.words.len() ==> (#[trigger] self.words[i]).index.0 <= u32::MAX / 32)
            && forall |i: int| 0 <= i < self.nodes.len() ==> match #[trigger] self.nodes[i] {
                OriginNode::Words((s, e)) => s <= e && e <= self.words.len(), OriginNode::Fork(_, c) => c[0].0 < i && c[1].0 < i,
            }
    }
    pub(super) open spec fn valid_member(self, m: Members) -> bool { match m { Members::Set(id) => id.0 < self.nodes.len(), _ => true } }
    pub(super) open spec fn node(self, id: OriginSetId) -> ISet<OriginId> decreases id.0 {
        if id.0 < self.nodes.len() { match self.nodes[id.0 as int] {
            OriginNode::Words((s, e)) => words_span(self.words, s as int, e as int),
            OriginNode::Fork(_, c) if c[0].0 < id.0 && c[1].0 < id.0 => self.node(c[0]) + self.node(c[1]), _ => ISet::empty(),
        }} else { ISet::empty() }
    }
    pub(super) open spec fn members(self, m: Members) -> ISet<OriginId> { match m { Members::Empty => ISet::empty(), Members::One(id) => ISet::empty().insert(id), Members::Set(id) => self.node(id) } }
    pub(super) open spec fn slots_members(self, slots: Seq<Members>) -> ISet<OriginId> decreases slots.len() { if slots.len() == 0 { ISet::empty() } else { self.slots_members(slots.drop_last()) + self.members(slots.last()) } }
    pub(super) open spec fn marks_valid(self, marks: Bitmap, base: ISet<OriginId>) -> bool { forall |id: OriginSetId| #[trigger] marked(marks, id) ==> id.0 < self.nodes.len() && self.node(id) <= base }
}

pub(super) trait ExposeModel: Sized {
    spec fn exposed(&self) -> ISet<OriginId>;
    spec fn slot_origins(&self, id: OriginId) -> Seq<Members>;
}

pub(super) open spec fn same_slots<T: ExposeModel>(a: &T, b: &T) -> bool { forall |x: OriginId| #[trigger] a.slot_origins(x) == b.slot_origins(x) }
pub(super) open spec fn exposed_step<T: ExposeModel>(a: &T, b: &T, id: OriginId, oo: Seq<Members>, no: Seq<Members>) -> bool { same_slots(a, b) && b.exposed() == a.exposed().insert(id) && no == oo + a.slot_origins(id) }
pub(super) open spec fn target_adj<T: ExposeModel>(d: Dag, t: &T) -> spec_fn(OriginId) -> ISet<OriginId> { |x: OriginId| d.slots_members(t.slot_origins(x)) }
#[verifier::inline] pub(super) open spec fn marks_progress(nodes: Seq<OriginNode>, m0: Bitmap, m1: Bitmap, v0: OriginDag<'_>, v1: OriginDag<'_>) -> bool {
    v0.view() == v1.view() && m0.view() <= m1.view() && (space() ==> marks::space_bounded(m0, m1, nodes.len())) && (work() ==> work_bounded(nodes, m0, m1, v0, v1))
}
#[verifier::inline] pub(super) open spec fn marks_ok(d: Dag, m0: Bitmap, m1: Bitmap, cov: ISet<OriginId>, v0: OriginDag<'_>, v1: OriginDag<'_>) -> bool {
    d.marks_valid(m1, cov) && marks_progress(d.nodes, m0, m1, v0, v1)
}
#[verifier::opaque] spec fn remaining_objects(exposed: ISet<OriginId>) -> nat {
    Set::<int>::range(0, u32::MAX as int + 1).filter(|i: int| !exposed.contains(OriginId(i as u32))).len()
}

// Membership and ordered traversal of each word span

pub(super) open spec fn words_span(words: Seq<OriginWord>, s: int, e: int) -> ISet<OriginId> decreases e - s {
    if e <= s { ISet::empty() } else { words_span(words, s, e - 1) + word_members(words[e - 1]) }
}

spec fn leaf_pre(words: Seq<OriginWord>, s: usize, e: usize) -> bool { s <= e && e <= words.len() && forall |i: int| s <= i < e ==> (#[trigger] words[i]).index.0 <= u32::MAX / 32 }
spec fn leaf_inv(words: Seq<OriginWord>, exposed: ISet<OriginId>, bl: Seq<OriginId>, po: Seq<OriginId>, s: usize, e: usize, done: int, w0: ReadSlice<'_, OriginWord>, w1: ReadSlice<'_, OriginWord>) -> bool {
    let sp = words_span(words, s as int, s + done);
    w0.items() == w1.items() && s <= e && e <= words.len() && 0 <= done <= e - s && bl.to_iset() <= po.to_iset() && po.to_iset() <= bl.to_iset() + sp
        && sp <= exposed + po.to_iset() && (work() ==> w1.reads().positions().len() == w0.reads().positions().len() + done)
}
spec fn word_inv(words: Seq<OriginWord>, exposed: ISet<OriginId>, bl: Seq<OriginId>, po: Seq<OriginId>, s: usize, i: usize, cur: OriginWord) -> bool {
    let orig = words[i as int]; let cov = exposed + po.to_iset();
    s <= i < words.len() && cur.index == orig.index && word_members(cur) <= word_members(orig) && word_members(orig) <= word_members(cur) + cov
        && words_span(words, s as int, i as int) <= cov && bl.to_iset() <= po.to_iset() && po.to_iset() <= bl.to_iset() + words_span(words, s as int, i as int + 1)
}

spec fn rank(m: Members) -> nat {
    match m { Members::Set(id) => id.0 as nat + 1, _ => 0 }
}

// An unfinished ancestor has a higher ID. Only a smaller subtree can be skipped.
spec fn expand_pre(d: Dag, marks: Bitmap, exposed: ISet<OriginId>, m: Members, pending: Seq<OriginId>) -> bool {
    d.valid() && d.valid_member(m) && forall |id: OriginSetId|
        marked(marks, id) && id.0 < rank(m) ==> #[trigger] d.node(id) <= exposed + pending.to_iset()
}

spec fn expand_post(d: Dag, m0: Bitmap, m1: Bitmap, exposed: ISet<OriginId>, m: Members,
                    p0: Seq<OriginId>, p1: Seq<OriginId>, v0: OriginDag<'_>, v1: OriginDag<'_>) -> bool {
    let cov = exposed + p1.to_iset();
    &&& marks_progress(d.nodes, m0, m1, v0, v1)
    &&& p0.to_iset() <= p1.to_iset() && p1.to_iset() <= p0.to_iset() + d.members(m)
    &&& d.members(m) <= cov
    &&& forall |id: OriginSetId| #[trigger] marked(m1, id) && !marked(m0, id)
        ==> id.0 < rank(m) && d.node(id) <= cov
}

// --- Least monotone closure & later-write invariant ---

pub(super) open spec fn target_step<T: ExposeModel>(d: Dag, t: &T) -> spec_fn(OriginId, OriginId) -> bool {
    |x: OriginId, y: OriginId| target_adj(d, t)(x).contains(y)
}
#[verifier::inline] pub(super) open spec fn closure<T: ExposeModel>(d: Dag, t: &T, root: Members) -> Closure<OriginId> {
    Closure { base: t.exposed(), seed: d.members(root), step: target_step(d, t) }
}
#[verifier::inline] spec fn all_needed(c: Closure<OriginId>, e: ISet<OriginId>, po: Seq<OriginId>) -> bool {
    forall |x: OriginId| #![trigger e.contains(x)] #![trigger po.to_iset().contains(x)] (e + po.to_iset()).contains(x) ==> c.needed(x)
}

pub(super) open spec fn valid_slots(d: Dag, slots: Seq<Members>) -> bool { slots.all(|m: Members| d.valid_member(m)) }
pub(super) open spec fn close_pre<T: ExposeModel>(d: Dag, marks: Bitmap, t: &T, root: Members) -> bool {
    d.valid() && d.valid_member(root) && (forall |x: OriginId| valid_slots(d, #[trigger] t.slot_origins(x))) && d.marks_valid(marks, t.exposed())
}
pub(super) open spec fn close_post<T: ExposeModel>(d: Dag, m0: Bitmap, m1: Bitmap, a: &T, b: &T, root: Members, v0: OriginDag<'_>, v1: OriginDag<'_>) -> bool {
    same_slots(a, b) && marks_ok(d, m0, m1, b.exposed(), v0, v1) && closure(d, a, root).least(b.exposed())
}
spec fn close_state<T: ExposeModel>(d: Dag, m0: Bitmap, m1: Bitmap, a: &T, b: &T, root: Members, active: Option<OriginId>, po: Seq<OriginId>, out: Seq<Members>, v0: OriginDag<'_>, v1: OriginDag<'_>) -> bool {
    let c = closure(d, a, root); let cov = b.exposed() + po.to_iset(); let pout = d.slots_members(out);
    same_slots(a, b) && marks_ok(d, m0, m1, cov, v0, v1) && a.exposed() <= b.exposed() && c.seed <= cov && all_needed(c, b.exposed(), po)
        && (forall |x: OriginId, y: OriginId| #[trigger] b.exposed().contains(x) && !a.exposed().contains(x) && active != Some(x) && #[trigger] (c.step)(x, y) ==> cov.contains(y))
        && match active {
            None => out.len() == 0,
            Some(id) => b.exposed().contains(id) && !a.exposed().contains(id) && target_adj(d, a)(id) <= cov + pout && valid_slots(d, out) && pout <= target_adj(d, a)(id),
        }
}
proof fn begin_drain<T: ExposeModel>(d: Dag, a: &T, b: &T, root: Members, id: OriginId, before: ISet<OriginId>, po: Seq<OriginId>, out: Seq<Members>)
    requires same_slots(a, b), forall |x: OriginId| valid_slots(d, #[trigger] a.slot_origins(x)), !before.contains(id), b.exposed() == before.insert(id), a.exposed() <= before, out == a.slot_origins(id),
    ensures remaining_objects(b.exposed()) < remaining_objects(before), b.exposed() + po.to_iset() =~= before + po.push(id).to_iset(),
        valid_slots(d, out), d.slots_members(out) =~= target_adj(d, a)(id),
{
    reveal(remaining_objects);
    let bset = Set::<int>::range(0, u32::MAX as int + 1).filter(|i: int| !before.contains(OriginId(i as u32)));
    let aset = Set::<int>::range(0, u32::MAX as int + 1).filter(|i: int| !b.exposed().contains(OriginId(i as u32)));
    assert(bset.contains(id.0 as int) && aset =~= bset.remove(id.0 as int) && valid_slots(d, a.slot_origins(id)));
}
proof fn step_drain<T: ExposeModel>(d: Dag, a: &T, b: &T, root: Members, active: OriginId, next: Members, bo: Seq<OriginId>, ao: Seq<OriginId>, rest: Seq<Members>)
    requires same_slots(a, b), !a.exposed().contains(active), closure(d, a, root).needed(active), all_needed(closure(d, a, root), b.exposed(), bo),
        d.slots_members(rest.push(next)) <= target_adj(d, a)(active), target_adj(d, a)(active) <= b.exposed() + bo.to_iset() + d.slots_members(rest.push(next)),
        bo.to_iset() <= ao.to_iset(), ao.to_iset() <= bo.to_iset() + d.members(next), d.members(next) <= b.exposed() + ao.to_iset(),
    ensures d.slots_members(rest) <= target_adj(d, a)(active), target_adj(d, a)(active) <= b.exposed() + ao.to_iset() + d.slots_members(rest),
        all_needed(closure(d, a, root), b.exposed(), ao),
{
    let c = closure(d, a, root);
    assert(rest.push(next).drop_last() =~= rest && rest.push(next).last() == next);
    assert forall |x: OriginId| #![trigger b.exposed().contains(x)] #![trigger ao.to_iset().contains(x)] (b.exposed() + ao.to_iset()).contains(x) implies c.needed(x) by {
        if !b.exposed().contains(x) && !bo.to_iset().contains(x) {
            assert(d.members(next).contains(x) && (c.step)(active, x));
            c.step_needed(active, x);
        }
    };
}

pub(super) open spec fn write_pre<T: ExposeModel>(d: Dag, marks: Bitmap, t: &T, base: OriginId, written: Members) -> bool {
    let step = target_step(d, t); let added = d.members(written);
    close_pre(d, marks, t, written) && added <= target_adj(d, t)(base) && forall |x: OriginId, y: OriginId|
        #[trigger] t.exposed().contains(x) && #[trigger] step(x, y) ==> t.exposed().contains(y) || (x == base && added.contains(y))
}
pub(super) open spec fn write_post<T: ExposeModel>(d: Dag, m0: Bitmap, m1: Bitmap, a: &T, b: &T, base: OriginId, written: Members, v0: OriginDag<'_>, v1: OriginDag<'_>) -> bool {
    let step = target_step(d, a);
    same_slots(a, b) && marks_ok(d, m0, m1, b.exposed(), v0, v1) && a.exposed() <= b.exposed() && closed(b.exposed(), step)
        && forall |m: ISet<OriginId>| a.exposed() <= m && #[trigger] closed(m, step) ==> b.exposed() <= m
}
}
