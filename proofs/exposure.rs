use crate::{space, work};

mod base {
    use super::OriginId;
    use vstd::prelude::*;
    verus! {
        broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        pub(super) broadcast proof fn pop_push<T>(s: Seq<T>)
            requires s.len() > 0, ensures (#[trigger] s.subrange(0, s.len() - 1)).push(s.last()) =~= s, {}
        pub(super) broadcast proof fn push_at_len<T>(s: Seq<T>, x: T)
            ensures (#[trigger] s.push(x))[s.len() as int] == x, {}
        pub(super) broadcast proof fn pop_already_covered(exposed: ISet<OriginId>, s: Seq<OriginId>)
            requires s.len() > 0, exposed.contains(s.last()),
            ensures #[trigger] exposed.union(s.subrange(0, s.len() - 1).to_iset()) =~= exposed.union(s.to_iset()),
        { assert(s.subrange(0, s.len() - 1).push(s.last()) =~= s); }
    }
}

verus! {
broadcast use { vstd::seq_lib::lemma_seq_contains_after_push, base::pop_push, base::push_at_len, base::pop_already_covered };

// --- Bit-level OriginWord semantics ---

pub(crate) open spec fn word_members(w: OriginWord) -> ISet<OriginId> {
    ISet::new(|id: OriginId| w.bits != 0 && id.0 / 32 == w.index.0 && (w.bits & (1u32 << (id.0 % 32))) != 0)
}
pub(crate) open spec fn word_popped(a: OriginWord, b: OriginWord, out: Option<OriginId>) -> bool {
    match out {
        None => a.bits == 0 && b == a && word_members(a) =~= ISet::empty(),
        Some(id) => b.index == a.index && b.bits < a.bits && word_members(a).contains(id)
            && !word_members(b).contains(id) && word_members(a) =~= word_members(b).insert(id),
    }
}
#[verifier::bit_vector]
proof fn bv_bit_step(b: u32, k: u32)
    requires k < 32,
    ensures (b & sub(1u32 << 0u32, 1u32)) == 0, ((b & (1u32 << k)) != 0) == (((b >> k) & 1u32) == 1u32),
        k < 31 && (b & sub(1u32 << k, 1u32)) == 0 && (b & (1u32 << k)) == 0 ==> (b & sub(1u32 << add(k, 1u32), 1u32)) == 0, {}
#[verifier::bit_vector]
proof fn bv_clear_lowest(b: u32, bit: u32, j: u32)
    requires b != 0, bit < 32, (b & (1u32 << bit)) != 0, (b & sub(1u32 << bit, 1u32)) == 0, j < 32,
    ensures (b & sub(b, 1u32)) < b, (((b & sub(b, 1u32)) & (1u32 << j)) != 0) ==> (b & sub(b, 1u32)) != 0,
        (((b & sub(b, 1u32)) & (1u32 << j)) != 0) == ((b & (1u32 << j)) != 0 && j != bit), {}
proof fn low_bits_zero(b: u32, k: u32)
    requires k < 32, forall |i: u32| i < k ==> ((#[trigger] (b >> i)) & 1u32) == 0u32,
    ensures (b & sub(1u32 << k, 1u32)) == 0, decreases k,
{ if k == 0 { bv_bit_step(b, 0); } else { let p = (k - 1) as u32; low_bits_zero(b, p); assert(((b >> p) & 1u32) == 0u32); bv_bit_step(b, p); } }
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_word_pop(a: OriginWord, b: OriginWord, bit: u32)
    requires a.bits != 0, a.index.0 <= u32::MAX / 32, bit == a.bits.trailing_zeros(),
        b.index == a.index, b.bits == (a.bits & sub(a.bits, 1u32)),
    ensures bit < 32, a.index.0 * 32 + bit <= u32::MAX, word_popped(a, b, Some(OriginId((a.index.0 * 32 + bit) as u32))),
{
    vstd::std_specs::bits::axiom_u32_trailing_zeros(a.bits);
    bv_bit_step(a.bits, bit); low_bits_zero(a.bits, bit);
    let popped = OriginId((a.index.0 * 32 + bit) as u32); bv_clear_lowest(a.bits, bit, bit);
    assert(popped.0 / 32 == a.index.0 && popped.0 % 32 == bit);
    assert forall |id: OriginId| #[trigger] word_members(a).contains(id) <==> word_members(b).insert(popped).contains(id) by {
        if id.0 / 32 == a.index.0 { bv_clear_lowest(a.bits, bit, id.0 % 32); assert((id.0 % 32 == bit) == (id == popped)); }
    }
}

// --- Monotone mark potential & work accounting ---

pub(super) open spec fn marked(marks: Seq<bool>, id: OriginSetId) -> bool { id.0 < marks.len() && marks[id.0 as int] }
pub(super) open spec fn marks_mono(a: Seq<bool>, b: Seq<bool>) -> bool { forall |id: OriginSetId| #[trigger] marked(a, id) ==> marked(b, id) }
pub(super) open spec fn node_words(node: OriginNode) -> nat { match node { OriginNode::Words((s, e)) if s <= e => (e - s) as nat, _ => 0 } }
#[verifier::opaque] pub(super) open spec fn count_marked(m: Seq<bool>) -> nat decreases m.len() {
    if m.len() == 0 { 0 } else { count_marked(m.drop_last()) + if m.last() { 1nat } else { 0nat } }
}
#[verifier::opaque] pub(super) open spec fn marked_words(nodes: Seq<OriginNode>, m: Seq<bool>) -> nat decreases m.len() {
    if m.len() == 0 { 0 } else { let i = m.len() - 1; marked_words(nodes, m.drop_last()) + if m.last() && i < nodes.len() { node_words(nodes[i]) } else { 0 } }
}
pub(super) open spec fn work_bounded(nodes: Seq<OriginNode>, m0: Seq<bool>, m1: Seq<bool>, v0: Visits, v1: Visits) -> bool {
    v1.nodes.positions().len() + count_marked(m0) == v0.nodes.positions().len() + count_marked(m1)
        && v1.words.positions().len() + marked_words(nodes, m0) == v0.words.positions().len() + marked_words(nodes, m1)
}
spec fn marks_inserted(a: Seq<bool>, b: Seq<bool>, id: OriginSetId) -> bool {
    a.len() <= b.len() && id.0 < b.len() && (b.len() <= a.len() || b.len() <= id.0 + 1)
        && forall |j: int| 0 <= j < b.len() ==> b[j] == (j == id.0 || (j < a.len() && a[j]))
}
proof fn pad_false_cost(nodes: Seq<OriginNode>, a: Seq<bool>, b: Seq<bool>)
    requires a.len() <= b.len(), forall |j: int| 0 <= j < b.len() ==> b[j] == (j < a.len() && a[j]),
    ensures count_marked(b) == count_marked(a), marked_words(nodes, b) == marked_words(nodes, a), decreases b.len() - a.len(),
{ reveal(count_marked); reveal(marked_words); if b.len() == a.len() { assert(a =~= b); } else { pad_false_cost(nodes, a, b.drop_last()); } }
#[verifier::spinoff_prover]
proof fn mark_set_cost(nodes: Seq<OriginNode>, a: Seq<bool>, b: Seq<bool>, id: OriginSetId)
    requires id.0 < nodes.len(), !marked(a, id), marks_inserted(a, b, id),
    ensures count_marked(b) == count_marked(a) + 1, marked_words(nodes, b) == marked_words(nodes, a) + node_words(nodes[id.0 as int]), decreases b.len(),
{
    reveal(count_marked); reveal(marked_words);
    let ap = if a.len() == b.len() { a.drop_last() } else { a };
    if b.len() - 1 == id.0 { pad_false_cost(nodes, ap, b.drop_last()); } else { mark_set_cost(nodes, ap, b.drop_last(), id); }
}

// --- Immutable topological DAG, target model & termination ---

pub(super) struct Dag { pub(super) nodes: Seq<OriginNode>, pub(super) words: Seq<OriginWord> }
impl Dag {
    pub(super) open spec fn valid(self) -> bool {
        self.nodes.len() <= usize::MAX && self.words.len() <= usize::MAX
            && (forall |i: int| 0 <= i < self.words.len() ==> (#[trigger] self.words[i]).index.0 <= u32::MAX / 32)
            && forall |i: int| 0 <= i < self.nodes.len() ==> match #[trigger] self.nodes[i] {
                OriginNode::Words((s, e)) => s <= e && e <= self.words.len(), OriginNode::Fork(_, c) => c[0].0 < i && c[1].0 < i,
            }
    }
    pub(super) open spec fn valid_member(self, m: Members) -> bool { match m { Members::Set(id) => id.0 < self.nodes.len(), _ => true } }
    pub(super) open spec fn span(self, s: int, e: int) -> ISet<OriginId> decreases e - s { if e <= s { ISet::empty() } else { self.span(s, e - 1) + word_members(self.words[e - 1]) } }
    pub(super) open spec fn node(self, id: OriginSetId) -> ISet<OriginId> decreases id.0 {
        if id.0 < self.nodes.len() { match self.nodes[id.0 as int] {
            OriginNode::Words((s, e)) => self.span(s as int, e as int),
            OriginNode::Fork(_, c) if c[0].0 < id.0 && c[1].0 < id.0 => self.node(c[0]) + self.node(c[1]), _ => ISet::empty(),
        }} else { ISet::empty() }
    }
    pub(super) open spec fn members(self, m: Members) -> ISet<OriginId> { match m { Members::Empty => ISet::empty(), Members::One(id) => ISet::empty().insert(id), Members::Set(id) => self.node(id) } }
    pub(super) open spec fn slots_members(self, slots: Seq<Members>) -> ISet<OriginId> decreases slots.len() { if slots.len() == 0 { ISet::empty() } else { self.slots_members(slots.drop_last()) + self.members(slots.last()) } }
    spec fn covered(self, base: ISet<OriginId>, stack: Seq<OriginSetId>, bound: nat) -> ISet<OriginId> {
        base + ISet::new(|x: OriginId| exists |i: int| 0 <= i < stack.len() && (#[trigger] stack[i]).0 < bound && self.node(stack[i]).contains(x))
    }
    pub(super) open spec fn marks_valid(self, marks: Seq<bool>, base: ISet<OriginId>) -> bool { forall |id: OriginSetId| #[trigger] marked(marks, id) ==> id.0 < self.nodes.len() && self.node(id) <= base }
    spec fn marks_covered(self, marks: Seq<bool>, base: ISet<OriginId>, stack: Seq<OriginSetId>) -> bool { forall |id: OriginSetId| #[trigger] marked(marks, id) ==> id.0 < self.nodes.len() && self.node(id) <= self.covered(base, stack, id.0 as nat) }
    spec fn stack_ok(self, m: ISet<OriginId>, stack: Seq<OriginSetId>) -> bool { forall |i: int| 0 <= i < stack.len() ==> { let s = #[trigger] stack[i]; s.0 < self.nodes.len() && self.node(s) <= m } }
}

pub(super) trait ExposeModel: Sized {
    spec fn nodes(&self) -> Seq<OriginNode>;
    spec fn words(&self) -> Seq<OriginWord>;
    spec fn marks(&self) -> Seq<bool>;
    spec fn exposed(&self) -> ISet<OriginId>;
    spec fn slot_origins(&self, id: OriginId) -> Seq<Members>;
}

struct Snap { marks: Seq<bool>, pending: Seq<OriginId>, visits: Visits }
#[verifier::inline] pub(super) open spec fn dag<T: ExposeModel>(t: &T) -> Dag { Dag { nodes: t.nodes(), words: t.words() } }
#[verifier::inline] spec fn snap<T: ExposeModel>(t: &T, pending: Seq<OriginId>, visits: Visits) -> Snap { Snap { marks: t.marks(), pending, visits } }
pub(super) open spec fn same_graph<T: ExposeModel>(a: &T, b: &T) -> bool { a.nodes() == b.nodes() && a.words() == b.words() && forall |x: OriginId| #[trigger] a.slot_origins(x) == b.slot_origins(x) }
pub(super) open spec fn marks_mut<T: ExposeModel>(a: &T, b: &T, om: Seq<bool>, nm: Seq<bool>) -> bool { om == a.marks() && nm == b.marks() && same_graph(a, b) && b.exposed() == a.exposed() }
pub(super) open spec fn exposed_step<T: ExposeModel>(a: &T, b: &T, id: OriginId, oo: Seq<Members>, no: Seq<Members>) -> bool { same_graph(a, b) && b.marks() == a.marks() && b.exposed() == a.exposed().insert(id) && no == oo + a.slot_origins(id) }
pub(super) open spec fn target_adj<T: ExposeModel>(t: &T) -> spec_fn(OriginId) -> ISet<OriginId> { |x: OriginId| dag(t).slots_members(t.slot_origins(x)) }
spec fn set_marked(a: Seq<bool>, b: Seq<bool>, id: OriginSetId, fresh: bool) -> bool { fresh == !marked(a, id) && (!fresh ==> b =~= a) && marks_inserted(a, b, id) }
#[verifier::inline] pub(super) open spec fn marks_progress(nodes: Seq<OriginNode>, m0: Seq<bool>, m1: Seq<bool>, v0: Visits, v1: Visits) -> bool {
    marks_mono(m0, m1) && (space() ==> m1.len() <= m0.len() || m1.len() <= nodes.len()) && (work() ==> work_bounded(nodes, m0, m1, v0, v1))
}
#[verifier::inline] pub(super) open spec fn marks_ok<T: ExposeModel>(a: &T, b: &T, cov: ISet<OriginId>, v0: Visits, v1: Visits) -> bool {
    same_graph(a, b) && dag(b).marks_valid(b.marks(), cov) && marks_progress(b.nodes(), a.marks(), b.marks(), v0, v1)
}
spec fn dag_size(nodes: Seq<OriginNode>, id: OriginSetId) -> nat decreases id.0 {
    if id.0 < nodes.len() { match nodes[id.0 as int] { OriginNode::Fork(_, c) if c[0].0 < id.0 && c[1].0 < id.0 => 1 + dag_size(nodes, c[0]) + dag_size(nodes, c[1]), _ => 1 } } else { 1 }
}
spec fn stack_weight(nodes: Seq<OriginNode>, stack: Seq<OriginSetId>) -> nat decreases stack.len() {
    if stack.len() == 0 { 0 } else { stack_weight(nodes, stack.drop_last()) + dag_size(nodes, stack.last()) }
}
#[verifier::opaque] spec fn remaining_objects(exposed: ISet<OriginId>) -> nat {
    Set::<int>::range(0, u32::MAX as int + 1).filter(|i: int| !exposed.contains(OriginId(i as u32))).len()
}

// --- expand contracts & step proofs ---

spec fn leaf_pre<T: ExposeModel>(t: &T, s: usize, e: usize) -> bool { s <= e && e <= t.words().len() && forall |i: int| s <= i < e ==> (#[trigger] t.words()[i]).index.0 <= u32::MAX / 32 }
spec fn leaf_inv<T: ExposeModel>(t: &T, bl: Seq<OriginId>, po: Seq<OriginId>, s: usize, e: usize, done: int, w0: Reads, w1: Reads) -> bool {
    let sp = dag(t).span(s as int, s + done);
    s <= e && e <= t.words().len() && 0 <= done <= e - s && bl.to_iset() <= po.to_iset() && po.to_iset() <= bl.to_iset() + sp
        && sp <= t.exposed() + po.to_iset() && (work() ==> w1.positions().len() == w0.positions().len() + done)
}
spec fn word_inv<T: ExposeModel>(t: &T, bl: Seq<OriginId>, po: Seq<OriginId>, s: usize, i: usize, cur: OriginWord) -> bool {
    let orig = t.words()[i as int]; let cov = t.exposed() + po.to_iset();
    s <= i < t.words().len() && cur.index == orig.index && word_members(cur) <= word_members(orig) && word_members(orig) <= word_members(cur) + cov
        && dag(t).span(s as int, i as int) <= cov && bl.to_iset() <= po.to_iset() && po.to_iset() <= bl.to_iset() + dag(t).span(s as int, i as int + 1)
}

struct Walk { dag: Dag, target: ISet<OriginId>, exposed: ISet<OriginId>, start: Snap }
#[verifier::inline] spec fn walk<T: ExposeModel>(a: &T, member: Members, p0: Seq<OriginId>, v0: Visits) -> Walk {
    Walk { dag: dag(a), target: dag(a).members(member), exposed: a.exposed(), start: snap(a, p0, v0) }
}
spec fn node_entered(nodes: Seq<OriginNode>, s1: Snap, s2: Snap, cur: OriginSetId) -> bool {
    marks_inserted(s1.marks, s2.marks, cur) && (work() ==> !marked(s1.marks, cur)
        && s2.visits.nodes.positions().len() == s1.visits.nodes.positions().len() + 1
        && s2.visits.words.positions().len() == s1.visits.words.positions().len() + node_words(nodes[cur.0 as int]))
}

impl Walk {
    #[verifier::inline] spec fn base(self, s: Snap) -> ISet<OriginId> { self.exposed + s.pending.to_iset() }
    spec fn state(self, s: Snap, stack: Seq<OriginSetId>) -> bool {
        self.dag.valid() && marks_progress(self.dag.nodes, self.start.marks, s.marks, self.start.visits, s.visits)
            && self.dag.stack_ok(self.target, stack) && self.start.pending.to_iset() <= s.pending.to_iset()
            && s.pending.to_iset() <= self.start.pending.to_iset() + self.target
            && self.target <= self.dag.covered(self.base(s), stack, self.dag.nodes.len()) && self.dag.marks_covered(s.marks, self.base(s), stack)
    }
    spec fn popped(self, s: Snap, rest: Seq<OriginSetId>, cur: OriginSetId) -> bool {
        self.state(s, rest)
            && (rest.len() == 0 ==> self.target <= self.base(s) && self.dag.marks_valid(s.marks, self.base(s)))
            && (rest.len() > 0 ==> rest.last().0 < self.dag.nodes.len() && stack_weight(self.dag.nodes, rest) < stack_weight(self.dag.nodes, rest.push(cur)))
    }
    #[verifier::spinoff_prover]
    proof fn advance(self, s1: Snap, s2: Snap, rest: Seq<OriginSetId>, cur: OriginSetId, next: Seq<OriginSetId>)
        requires cur.0 < self.dag.nodes.len(), self.state(s1, rest.push(cur)), rest.len() <= next.len(),
            forall |i: int| 0 <= i < rest.len() ==> #[trigger] next[i] == rest[i],
            s1.pending.to_iset() <= s2.pending.to_iset(), s2.pending.to_iset() <= self.start.pending.to_iset() + self.target,
            self.dag.node(cur) <= self.dag.covered(self.base(s2), next, cur.0 as nat),
            forall |id: OriginSetId| #[trigger] marked(s2.marks, id) ==> id == cur || marked(s1.marks, id),
            marks_progress(self.dag.nodes, self.start.marks, s2.marks, self.start.visits, s2.visits),
            next != rest ==> self.dag.stack_ok(self.target, next),
        ensures self.state(s2, next), next == rest ==> self.popped(s2, rest, cur),
    {
        let stack = rest.push(cur); let b0 = self.base(s1); let b1 = self.base(s2);
        assert(stack.drop_last() =~= rest && stack.last() == cur);
        if next == rest && rest.len() > 0 { assert(stack[rest.len() - 1] == rest.last()); }
        assert forall |bound: nat, x: OriginId| self.dag.covered(b0, stack, bound).contains(x) implies self.dag.covered(b1, next, bound).contains(x) by {
            if !b0.contains(x) {
                let i = choose |i: int| 0 <= i < stack.len() && (#[trigger] stack[i]).0 < bound && self.dag.node(stack[i]).contains(x);
                if i < rest.len() { assert(next[i] == stack[i]); } else if !b1.contains(x) {
                    let j = choose |j: int| 0 <= j < next.len() && (#[trigger] next[j]).0 < cur.0 && self.dag.node(next[j]).contains(x);
                    assert(next[j].0 < bound);
                }
            }
        };
        if next.len() == 0 { assert forall |bound: nat| self.dag.covered(b1, next, bound) =~= b1 by {}; }
    }
    proof fn step_skip(self, s: Snap, rest: Seq<OriginSetId>, cur: OriginSetId)
        requires cur.0 < self.dag.nodes.len(), marked(s.marks, cur), self.state(s, rest.push(cur)), ensures self.popped(s, rest, cur),
    {
        let stack = rest.push(cur); let b = self.base(s);
        assert(self.dag.node(cur) <= self.dag.covered(b, rest, cur.0 as nat)) by {
            assert forall |x: OriginId| #[trigger] self.dag.node(cur).contains(x) implies self.dag.covered(b, rest, cur.0 as nat).contains(x) by {
                if !b.contains(x) { let j = choose |j: int| 0 <= j < stack.len() && (#[trigger] stack[j]).0 < cur.0 && self.dag.node(stack[j]).contains(x); assert(j < rest.len() && rest[j] == stack[j]); }
            }
        };
        self.advance(s, s, rest, cur, rest);
    }
    proof fn step_leaf(self, s1: Snap, s2: Snap, rest: Seq<OriginSetId>, cur: OriginSetId, s: usize, e: usize)
        requires cur.0 < self.dag.nodes.len(), self.dag.nodes[cur.0 as int] == OriginNode::Words((s, e)),
            self.state(s1, rest.push(cur)), node_entered(self.dag.nodes, s1, s2, cur),
            s1.pending.to_iset() <= s2.pending.to_iset(), s2.pending.to_iset() <= s1.pending.to_iset() + self.dag.span(s as int, e as int),
            self.dag.span(s as int, e as int) <= self.base(s2),
        ensures self.popped(s2, rest, cur),
    {
        assert(rest.push(cur)[rest.len() as int] == cur && self.dag.node(cur) =~= self.dag.span(s as int, e as int));
        if work() { mark_set_cost(self.dag.nodes, s1.marks, s2.marks, cur); }
        self.advance(s1, s2, rest, cur, rest);
    }
    #[verifier::spinoff_prover]
    proof fn step_fork(self, s1: Snap, s2: Snap, rest: Seq<OriginSetId>, cur: OriginSetId, l: OriginSetId, r: OriginSetId)
        requires cur.0 < self.dag.nodes.len(), self.dag.nodes[cur.0 as int] matches OriginNode::Fork(_, [a, b]) && a == l && b == r,
            self.state(s1, rest.push(cur)), node_entered(self.dag.nodes, s1, s2, cur), s2.pending == s1.pending,
        ensures self.state(s2, rest.push(r).push(l)),
            l.0 < self.dag.nodes.len() && stack_weight(self.dag.nodes, rest.push(r).push(l)) < stack_weight(self.dag.nodes, rest.push(cur)),
    {
        let stack = rest.push(cur); let ns = rest.push(r).push(l); let b = self.base(s1); let ri = rest.len() as int;
        assert(stack.drop_last() =~= rest && ns.drop_last() =~= rest.push(r) && rest.push(r).drop_last() =~= rest && stack[ri] == cur);
        assert(dag_size(self.dag.nodes, cur) == 1 + dag_size(self.dag.nodes, l) + dag_size(self.dag.nodes, r) && self.dag.node(cur) =~= self.dag.node(l) + self.dag.node(r));
        assert(stack_weight(self.dag.nodes, rest.push(r)) == stack_weight(self.dag.nodes, rest) + dag_size(self.dag.nodes, r));
        assert(stack_weight(self.dag.nodes, ns) == stack_weight(self.dag.nodes, rest.push(r)) + dag_size(self.dag.nodes, l));
        assert(stack_weight(self.dag.nodes, stack) == stack_weight(self.dag.nodes, rest) + dag_size(self.dag.nodes, cur));
        assert forall |i: int| 0 <= i < ns.len() implies { let s = #[trigger] ns[i]; s.0 < self.dag.nodes.len() && self.dag.node(s) <= self.target } by { if i < ri { assert(ns[i] == stack[i]); } };
        assert(self.dag.node(cur) <= self.dag.covered(b, ns, cur.0 as nat)) by {
            assert forall |x: OriginId| #[trigger] self.dag.node(cur).contains(x) implies self.dag.covered(b, ns, cur.0 as nat).contains(x) by {
                if self.dag.node(l).contains(x) { assert(ns[ri + 1] == l); } else { assert(ns[ri] == r); }
            }
        };
        if work() { mark_set_cost(self.dag.nodes, s1.marks, s2.marks, cur); }
        self.advance(s1, s2, rest, cur, ns);
    }
}

spec fn expand_pre<T: ExposeModel>(t: &T, member: Members, ps: Seq<OriginSetId>, po: Seq<OriginId>) -> bool {
    let d = dag(t); d.valid() && d.valid_member(member) && ps.len() == 0 && d.marks_valid(t.marks(), t.exposed() + po.to_iset())
}
spec fn expand_post<T: ExposeModel>(a: &T, b: &T, member: Members, p0: Seq<OriginId>, p1: Seq<OriginId>, ps: Seq<OriginSetId>, v0: Visits, v1: Visits) -> bool {
    let m = dag(a).members(member); let cov = b.exposed() + p1.to_iset();
    marks_ok(a, b, cov, v0, v1) && b.exposed() == a.exposed() && ps.len() == 0 && p0.to_iset() <= p1.to_iset() && p1.to_iset() <= p0.to_iset() + m && m <= cov
}
spec fn expand_inv<T: ExposeModel>(a: &T, b: &T, member: Members, p0: Seq<OriginId>, ps: Seq<OriginSetId>, cur: OriginSetId, po: Seq<OriginId>, v0: Visits, v1: Visits) -> bool {
    same_graph(a, b) && b.exposed() == a.exposed() && cur.0 < b.nodes().len() && walk(a, member, p0, v0).state(snap(b, po, v1), ps.push(cur))
}

// --- Least monotone closure & later-write invariant ---

pub(super) open spec fn closed(e: ISet<OriginId>, adj: spec_fn(OriginId) -> ISet<OriginId>) -> bool {
    forall |x: OriginId, y: OriginId| #[trigger] e.contains(x) && #[trigger] adj(x).contains(y) ==> e.contains(y)
}
pub(super) struct Closure { pub(super) adj: spec_fn(OriginId) -> ISet<OriginId>, pub(super) e0: ISet<OriginId>, pub(super) r: ISet<OriginId> }
#[verifier::inline] pub(super) open spec fn closure<T: ExposeModel>(t: &T, root: Members) -> Closure {
    Closure { adj: target_adj(t), e0: t.exposed(), r: dag(t).members(root) }
}
impl Closure {
    pub(super) open spec fn extends(self, m: ISet<OriginId>) -> bool {
        self.e0 <= m && self.r <= m && forall |x: OriginId, y: OriginId| #[trigger] m.contains(x) && !self.e0.contains(x) && #[trigger] (self.adj)(x).contains(y) ==> m.contains(y)
    }
    pub(super) open spec fn needed(self, x: OriginId) -> bool { forall |m: ISet<OriginId>| #[trigger] self.extends(m) ==> m.contains(x) }
    pub(super) open spec fn least(self, e: ISet<OriginId>) -> bool {
        self.extends(e) && (forall |x: OriginId| #[trigger] e.contains(x) <==> self.needed(x))
            && (closed(self.e0, self.adj) ==> (closed(e, self.adj) && forall |m: ISet<OriginId>| self.e0 <= m && self.r <= m && #[trigger] closed(m, self.adj) ==> e <= m))
    }
    #[verifier::inline] spec fn all_needed(self, e: ISet<OriginId>, po: Seq<OriginId>) -> bool {
        forall |x: OriginId| #![trigger e.contains(x)] #![trigger po.to_iset().contains(x)] (e + po.to_iset()).contains(x) ==> self.needed(x)
    }
    proof fn finish(self, e: ISet<OriginId>)
        requires self.extends(e), forall |x: OriginId| #[trigger] e.contains(x) ==> self.needed(x), ensures self.least(e),
    {
        assert forall |x: OriginId| #[trigger] e.contains(x) <==> self.needed(x) by { if self.needed(x) { assert(self.extends(e)); } };
        if closed(self.e0, self.adj) {
            assert(closed(e, self.adj));
            assert forall |m: ISet<OriginId>| self.e0 <= m && self.r <= m && #[trigger] closed(m, self.adj) implies e <= m by { assert(self.extends(m)); };
        }
    }
}

pub(super) open spec fn valid_slots(d: Dag, slots: Seq<Members>) -> bool { slots.all(|m: Members| d.valid_member(m)) }
pub(super) open spec fn close_pre<T: ExposeModel>(t: &T, root: Members) -> bool {
    let d = dag(t); d.valid() && d.valid_member(root) && (forall |x: OriginId| valid_slots(d, #[trigger] t.slot_origins(x))) && d.marks_valid(t.marks(), t.exposed())
}
pub(super) open spec fn close_post<T: ExposeModel>(a: &T, b: &T, root: Members, v0: Visits, v1: Visits) -> bool {
    marks_ok(a, b, b.exposed(), v0, v1) && closure(a, root).least(b.exposed())
}
spec fn close_state<T: ExposeModel>(a: &T, b: &T, root: Members, active: Option<OriginId>, ps: Seq<OriginSetId>, po: Seq<OriginId>, out: Seq<Members>, v0: Visits, v1: Visits) -> bool {
    let d = dag(b); let c = closure(a, root); let cov = b.exposed() + po.to_iset(); let pout = d.slots_members(out);
    marks_ok(a, b, cov, v0, v1) && ps.len() == 0 && a.exposed() <= b.exposed() && c.r <= cov && c.all_needed(b.exposed(), po)
        && (forall |x: OriginId, y: OriginId| #[trigger] b.exposed().contains(x) && !a.exposed().contains(x) && active != Some(x) && #[trigger] (c.adj)(x).contains(y) ==> cov.contains(y))
        && match active {
            None => out.len() == 0,
            Some(id) => b.exposed().contains(id) && !a.exposed().contains(id) && (c.adj)(id) <= cov + pout && valid_slots(d, out) && pout <= (c.adj)(id),
        }
}
proof fn begin_drain<T: ExposeModel>(a: &T, b: &T, root: Members, id: OriginId, before: ISet<OriginId>, po: Seq<OriginId>, out: Seq<Members>)
    requires same_graph(a, b), close_pre(a, root), !before.contains(id), b.exposed() == before.insert(id), a.exposed() <= before, out == a.slot_origins(id),
    ensures remaining_objects(b.exposed()) < remaining_objects(before), b.exposed() + po.to_iset() =~= before + po.push(id).to_iset(),
        valid_slots(dag(b), out), dag(b).slots_members(out) =~= target_adj(a)(id),
{
    reveal(remaining_objects);
    let bset = Set::<int>::range(0, u32::MAX as int + 1).filter(|i: int| !before.contains(OriginId(i as u32)));
    let aset = Set::<int>::range(0, u32::MAX as int + 1).filter(|i: int| !b.exposed().contains(OriginId(i as u32)));
    assert(bset.contains(id.0 as int) && aset =~= bset.remove(id.0 as int) && valid_slots(dag(a), a.slot_origins(id)));
}
proof fn step_drain<T: ExposeModel>(a: &T, b: &T, root: Members, active: OriginId, next: Members, bo: Seq<OriginId>, ao: Seq<OriginId>, rest: Seq<Members>)
    requires same_graph(a, b), !a.exposed().contains(active), closure(a, root).needed(active), closure(a, root).all_needed(b.exposed(), bo),
        dag(b).slots_members(rest.push(next)) <= target_adj(a)(active), target_adj(a)(active) <= b.exposed() + bo.to_iset() + dag(b).slots_members(rest.push(next)),
        bo.to_iset() <= ao.to_iset(), ao.to_iset() <= bo.to_iset() + dag(b).members(next), dag(b).members(next) <= b.exposed() + ao.to_iset(),
    ensures dag(b).slots_members(rest) <= target_adj(a)(active), target_adj(a)(active) <= b.exposed() + ao.to_iset() + dag(b).slots_members(rest),
        closure(a, root).all_needed(b.exposed(), ao),
{
    let d = dag(b); let c = closure(a, root);
    assert(rest.push(next).drop_last() =~= rest && rest.push(next).last() == next);
    assert forall |x: OriginId| #![trigger b.exposed().contains(x)] #![trigger ao.to_iset().contains(x)] (b.exposed() + ao.to_iset()).contains(x) implies c.needed(x) by {
        if !b.exposed().contains(x) && !bo.to_iset().contains(x) {
            assert(d.members(next).contains(x) && (c.adj)(active).contains(x));
            assert forall |m: ISet<OriginId>| #[trigger] c.extends(m) implies m.contains(x) by { assert(m.contains(active)); };
        }
    };
}

pub(super) open spec fn write_pre<T: ExposeModel>(t: &T, base: OriginId, written: Members) -> bool {
    let adj = target_adj(t); let added = dag(t).members(written);
    close_pre(t, written) && added <= adj(base) && forall |x: OriginId, y: OriginId|
        #[trigger] t.exposed().contains(x) && #[trigger] adj(x).contains(y) ==> t.exposed().contains(y) || (x == base && added.contains(y))
}
pub(super) open spec fn write_post<T: ExposeModel>(a: &T, b: &T, base: OriginId, written: Members, v0: Visits, v1: Visits) -> bool {
    let adj = target_adj(a);
    marks_ok(a, b, b.exposed(), v0, v1) && a.exposed() <= b.exposed() && closed(b.exposed(), adj)
        && forall |m: ISet<OriginId>| a.exposed() <= m && #[trigger] closed(m, adj) ==> b.exposed() <= m
}
proof fn finish_exposed_write<T: ExposeModel>(a: &T, b: &T, base: OriginId, written: Members)
    requires write_pre(a, base, written), a.exposed().contains(base), same_graph(a, b), closure(a, written).least(b.exposed()),
    ensures a.exposed() <= b.exposed(), closed(b.exposed(), target_adj(a)),
        forall |m: ISet<OriginId>| a.exposed() <= m && #[trigger] closed(m, target_adj(a)) ==> b.exposed() <= m,
{
    let c = closure(a, written);
    assert(closed(b.exposed(), c.adj));
    assert forall |m: ISet<OriginId>| c.e0 <= m && #[trigger] closed(m, c.adj) implies b.exposed() <= m by { assert(m.contains(base) && c.r <= m && c.extends(m)); };
}
}
