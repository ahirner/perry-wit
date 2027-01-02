use crate::allocation::{Allocation, Destination, Fields, Operand};
use crate::correspondence::{initializer, operand};
use crate::data::{Slot, Sort};
use crate::env::resolve;
use crate::layout::{rank, slots};
use crate::records::{Data, Field, Row};
use crate::source::fields;
use crate::structure::Value;
use vstd::prelude::*;

#[path = "rows.rs"]
mod rows;

verus! {

// The two directions are independent: arguments follow physical slots, while
// property enumeration follows the source's first insertion of each name.
spec fn placed(row: Allocation, inputs: Seq<usize>, ranks: Seq<usize>) -> bool {
    &&& row.order@.len() == inputs.len()
    &&& row.values@.len() == ranks.len()
    &&& forall|s: int| 0 <= s < ranks.len() ==> {
        &&& #[trigger] ranks[s] < inputs.len()
        &&& row.values@[s] == inputs[ranks[s] as int]
        &&& row.order@[ranks[s] as int] == s
    }
}

fn start(width: usize) -> (row: Allocation)
    ensures forall|inputs: Seq<usize>| inputs.len() == width ==> #[trigger] placed(row, inputs, Seq::empty())
{
    Allocation::new(width)
}

fn extend(
    row: &mut Allocation, rank: usize, value: usize,
    Ghost(inputs): Ghost<Seq<usize>>, Ghost(ranks): Ghost<Seq<usize>>,
) -> (out: Option<()>)
    requires
        placed(*old(row), inputs, ranks),
        ranks.len() <= u32::MAX,
        rank < inputs.len(),
        !ranks.contains(rank),
        value == inputs[rank as int],
    ensures
        out is Some,
        placed(*final(row), inputs, ranks.push(rank)),
{
    let out = row.push(rank, value);
    proof {
        assert forall|s: int| 0 <= s < ranks.len() implies
            row.order@[#[trigger] ranks[s] as int] == s by {
            assert(ranks[s] != rank);
        }
    }
    out
}

// With a known layout the frontend reserves destinations first, then evaluates
// the initializers in order. The fragment supplies every field exactly once.
spec fn staged(
    fields: Fields, order: Seq<u32>, inputs: Seq<usize>, ranks: Seq<usize>, written: int,
) -> bool {
    &&& 0 <= written <= order.len() <= fields.len() == inputs.len() == ranks.len() <= u32::MAX
    &&& ranks.no_duplicates()
    &&& forall|s: int| 0 <= s < ranks.len() ==> {
        let r = #[trigger] ranks[s] as int;
        &&& r < fields.len()
        &&& r < order.len() ==> order[r] == s
        &&& fields[s].1 == if r < written { Operand::Written(inputs[r]) }
            else if r < order.len() { Operand::Pending }
            else { Operand::Omitted }
    }
}

proof fn empty(fields: Fields, inputs: Seq<usize>, ranks: Seq<usize>)
    requires
        fields.len() == inputs.len() == ranks.len() <= u32::MAX,
        ranks.no_duplicates(),
        forall|s: int| 0 <= s < ranks.len() ==>
            #[trigger] ranks[s] < fields.len() && fields[s].1 is Omitted,
    ensures staged(fields, Seq::empty(), inputs, ranks, 0)
{}

fn reserve_next(
    fields: &mut [(Sort, Operand)], order: &mut Vec<u32>, index: usize,
    Ghost(inputs): Ghost<Seq<usize>>, Ghost(ranks): Ghost<Seq<usize>>,
) -> (out: Option<Destination>)
    requires
        staged(old(fields)@, old(order)@, inputs, ranks, 0),
        index < ranks.len(),
        ranks[index as int] == old(order)@.len(),
    ensures
        out matches Some(d) && d.position() == index && d.expected() == old(fields)@[index as int].0,
        final(order)@.len() == old(order)@.len() + 1,
        staged(final(fields)@, final(order)@, inputs, ranks, 0),
{
    let out = Destination::reserve(fields, order, index);
    proof {
        assert forall|s: int| 0 <= s < ranks.len() && s != index implies
            #[trigger] ranks[s] != old(order)@.len() by {
            assert(ranks[s] != ranks[index as int]);
        }
    }
    out
}

fn write_next(
    fields: &mut [(Sort, Operand)], destination: Destination, value: usize,
    Ghost(order): Ghost<Seq<u32>>, Ghost(inputs): Ghost<Seq<usize>>,
    Ghost(ranks): Ghost<Seq<usize>>, Ghost(written): Ghost<int>,
) -> (out: Option<()>)
    requires
        staged(old(fields)@, order, inputs, ranks, written),
        written < order.len() == ranks.len(),
        0 <= destination.position() < ranks.len(),
        ranks[destination.position()] == written,
        value == inputs[written],
    ensures
        out is Some,
        staged(final(fields)@, order, inputs, ranks, written + 1),
{
    proof {
        assert forall|s: int| 0 <= s < ranks.len() && s != destination.position() implies
            #[trigger] ranks[s] != written by {
            assert(ranks[s] != ranks[destination.position()]);
        }
    }
    destination.write(fields, value)
}

proof fn finish(fields: Fields, row: Allocation, inputs: Seq<usize>, ranks: Seq<usize>)
    requires
        staged(fields, row.order@, inputs, ranks, inputs.len() as int),
        row.values@.len() == fields.len(),
        forall|s: int| 0 <= s < fields.len() ==> #[trigger] fields[s].1 == Operand::Written(row.values@[s]),
    ensures placed(row, inputs, ranks)
{}

// The order attribute widens u32 slots to the validator's ordinal type.
spec fn order(row: Allocation) -> Seq<usize> {
    row.order@.map_values(|s: u32| s as usize)
}

proof fn inverse(row: Allocation, inputs: Seq<usize>, ranks: Seq<usize>, s: int, n: int)
    requires
        placed(row, inputs, ranks),
        0 <= s < ranks.len(),
        forall|i: int| 0 <= i < inputs.len() ==> #[trigger] ranks.contains(i as usize),
        ranks[s] < n <= inputs.len() <= usize::MAX,
    ensures rank(order(row).take(n), s as usize) == Some(ranks[s]),
    decreases n
{
    let xs = order(row).take(n);
    let i = (n - 1) as usize;
    assert(xs.last() == row.order@[i as int]);
    if ranks[s] != i {
        assert(ranks.contains(i));
        let j = ranks.index_of(i);
        assert(row.order@[i as int] == j);
        assert(xs.drop_last() =~= order(row).take(n - 1));
        inverse(row, inputs, ranks, s, n - 1);
    }
}

// Both orders are arbitrary. Each typed operand already names a live SSA value.
struct Layout {
    fields: Seq<Slot>,
    ranks: Seq<usize>,
    operands: Seq<usize>,
    scope: Seq<(usize, usize)>,
    types: Seq<Sort>,
}

impl Layout {
    spec fn ready(self, row: Allocation) -> bool {
        &&& placed(row, self.operands, self.ranks)
        &&& self.fields.len() == self.ranks.len() == self.operands.len() <= u32::MAX
        &&& forall|i: int| 0 <= i < self.operands.len() ==> #[trigger] self.ranks.contains(i as usize)
        &&& forall|i: int| 0 <= i < self.fields.len() ==> {
            &&& forall|j: int| i < j < self.fields.len() ==> #[trigger] self.fields[j].name != self.fields[i].name
            &&& match resolve(self.scope, self.operands[#[trigger] self.ranks[i] as int]) {
                Some(v) => v < self.types.len() && self.types[v as int] == self.fields[i].ty,
                None => false,
            }
        }
    }

    spec fn build(self, row: Allocation, s: int) -> Option<Row> {
        slots(self.scope, self.types, self.fields, row.values@, order(row), s)
    }

    spec fn absent(self, s: int, key: usize) -> bool {
        forall|j: int| s <= j < self.fields.len() ==> #[trigger] self.fields[j].name != key
    }

    proof fn succeeds(self, row: Allocation, s: int, env: Seq<Data>)
        requires self.ready(row), 0 <= s <= self.fields.len()
        ensures
            self.build(row, s) matches Some(r) && {
                &&& r.ordered(-1)
                &&& forall|k: usize| #[trigger] self.absent(s, k) ==>
                    r.make(env).lookup(k as nat) == Value::<_>::End
            },
        decreases self.fields.len() - s
    {
        if s < self.fields.len() {
            self.succeeds(row, s + 1, env);
            let pos = self.ranks[s];
            inverse(row, self.operands, self.ranks, s, self.operands.len() as int);
            assert(order(row).take(self.operands.len() as int) =~= order(row));
            assert(row.values@[s] == self.operands[pos as int]);
            if let (Some(tail), Some(value)) = (self.build(row, s + 1), resolve(self.scope, row.values@[s])) {
                let f = Field { name: self.fields[s].name, value, rank: pos };
                assert(self.absent(s + 1, f.name));
                tail.fresh(f, env);
                tail.inserted(-1, f, f.name, env);
                if let Some(result) = tail.insert(f) {
                    assert forall|k: usize| #[trigger] self.absent(s, k) implies
                        result.make(env).lookup(k as nat) == Value::<_>::End by {
                        assert(self.absent(s + 1, k));
                        tail.inserted(-1, f, k, env);
                    }
                }
            }
        }
    }

    // The induction hypothesis for an initializer is pointwise value equality
    // between its HIR result and its live SSA operand, at the same input.
    proof fn preserves_record(
        self, row: Allocation, names: Seq<usize>, stack: Seq<usize>,
        source: Seq<Data>, target: Seq<Data>,
    )
        requires
            self.ready(row),
            names.len() == stack.len() == self.fields.len(),
            fields(names, stack, 0) is Some,
            forall|i: int| 0 <= i < self.fields.len() ==> {
                let r = #[trigger] self.ranks[i] as int;
                &&& self.fields[i].name == names[r]
                &&& stack[r] < source.len()
                &&& match resolve(self.scope, self.operands[r]) {
                    Some(v) => v < target.len() && target[v as int] == source[stack[r] as int],
                    None => false,
                }
            },
        ensures
            self.build(row, 0) is Some,
            match (fields(names, stack, 0), self.build(row, 0)) {
                (Some(a), Some(b)) => a.make(source) == b.make(target),
                _ => false,
            },
    {
        self.succeeds(row, 0, target);
        initializer(names, stack, 0, 0, source);
        if let (Some(a), Some(b)) = (fields(names, stack, 0), self.build(row, 0)) {
            assert forall|k: usize| #[trigger] a.make(source).lookup(k as nat)
                == b.make(target).lookup(k as nat) by {
                if names.contains(k) {
                    let r = names.index_of(k);
                    assert(self.ranks.contains(r as usize));
                    let s = self.ranks.index_of(r as usize);
                    initializer(names, stack, 0, r, source);
                    inverse(row, self.operands, self.ranks, s, self.operands.len() as int);
                    assert(order(row).take(self.operands.len() as int) =~= order(row));
                    operand(self.scope, self.types, self.fields, row.values@, order(row), 0, s as usize, target);
                } else {
                    rows::missing(names, stack, source, k);
                    assert(self.absent(0, k)) by {
                        assert forall|s: int| 0 <= s < self.fields.len() implies #[trigger] self.fields[s].name != k by {
                            assert(names[self.ranks[s] as int] != k);
                        }
                    }
                }
            }
            a.extensional(b, -1, source, target);
        }
    }
}

// Both placement paths reach the validator's { right: b, left: a } example.
fn reversed_fields(Ghost(env): Ghost<Seq<Data>>) -> (out: Option<Allocation>)
    requires env.len() == 2
    ensures out matches Some(row) &&
        row.values@ == seq![21usize, 22usize] && row.order@ == seq![1u32, 0u32],
{
    let ghost inputs = seq![22usize, 21usize];
    let ghost ranks = seq![1usize, 0usize];
    let ghost prefix = seq![1usize];
    let mut row = start(2);
    extend(&mut row, 1, 21, Ghost(inputs), Ghost(Seq::empty()))?;
    extend(&mut row, 0, 22, Ghost(inputs), Ghost(prefix))?;

    let mut fields = [(Sort::Bit, Operand::Omitted), (Sort::Bit, Operand::Omitted)];
    let mut order = Vec::new();
    proof { empty(fields@, inputs, ranks); }
    let b = reserve_next(&mut fields, &mut order, 1, Ghost(inputs), Ghost(ranks))?;
    let a = reserve_next(&mut fields, &mut order, 0, Ghost(inputs), Ghost(ranks))?;
    write_next(&mut fields, b, 22, Ghost(order@), Ghost(inputs), Ghost(ranks), Ghost(0))?;
    write_next(&mut fields, a, 21, Ghost(order@), Ghost(inputs), Ghost(ranks), Ghost(1))?;

    proof {
        assert(ranks =~= prefix.push(0usize));
        assert(row.values@ =~= seq![21usize, 22usize]);
        assert(row.order@ =~= seq![1u32, 0u32]);
        assert(order@ =~= row.order@);
        finish(fields@, row, inputs, ranks);

        let layout = Layout {
            fields: seq![Slot { name: 1, ty: Sort::Bit }, Slot { name: 2, ty: Sort::Bit }],
            ranks, operands: inputs, scope: seq![(21usize, 0usize), (22usize, 1usize)],
            types: seq![Sort::Bit, Sort::Bit],
        };
        reveal_with_fuel(resolve, 3);
        reveal_with_fuel(crate::source::fields, 3);
        layout.preserves_record(row, seq![2usize, 1usize], seq![0usize, 1usize],
            seq![env[1], env[0]], env);
    }
    Some(row)
}
}
