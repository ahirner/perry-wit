use super::{Layout, order, placed};
use crate::allocation::Allocation;
use crate::data::{Def, Hir, HirOp, Mir, MirOp, Slot, Sort};
use crate::declaration::{distinct, keys, permutation, ranks};
use crate::env::resolve;
use crate::records::shapes;
use crate::source::{self, fields};
use crate::target;
use crate::trace::{evaluate, preservation, signature, Event};
use crate::validator::{agrees, refines};
use vstd::prelude::*;

verus! {

// Each source binding and each pending initializer has a live SSA operand.
// The source and target can have different numbers of intermediate results.
struct Operands {
    locals: Seq<usize>,
    stack: Seq<usize>,
}

spec fn linked(h: source::Frame, t: target::Frame, input: Seq<bool>, i: usize, id: usize) -> bool {
    let a = evaluate(h.code, input);
    let b = evaluate(t.code, input);
    &&& i < a.len()
    &&& resolve(t.live, id) matches Some(j) && j < b.len() && a[i as int] == b[j as int]
}

spec fn binding(scope: Seq<(usize, usize)>, name: usize) -> int {
    choose|i: int| 0 <= i < scope.len() && #[trigger] scope[i].0 == name && resolve(scope, name) == Some(scope[i].1)
}

proof fn bound(scope: Seq<(usize, usize)>, name: usize)
    requires resolve(scope, name) is Some
    ensures ({
        let i = binding(scope, name);
        &&& 0 <= i < scope.len()
        &&& scope[i].0 == name
        &&& resolve(scope, name) == Some(scope[i].1)
    })
    decreases scope.len()
{
    if scope.last().0 == name {
        assert(scope[scope.len() - 1] == scope.last());
    } else {
        bound(scope.drop_last(), name);
        let i = binding(scope.drop_last(), name);
        assert(scope[i] == scope.drop_last()[i]);
    }
}

spec fn fresh(h: source::Frame, t: target::Frame, d: Def) -> bool {
    &&& !t.defined.contains(d.id)
    &&& resolve(t.live, d.id) is None
    &&& h.code.len() < usize::MAX
    &&& t.code.len() < usize::MAX
}

// A successful admission supplies the next HIR step and its type even when
// the initializer is nested inside a pending outer allocation.
spec fn prefix(h: Hir, n: int) -> Option<source::Frame> {
    source::run(h.params@, h.body@.take(n))
}

proof fn admitted(h: Hir, n: int)
    requires source::supported(h), 0 <= n <= h.body.len()
    ensures
        prefix(h, n) matches Some(s) && {
            &&& signature(s.code, h.params.len()) is Some
            &&& n < h.body.len() ==> s.step(h.body@[n]) == prefix(h, n + 1)
        },
        n < h.body.len() ==> (prefix(h, n + 1) matches Some(next)
            && signature(next.code, h.params.len()) is Some),
    decreases h.body.len() - n
{
    if n == h.body.len() {
        assert(h.body@.take(n) =~= h.body@);
    } else {
        admitted(h, n + 1);
        assert(h.body@.take(n + 1).drop_last() =~= h.body@.take(n));
        assert(h.body@.take(n + 1).last() == h.body@[n]);
        if let (Some(s), Some(next)) = (prefix(h, n), prefix(h, n + 1)) {
            if s.code != next.code {
                assert(next.code.drop_last() =~= s.code);
            }
        }
    }
}

spec fn arguments(m: Mir, n: int) -> Operands {
    Operands {
        locals: Seq::new(n as nat, |i: int| m.args@[i].id),
        stack: Seq::empty(),
    }
}

proof fn parameters(params: Seq<Def>, m: Mir, input: Seq<bool>, n: int)
    requires
        params.len() == m.args.len() == m.inputs.len() == input.len(),
        0 <= n <= params.len(),
        source::parameters(params.take(n)) is Some,
        forall|i: int| 0 <= i < params.len() ==> {
            &&& m.inputs@[i] == Sort::Bit
            &&& #[trigger] m.args@[i].ty == Sort::Bit
            &&& forall|j: int| 0 <= j < i ==> #[trigger] m.args@[j].id != m.args@[i].id
        },
    ensures
        match (source::parameters(params.take(n)), target::entry(m, n)) {
            (Some(h), Some(t)) => {
                &&& arguments(m, n).aligned(h, t, input)
                &&& h.code.len() == n == t.code.len()
                &&& t.defined == arguments(m, n).locals
                &&& h.stack.len() == 0
            },
            _ => false,
        },
    decreases n
{
    if n > 0 {
        assert(params.take(n).drop_last() =~= params.take(n - 1));
        parameters(params, m, input, n - 1);
        let id = m.args@[n - 1].id;
        let old = arguments(m, n - 1);
        if let (Some(a), Some(b)) = (source::parameters(params.take(n - 1)), target::entry(m, n - 1)) {
            assert(!b.defined.contains(id)) by {
                if b.defined.contains(id) {
                    let i = b.defined.index_of(id);
                    assert(m.args@[i].id == id);
                }
            }
            if let (Some(h), Some(t)) = (source::parameters(params.take(n)), target::entry(m, n)) {
                let args = arguments(m, n);
                assert(args.locals =~= old.locals.push(id));
                assert(h.code.drop_last() =~= a.code);
                assert(t.code.drop_last() =~= b.code);
                assert(t.code.last() == Event::Argument((n - 1) as usize));
                assert(t.live.drop_last() =~= b.live);
                assert forall|i: int| 0 <= i < n implies
                    linked(h, t, input, h.scope[i].1, #[trigger] args.locals[i]) by {
                    if i < n - 1 {
                        assert(args.locals[i] != id);
                        assert(linked(a, b, input, a.scope[i].1, old.locals[i]));
                        assert(resolve(t.live, args.locals[i]) == resolve(b.live, old.locals[i]));
                    }
                }
            }
        }
    } else {
        assert(arguments(m, 0).locals =~= Seq::<usize>::empty());
    }
}

impl Operands {
    spec fn aligned(self, h: source::Frame, t: target::Frame, input: Seq<bool>) -> bool {
        &&& t.pc is Running
        &&& signature(t.code, input.len() as usize) is Some
        &&& h.code.len() == evaluate(h.code, input).len()
        &&& t.code.len() == evaluate(t.code, input).len() == t.types.len()
        &&& self.stack.len() == h.stack.len()
        &&& self.locals.len() == h.scope.len()
        &&& forall|i: int| 0 <= i < self.stack.len() ==>
            linked(h, t, input, h.stack[i], #[trigger] self.stack[i])
        &&& forall|i: int| 0 <= i < self.locals.len() ==>
            linked(h, t, input, h.scope[i].1, #[trigger] self.locals[i])
    }

    spec fn after(self, h: Option<source::Frame>, t: Option<target::Frame>, input: Seq<bool>) -> bool {
        match (h, t) {
            (Some(a), Some(b)) => self.aligned(a, b, input),
            _ => false,
        }
    }

    spec fn push(self, count: int, id: usize) -> Self {
        Self { stack: self.stack.take(self.stack.len() - count).push(id), ..self }
    }

    proof fn emit(
        self, h: source::Frame, t: target::Frame, input: Seq<bool>,
        count: int, d: Def, a: Event, b: Event,
    )
        requires
            self.aligned(h, t, input), fresh(h, t, d), !(d.ty is Unsupported),
            0 <= count <= self.stack.len(),
            b.infer(shapes(evaluate(t.code, input)), input.len() as usize) is Some,
            a.eval(evaluate(h.code, input), input) == b.eval(evaluate(t.code, input), input),
        ensures self.push(count, d.id).after(h.emit(count, a), t.define(d, b), input)
    {
        preservation(t.code, input, input.len() as usize);
        assert(h.code.push(a).drop_last() =~= h.code);
        assert(t.code.push(b).drop_last() =~= t.code);
        if let (Some(x), Some(y)) = (h.emit(count, a), t.define(d, b)) {
            assert(y.live.drop_last() =~= t.live);
            assert forall|i: usize, id: usize| #[trigger] linked(h, t, input, i, id) implies
                linked(x, y, input, i, id) by {
                assert(id != d.id);
                assert(resolve(y.live, id) == resolve(t.live, id));
            }
            assert(linked(x, y, input, h.code.len() as usize, d.id));
            let out = self.push(count, d.id);
            assert forall|i: int| 0 <= i < out.stack.len() implies
                linked(x, y, input, x.stack[i], #[trigger] out.stack[i]) by {
                if i < self.stack.len() - count {
                    assert(out.stack[i] == self.stack[i]);
                }
            }
        }
    }

    proof fn literal(
        self, h: source::Frame, t: target::Frame, input: Seq<bool>, m: Mir, d: Def, b: bool,
    )
        requires self.aligned(h, t, input), fresh(h, t, d), d.ty == Sort::Bit
        ensures self.push(0, d.id).after(
            h.step(HirOp::Literal(b)), t.step(m, MirOp::Constant(d, b)), input)
    {
        self.emit(h, t, input, 0, d, Event::Literal(b), Event::Literal(b));
    }

    proof fn bind(
        self, h: source::Frame, t: target::Frame, input: Seq<bool>, program: Hir, pc: int, name: usize,
    )
        requires
            self.aligned(h, t, input), source::supported(program), 0 <= pc < program.body.len(),
            prefix(program, pc) == Some(h), program.body@[pc] == HirOp::Bind(name),
        ensures
            (Self { locals: self.locals.push(self.stack.last()), stack: self.stack.drop_last() })
                .after(prefix(program, pc + 1), Some(t), input)
    {
        admitted(program, pc);
        assert(self.stack.last() == self.stack[self.stack.len() - 1]);
        assert(h.stack.last() == h.stack[h.stack.len() - 1]);
    }

    proof fn read(
        self, h: source::Frame, t: target::Frame, input: Seq<bool>, program: Hir, pc: int, name: usize,
    )
        requires
            self.aligned(h, t, input), source::supported(program), 0 <= pc < program.body.len(),
            prefix(program, pc) == Some(h), program.body@[pc] == HirOp::Use(name),
        ensures ({
            let i = binding(h.scope, name);
            &&& 0 <= i < self.locals.len()
            &&& h.scope[i].0 == name
            &&& self.push(0, self.locals[i]).after(prefix(program, pc + 1), Some(t), input)
        })
    {
        admitted(program, pc);
        bound(h.scope, name);
        assert(self.stack.take(self.stack.len() as int) =~= self.stack);
    }

    proof fn project(
        self, h: source::Frame, t: target::Frame, input: Seq<bool>, program: Hir, pc: int,
        m: Mir, d: Def, key: usize, layout: usize,
    )
        requires
            self.aligned(h, t, input), fresh(h, t, d), !(d.ty is Unsupported),
            source::supported(program), input.len() == program.params.len(), 0 <= pc < program.body.len(),
            prefix(program, pc) == Some(h), program.body@[pc] == HirOp::Get(key),
            layout < m.layouts.len(),
            resolve(t.live, self.stack.last()) matches Some(i) && t.has(i, Sort::Record(layout)),
            crate::layout::member(m.layouts@[layout as int]@, key) == Some(d.ty),
        ensures self.push(1, d.id).after(prefix(program, pc + 1),
            t.step(m, MirOp::FieldGet(d, self.stack.last(), key)), input)
    {
        admitted(program, pc);
        assert(self.stack.last() == self.stack[self.stack.len() - 1]);
        let code = h.code.push(Event::Project(h.stack.last(), key));
        assert(code.drop_last() =~= h.code);
        assert(code.last() == Event::Project(h.stack.last(), key));
        preservation(h.code, input, input.len() as usize);
        if let Some(i) = resolve(t.live, self.stack.last()) {
            self.emit(h, t, input, 1, d, Event::Project(h.stack.last(), key), Event::Project(i, key));
        }
    }

    proof fn record(
        self, h: source::Frame, t: target::Frame, input: Seq<bool>, m: Mir,
        program: Hir, pc: int, names: Vec<usize>, d: Def, index: usize,
        row: Allocation, enumeration: Vec<usize>,
    )
        requires
            self.aligned(h, t, input), fresh(h, t, d),
            source::supported(program), 0 <= pc < program.body.len(),
            prefix(program, pc) == Some(h), program.body@[pc] == HirOp::Object(names),
            names.len() <= u32::MAX,
            d.ty == Sort::Record(index), index < m.layouts.len(),
            enumeration@ == order(row),
            {
                let layout = m.layouts@[index as int]@;
                let operands = self.stack.skip(self.stack.len() - names.len());
                &&& keys(layout).to_multiset() == names@.to_multiset()
                &&& placed(row, operands, ranks(names@, layout))
                &&& forall|s: int| 0 <= s < layout.len() ==> {
                    let r = names@.index_of(#[trigger] layout[s].name);
                    resolve(t.live, operands[r]) matches Some(i) && t.has(i, layout[s].ty)
                }
            },
        ensures self.push(names.len() as int, d.id).after(
            prefix(program, pc + 1),
            t.step(m, MirOp::Alloc(d, row.values, enumeration)), input)
    {
        admitted(program, pc);
        let base = h.stack.len() - names.len();
        let layout = m.layouts@[index as int]@;
        let operands = self.stack.skip(base);
        let plan = Layout {
            fields: layout, operands, scope: t.live, types: t.types, ranks: ranks(names@, layout),
        };
        distinct(names@, h.stack, base);
        permutation(names@, layout);
        assert forall|s: int| 0 <= s < layout.len() implies {
            let r = #[trigger] plan.ranks[s] as int;
            &&& r == names@.index_of(layout[s].name)
            &&& linked(h, t, input, h.stack[base + r], operands[r])
            &&& resolve(t.live, operands[r]) matches Some(v) && t.has(v, layout[s].ty)
            &&& forall|j: int| s < j < layout.len() ==> #[trigger] layout[j].name != layout[s].name
        } by {
            let r = plan.ranks[s] as int;
            assert(names@.contains(layout[s].name));
            assert(operands[r] == self.stack[base + r]);
            assert forall|j: int| s < j < layout.len() implies #[trigger] layout[j].name != layout[s].name by {
                assert(keys(layout)[j] != keys(layout)[s]);
            }
        }
        plan.preserves_record(row, names@, h.stack, base, evaluate(h.code, input), evaluate(t.code, input));
        if let (Some(a), Some(b)) = (fields(names@, h.stack, base), plan.build(row, 0)) {
            self.emit(h, t, input, names.len() as int, d, Event::Allocate(a), Event::Allocate(b));
        }
    }

    // A straight-line return consumes the one remaining source result.
    proof fn returns(self, h: Hir, m: Mir, id: usize)
        requires
            source::supported(h), h.symbol == m.symbol, h.params.len() == m.inputs.len(),
            m.body.len() > 0, m.body@.last() == MirOp::Return(id),
            self.stack == seq![id],
            target::run(m, m.body.len() - 1) matches Some(b) && {
                &&& b.forks.len() == 0
                &&& resolve(b.live, id) matches Some(i) && b.has(i, m.output)
            },
            forall|input: Seq<bool>| input.len() == h.params.len() ==>
                #[trigger] self.after(source::interpret(h), target::run(m, m.body.len() - 1), input),
        ensures refines(h, m)
    {
        let start = target::run(m, m.body.len() - 1);
        let input = Seq::new(h.params.len() as nat, |_: int| false);
        assert(self.after(source::interpret(h), start, input));
        assert(m.body@[m.body.len() - 1] == MirOp::Return(id));
        if let (Some(a), Some(b)) = (source::interpret(h), start) {
            if let Some(i) = resolve(b.live, id) {
                assert(target::interpret(m) == b.finish(i, m.output));
                assert forall|bits: Seq<bool>| bits.len() == h.params.len() implies
                    #[trigger] agrees(h, m, bits) by {
                    assert(self.after(source::interpret(h), start, bits));
                    assert(linked(a, b, bits, a.stack[0], self.stack[0]));
                }
            }
        }
    }
}

// Both production placement paths feed a complete immutable record return.
#[verifier::spinoff_prover]
fn return_record() -> (pair: Option<(Hir, Mir)>)
    ensures pair matches Some((h, m)) && refines(h, m)
{
    let row = super::reversed_fields()?;
    let ghost allocation = row;
    let names = vec![2usize, 1usize];
    let ghost keys_in_source = names;
    let h = Hir {
        symbol: 1,
        params: vec![Def { id: 11, ty: Sort::Bit }, Def { id: 12, ty: Sort::Bit }],
        body: vec![HirOp::Use(12), HirOp::Use(11), HirOp::Object(names)],
    };
    let d = Def { id: 23, ty: Sort::Record(0) };
    let order = vec![*row.order.get(0)? as usize, *row.order.get(1)? as usize];
    let ghost enumeration = order;
    let m = Mir {
        symbol: 1, entry: 0,
        inputs: vec![Sort::Bit, Sort::Bit], output: d.ty,
        args: vec![Def { id: 21, ty: Sort::Bit }, Def { id: 22, ty: Sort::Bit }],
        layouts: vec![vec![Slot { name: 1, ty: Sort::Bit }, Slot { name: 2, ty: Sort::Bit }]],
        body: vec![MirOp::Alloc(d, row.values, order), MirOp::Return(d.id)],
    };
    proof {
        reveal_with_fuel(source::parameters, 3);
        reveal_with_fuel(source::run, 4);
        reveal_with_fuel(target::entry, 3);
        reveal_with_fuel(target::run, 3);
        reveal_with_fuel(resolve, 3);
        reveal_with_fuel(fields, 3);
        let layout = m.layouts@[0]@;
        let (left, right) = (seq![1usize], seq![2usize]);
        assert(keys(layout) =~= left + right);
        assert(keys_in_source@ =~= right + left);
        vstd::seq_lib::lemma_seq_union_to_multiset_commutative(left, right);
        assert(enumeration@ =~= super::order(allocation));
        assert(source::supported(h)) by {
            reveal_with_fuel(signature, 4);
            reveal_with_fuel(crate::records::Row::infer, 3);
        }
        assert(h.params@.take(2) =~= h.params@);
        let args = arguments(m, 2);
        let both = args.push(0, 22).push(0, 21);
        let result = both.push(2, 23);
        assert(result.stack =~= seq![23usize]);
        assert(both.stack.skip(0) =~= seq![22usize, 21usize]);
        assert(ranks(keys_in_source@, layout) =~= seq![1usize, 0usize]);

        assert(h.body@.take(3) =~= h.body@);
        let p = h.params@;
        let one = source::run(p, h.body@.take(1));
        let two = source::run(p, h.body@.take(2));
        if let (Some(a), Some(b), Some(first), Some(second)) =
            (source::parameters(p), target::entry(m, 2), one, two)
        {
            assert forall|input: Seq<bool>| input.len() == 2 implies
                #[trigger] result.after(source::interpret(h), target::run(m, 1), input) by {
                parameters(p, m, input, 2);
                args.read(a, b, input, h, 0, 12);
                assert(binding(a.scope, 12) == 1);
                args.push(0, 22).read(first, b, input, h, 1, 11);
                assert(binding(first.scope, 11) == 0);
                both.record(second, b, input, m, h, 2, keys_in_source, d, 0, allocation, enumeration);
            }
            assert(result.after(source::interpret(h), target::run(m, 1), seq![false, false]));
            result.returns(h, m, 23);
        }
    }
    Some((h, m))
}
}
