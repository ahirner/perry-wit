//! Actual pre-specialization HIR and post-promotion MIR in a frontend test.
use indexmap::IndexSet;
use perry_input::Program;
use perry_input::wit::WorldTypes;
use pliron::{
    builtin::ops::{FuncOp, ModuleOp},
    context::Context,
    identifier::Identifier,
    op::Op,
    operation::verify_operation,
    opts::mem2reg::mem2reg,
    pass::AnalysisManager,
};
use std::{
    collections::HashMap,
    io::{BufRead, BufReader, Write},
    process::{Child, ChildStdout, Command, Stdio},
};

macro_rules! verus {
    ($($item:item)*) => { $(#[derive(Debug, PartialEq, Eq, Hash)] $item)* };
}

pub(super) use verus;

mod census;
#[allow(unreachable_pub)]
#[path = "../data.rs"]
mod data;
mod hir;
mod mir;
mod mutants;
#[path = "../../../tests/support/random_records.rs"]
mod random_records;
#[path = "../wire.rs"]
mod wire;

use crate::Declaration;
use data::{Def, Hir, HirOp, Mir, MirOp, Operator, Relation, Sort, Verdict};
use wire::{Query, Wire};

/// What a number of a captured program stands for. Both captures share the numbering.
#[derive(PartialEq, Eq, Hash, Debug)]
enum Name {
    Export(String),
    Function(u32),
    Operator(&'static str),
    Property(String),
    Text(String),
    Null,
    Undefined,
    /// An argument that the callee never reads.
    Unread,
}

type Names = IndexSet<Name>;

struct Validator {
    child: Child,
    replies: BufReader<ChildStdout>,
}

impl Validator {
    fn start() -> Self {
        let mut child = Command::new(std::env::var_os("PERRY_VALIDATOR").expect("validator path"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("start verified validator");
        let replies = BufReader::new(child.stdout.take().unwrap());
        Self { child, replies }
    }

    fn admits(&mut self, h: &Hir) -> bool {
        let mut words = Vec::new();
        Query::Admit.write(&mut words);
        h.write(&mut words);
        self.ask(&words)
    }

    fn judge(&mut self, h: &Hir, m: &Mir) -> Verdict {
        let mut words = Vec::new();
        Query::Validate.write(&mut words);
        h.write(&mut words);
        m.write(&mut words);
        self.ask(&words)
    }

    fn accepts(&mut self, h: &Hir, m: &Mir) -> bool {
        self.judge(h, m) != Verdict::Rejected
    }

    fn ask<R: Wire>(&mut self, words: &[usize]) -> R {
        let request = wire::line(words);
        writeln!(self.child.stdin.as_mut().unwrap(), "{request}").expect("send query");
        let mut reply = String::new();
        self.replies.read_line(&mut reply).unwrap();
        R::read(
            &mut reply
                .split_whitespace()
                .map(|n| n.parse().expect("integer")),
        )
    }

    fn finish(mut self) {
        assert!(self.child.wait().unwrap().success(), "validator failed");
    }
}

struct Compilation {
    h: Hir,
    names: Names,
    callees: hir::Callees,
    lowered: Lowered,
    function: FuncOp,
}

impl Compilation {
    fn extract(&mut self) -> Mir {
        mir::exported(
            &self.lowered,
            &self.callees,
            &self.function,
            &mut self.names,
        )
    }

    fn validate(&mut self, validator: &mut Validator, text: &str) -> Mir {
        let m = self.extract();
        let (h, names) = (&self.h, &self.names);
        assert!(
            validator.accepts(h, &m),
            "rejected {text}\n{h:?}\n{m:?}\n{names:?}"
        );
        m
    }
}

/// A module after slot promotion.
struct Lowered {
    ctx: Context,
    module: ModuleOp,
    declarations: HashMap<Identifier, Declaration>,
}

fn lower(program: Program<'_, '_>, types: &WorldTypes) -> Lowered {
    let Program {
        mut source,
        exports,
    } = program;
    let mut ctx = Context::new();
    let plan = crate::engine::specialize(&ctx, &mut source, exports, types).unwrap();
    let crate::LoweredProgram {
        module,
        declarations,
        ..
    } = crate::lower::program::build_module(&mut ctx, plan).unwrap();
    let root = module.get_operation();
    mem2reg(root, &mut ctx, &mut AnalysisManager::default()).unwrap();
    verify_operation(root, &ctx).unwrap();
    Lowered {
        ctx,
        module,
        declarations,
    }
}

/// Check every input on its own validator per thread.
fn distribute<T: Send + Sync, R: Send>(
    inputs: Vec<T>,
    check: impl Fn(&mut Validator, &T) -> R + Sync,
) -> Vec<R> {
    let threads = std::thread::available_parallelism().unwrap().get();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|first| {
                let (inputs, check) = (&inputs, &check);
                scope.spawn(move || {
                    let mut validator = Validator::start();
                    let results: Vec<_> = (inputs.iter().skip(first).step_by(threads))
                        .map(|input| check(&mut validator, input))
                        .collect();
                    validator.finish();
                    results
                })
            })
            .collect();
        (workers.into_iter())
            .flat_map(|worker| worker.join().unwrap())
            .collect()
    })
}

fn compile(validator: &mut Validator, text: &str) -> Compilation {
    let sources = Default::default();
    let types = Default::default();
    let program = perry_input::prepare(text, "fixture.ts", &sources, &types, None).unwrap();
    let mut names = Names::new();
    let callees = hir::callees(&program.source.bodies.functions);
    let h = hir::extract(&program, &callees, hir::exported(&program), &mut names);
    assert!(validator.admits(&h), "admission failed for {text}\n{h:?}");
    let lowered = lower(program, &types);
    let mut exports = pliron_control::functions(lowered.module.get_operation(), &lowered.ctx)
        .into_iter()
        .filter(|f| perry_mir::is_exported(&lowered.ctx, f));
    let function = exports.next().expect("exported MIR function");
    assert!(exports.next().is_none(), "multiple exported MIR functions");
    Compilation {
        h,
        names,
        callees,
        lowered,
        function,
    }
}

const SELECT: &str = "export function select(a: boolean, b: boolean) {
    const r = { right: b, left: a };
    return r.left;
}";

const CHOOSE: &str = "export function choose(a: boolean, b: boolean, c: boolean) {
    const r = c ? { right: { value: a }, left: b } : { right: { value: b }, left: false };
    return c ? r.left : r.right.value;
}";

const CALLS: &str = "let trace = 0;
function first(n: number): number { trace = trace * 3 + n; return trace; }
function second(n: number): number { trace = trace * 5 + n; return trace; }
export function calls(a: boolean, n: number) {
    const unused = first(n);
    const x = second(n);
    return a ? first(x) : n;
}";

fn bits(count: usize) -> Vec<Def> {
    let bit = |id| Def { id, ty: Sort::Bit };
    (0..count).map(bit).collect()
}

/// Every record holds the previous one twice, so each arm has `2^(depth + 1)` atoms.
fn doubled(depth: usize) -> Hir {
    let pair = |i| [HirOp::Use(i), HirOp::Use(i), HirOp::Object(vec![0, 1])];
    let records = (0..depth).flat_map(|i| pair(i).into_iter().chain([HirOp::Bind(i + 1)]));
    let arms = [HirOp::Use(0), HirOp::Then]
        .into_iter()
        .chain(pair(depth))
        .chain([HirOp::Else])
        .chain(pair(depth))
        .chain([HirOp::Conditional]);
    Hir {
        symbol: 2,
        params: bits(1),
        body: records.chain(arms).collect(),
    }
}

/// The result depends on every flag, so its decision tree has `2^flags` leaves.
fn parity(flags: usize) -> Hir {
    let equal = || HirOp::Operate(Operator::Compare(Relation::Equal));
    let compare = |i| [HirOp::Use(i), HirOp::Object(vec![0, 1]), equal()];
    Hir {
        symbol: 2,
        params: bits(flags),
        body: [HirOp::Use(0)]
            .into_iter()
            .chain((1..flags).flat_map(compare))
            .collect(),
    }
}

/// Code generation chooses the slot of a field, and no program can observe it.
fn permuted_slots(validator: &mut Validator) {
    let text = "export function stored(a: boolean, b: boolean) { return { right: b, left: a }; }";
    let mut c = compile(validator, text);
    let mut m = c.validate(validator, text);
    m.layouts[0].swap(0, 1);
    let MirOp::Alloc(_, operands, order) = &mut m.body[0] else {
        panic!("missing allocation")
    };
    operands.swap(0, 1);
    order.iter_mut().for_each(|slot| *slot = 1 - *slot);
    assert!(
        validator.accepts(&c.h, &m),
        "rejected permuted slots\n{m:?}"
    );
}

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn witnesses() {
    let mut validator = Validator::start();
    for text in [
        SELECT,
        "export function correct(a: boolean, b: boolean) { return { left: a, right: b }.left; }",
        "export function wrong(a: boolean, b: boolean) { return { left: a, right: b }.right; }",
        "export function records(a: boolean, b: boolean) {
            const r = { right: { first: b, second: a }, left: { first: a, second: b } };
            const s = { right: r.left, left: r.right };
            return r.left.first ? s.right.second : s.left.first;
        }",
        "export function arms(a: boolean, b: boolean) {
            if (a) { const r = {x:b}; return r.x; } else { const r = {x:a}; return r.x; }
        }",
        "export function fallthrough(a: boolean, b: boolean) {
            if (a) { if (b) return a; return false; }
            return b;
        }",
        "export function empty(a: boolean) { return a ? {} : {}; }",
        CHOOSE,
        "export function constant() { return true; }",
        "export function identity(a: boolean) { const x = a; return x; }",
        "export function nested(a: boolean, b: boolean) {
            return { first: a ? (b ? a : b) : b, second: a };
        }",
        "export function reorder(a: boolean, b: boolean) {
            return a ? { first: b, second: a } : { second: b, first: a };
        }",
        "export function $f(x: boolean) { const r = {x}; return r.x; }",
        "export function café(x: boolean) { const r = {x}; return r.x; }",
        "function inner(x: boolean) { return x; } export { inner as $outer };",
        "export function folded(a: boolean) { return 2 < 3 ? a : 0 === -0; }",
        CALLS,
        "export function arithmetic(a: number, b: number) { return { sum: a + b, less: a < b }; }",
        "export function converted(a: string, b: bigint) { return { a: !a, b: b ? -b : b }; }",
    ] {
        let mut input = compile(&mut validator, text);
        let m = input.validate(&mut validator, text);
        let assumes = matches!(
            validator.judge(&input.h, &m),
            Verdict::ProvenExcept(operators) if !operators.is_empty()
        );
        let operates = ["calls", "arithmetic", "converted"];
        let expected = operates
            .iter()
            .any(|name| text.contains(&format!("function {name}(")));
        assert_eq!(assumes, expected, "wrong assumptions for {text}");
        let mut encoded = Vec::new();
        input.h.write(&mut encoded);
        m.write(&mut encoded);
        let mut words = encoded.into_iter();
        assert_eq!(Hir::read(&mut words), input.h);
        assert_eq!(Mir::read(&mut words), m);
        assert_eq!(words.next(), None);
    }
    permuted_slots(&mut validator);
    for h in [doubled(60), parity(60)] {
        assert!(validator.admits(&h));
    }
    for text in [
        "export function mutable(a: boolean) { let x = a; x = false; return x; }",
        "export function getter(a: boolean) { return { get x() { return a; } }.x; }",
        "export function computed(a: boolean) { return { [a ? 'x' : 'y']: a }; }",
        "export function duplicate(a: boolean) { return { x: a, x: true }.x; }",
        "export function optional(a?: boolean) { return a; }",
        "export function missing(a: boolean) { return { x: a }.y; }",
        "export function nullable(a: boolean) { const r: { x?: boolean } = { x: a }; return r.x; }",
        "export function throws(a: boolean) { if (a) throw a; return false; }",
        "export function identical(a: boolean) { const r = { x: a }; return r === r; }",
        "async function f() { return 1; } export function pending() { return f(); }",
        "export function incompatible(a: boolean) { return a ? { x: a } : { y: a }; }",
    ] {
        let sources = Default::default();
        let types = Default::default();
        let program = perry_input::prepare(text, "fixture.ts", &sources, &types, None).unwrap();
        let callees = hir::callees(&program.source.bodies.functions);
        let exported = hir::exported(&program);
        let h = hir::extract(&program, &callees, exported, &mut Names::new());
        assert!(!validator.admits(&h), "admitted {text}\n{h:?}");
    }
    validator.finish();
}

/// A specialization decides an operation by a type that the source leaves open.
const SPECIALIZED: [&str; 3] = [
    "function choose(x): number { return x ? 1 : 2; }
    export function run(a: boolean): number { return choose({ k: a }) + choose(3); }",
    "function is(x): boolean { return x === true; }
    function eq(x, y): boolean { return x === y; }
    export function run(a: boolean): boolean { return is(a) ? is(3) : eq(a, 1) ? eq(a, a) : a; }",
    "function size(x): number { return x ? 1 : 0; }
    export function run(a: string): number { return size(a) + size(null) + size(undefined); }",
];

const STATEMENTS: [&str; 6] = [
    "export function assigned(n: number): number {
        let s = 0;
        if (n > 2) { s = n; } else { s = s + 1; }
        return s;
    }",
    "export function early(a: boolean, n: number): number {
        let r = n;
        if (a) { r = r + 1; if (n > 3) return r; }
        r = r * 2;
        return r;
    }",
    "export function written(a: number): number {
        const o = { x: a, y: 2 };
        o.x = a + 1;
        return o.x;
    }",
    "function raise(o: { x: number }): void { o.x = o.x + 1; }
    export function shared(a: number): number { const o = { x: a }; raise(o); return o.x; }",
    "export function logical(a: boolean, b: boolean): boolean { return a && b || !a; }",
    "let trace = 0;
    function mark(n: number): number { trace = trace * 3 + n; return trace; }
    export function ordered(n: number): number {
        let x = n;
        mark(x);
        const y = x + (x = mark(2));
        return y - x;
    }",
];

const CLOSURES: [&str; 3] = [
    "function adder(n: number) { return (x: number): number => x + n; }
    export function run(a: number): number { return adder(a)(3); }",
    "function counter(): () => number { let c = 0; return () => { c = c + 1; return c; }; }
    export function run(): number { const next = counter(); next(); return next(); }",
    "export function run(n: number): number {
        let t = 1;
        const add = (x: number): number => { t = t + x; return t; };
        add(n);
        return add(2) + t;
    }",
];

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn every_function_validates() {
    let programs = [&SPECIALIZED[..], &STATEMENTS, &CLOSURES].concat();
    let failures: Vec<_> = distribute(programs, |validator, text| {
        let outcomes = census::outcomes(validator, "fixture.ts", text);
        (!outcomes.iter().all(|(_, outcome)| outcome.validates()))
            .then(|| format!("{text:.400}\n{outcomes:.400?}"))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(
        failures.is_empty(),
        "{} programs failed\n{}",
        failures.len(),
        failures.join("\n\n")
    );
}

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn random_programs() {
    use random_records::{CALLEES, PROGRAMS, program};
    let failures: Vec<_> = distribute((0..PROGRAMS).collect(), |validator, seed| {
        let name = ["f", "$f", "café"][*seed as usize % 3];
        let text = format!("{CALLEES}\nexport {}", program(name, *seed));
        let outcomes = census::outcomes(validator, "fixture.ts", &text);
        let validates = |(f, outcome): &(String, census::Outcome)| f == name && outcome.validates();
        let rejected = |(_, outcome): &(_, _)| matches!(outcome, census::Outcome::Rejected(_));
        (!outcomes.iter().any(validates) || outcomes.iter().any(rejected))
            .then(|| format!("{text}\n{outcomes:?}"))
    })
    .into_iter()
    .flatten()
    .collect();
    let count = failures.len();
    let shortest = failures.iter().min_by_key(|f| f.len());
    assert!(
        failures.is_empty(),
        "{count} of {PROGRAMS} random programs failed {}",
        shortest.unwrap()
    );
}
