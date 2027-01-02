//! Actual pre-specialization HIR and post-promotion MIR in a frontend test.
use indexmap::IndexSet;
use perry_input::Program;
use pliron::{
    builtin::ops::FuncOp, context::Context, op::Op, operation::verify_operation,
    opts::mem2reg::mem2reg, pass::AnalysisManager,
};
use std::{
    io::{BufRead, BufReader, Write},
    process::{Child, ChildStdout, Command, Stdio},
};

macro_rules! verus {
    ($($item:item)*) => { $(#[derive(Debug, PartialEq)] $item)* };
}

pub(super) use verus;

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

use data::{Def, Hir, HirOp, Mir, MirOp, Sort};
use wire::{Query, Wire};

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

    fn accepts(&mut self, h: &Hir, m: &Mir) -> bool {
        let mut words = Vec::new();
        Query::Validate.write(&mut words);
        h.write(&mut words);
        m.write(&mut words);
        self.ask(&words)
    }

    fn ask(&mut self, words: &[usize]) -> bool {
        let line = words
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(" ");
        writeln!(self.child.stdin.as_mut().unwrap(), "{line}").expect("send query");
        let mut reply = String::new();
        self.replies.read_line(&mut reply).unwrap();
        reply.trim().parse().expect("expected a Boolean reply")
    }

    fn finish(mut self) {
        assert!(self.child.wait().unwrap().success(), "validator failed");
    }
}

struct Compilation {
    h: Hir,
    names: IndexSet<String>,
    ctx: Context,
    function: FuncOp,
}

impl Compilation {
    fn check(&mut self, validator: &mut Validator, text: &str) -> Result<Mir, String> {
        let m = mir::extract(&self.ctx, &self.function, &mut self.names);
        if validator.accepts(&self.h, &m) {
            return Ok(m);
        }
        let (h, names) = (&self.h, &self.names);
        Err(format!("rejected {text}\n{h:?}\n{m:?}\n{names:?}"))
    }

    fn validate(&mut self, validator: &mut Validator, text: &str) -> Mir {
        self.check(validator, text)
            .unwrap_or_else(|rejection| panic!("{rejection}"))
    }
}

fn compile(validator: &mut Validator, text: &str) -> Compilation {
    let sources = Default::default();
    let types = Default::default();
    let program = perry_input::prepare(text, "fixture.ts", &sources, &types, None).unwrap();
    let (h, names) = hir::extract(&program);
    assert!(validator.admits(&h), "admission failed for {text}\n{h:?}");
    let Program {
        mut source,
        exports,
    } = program;
    let mut ctx = Context::new();
    let plan = crate::engine::specialize(&ctx, &mut source, exports, &types).unwrap();
    let lowered = crate::lower::program::build_module(&mut ctx, plan).unwrap();
    let module = lowered.module.get_operation();
    mem2reg(module, &mut ctx, &mut AnalysisManager::default()).unwrap();
    verify_operation(module, &ctx).unwrap();
    let mut exports = pliron_control::functions(module, &ctx)
        .into_iter()
        .filter(|f| perry_mir::is_exported(&ctx, f));
    let function = exports.next().expect("exported MIR function");
    assert!(exports.next().is_none(), "multiple exported MIR functions");
    Compilation {
        h,
        names,
        ctx,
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

/// Every record holds the previous one twice, so the result has `2^depth` atoms.
fn doubled(depth: usize) -> Hir {
    let x = Def {
        id: 0,
        ty: Sort::Bit,
    };
    let records = (0..depth).flat_map(|i| {
        let pair = HirOp::Object(vec![0, 1]);
        [HirOp::Use(i), HirOp::Use(i), pair, HirOp::Bind(i + 1)]
    });
    Hir {
        symbol: 2,
        params: vec![x],
        body: records
            .chain([
                HirOp::Use(0),
                HirOp::Use(depth),
                HirOp::Use(depth),
                HirOp::Conditional,
            ])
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
    ] {
        let mut input = compile(&mut validator, text);
        let m = input.validate(&mut validator, text);
        let mut encoded = Vec::new();
        input.h.write(&mut encoded);
        m.write(&mut encoded);
        let mut words = encoded.into_iter();
        assert_eq!(Hir::read(&mut words), input.h);
        assert_eq!(Mir::read(&mut words), m);
        assert_eq!(words.next(), None);
    }
    permuted_slots(&mut validator);
    assert!(validator.admits(&doubled(60)));
    for text in [
        "export function mutable(a: boolean) { let x = a; x = false; return x; }",
        "export function getter(a: boolean) { return { get x() { return a; } }.x; }",
        "export function computed(a: boolean) { return { [a ? 'x' : 'y']: a }; }",
        "export function duplicate(a: boolean) { return { x: a, x: true }.x; }",
        "export function optional(a?: boolean) { return a; }",
        "export function missing(a: boolean) { return { x: a }.y; }",
        "export function nullable(a: boolean) { const r: { x?: boolean } = { x: a }; return r.x; }",
        "export function throws(a: boolean) { if (a) throw a; return false; }",
        "export function coercion(a: number) { return !!a; }",
        "export function incompatible(a: boolean) { return a ? { x: a } : { y: a }; }",
    ] {
        let sources = Default::default();
        let types = Default::default();
        let program = perry_input::prepare(text, "fixture.ts", &sources, &types, None).unwrap();
        let (h, _) = hir::extract(&program);
        assert!(!validator.admits(&h), "admitted {text}\n{h:?}");
    }
    validator.finish();
}

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn random_programs() {
    use random_records::PROGRAMS;
    let threads = std::thread::available_parallelism().unwrap().get() as u64;
    let rejections: Vec<_> = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|first| {
                scope.spawn(move || {
                    let mut validator = Validator::start();
                    let rejections: Vec<_> = (first..PROGRAMS)
                        .step_by(threads as usize)
                        .filter_map(|seed| {
                            let name = ["f", "$f", "café"][seed as usize % 3];
                            let text = format!("export {}", random_records::program(name, seed));
                            compile(&mut validator, &text)
                                .check(&mut validator, &text)
                                .err()
                        })
                        .collect();
                    validator.finish();
                    rejections
                })
            })
            .collect();
        workers
            .into_iter()
            .flat_map(|w| w.join().unwrap())
            .collect()
    });
    let count = rejections.len();
    let shortest = rejections.iter().min_by_key(|r| r.len());
    assert!(
        rejections.is_empty(),
        "{count} of {PROGRAMS} random programs were {}",
        shortest.unwrap()
    );
}
