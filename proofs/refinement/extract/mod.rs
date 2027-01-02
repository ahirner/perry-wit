//! Actual pre-specialization HIR and post-promotion MIR in a frontend test.
use indexmap::IndexSet;
use perry_input::{
    Program,
    hir_compat::{ExportDeclaration, Target, Witness},
    wit::WorldTypes,
};
use pliron::{
    builtin::{
        op_interfaces::SymbolOpInterface,
        ops::{FuncOp, ModuleOp},
    },
    context::Context,
    identifier::Identifier,
    op::Op,
    operation::verify_operation,
    opts::mem2reg::mem2reg,
    pass::AnalysisManager,
    r#type::TypeHandle,
};
use std::{
    collections::HashMap,
    io::{BufRead, BufReader, Write},
    process::{Child, ChildStdout, Command, Stdio},
};

macro_rules! verus {
    ($($item:item)*) => { $(#[derive(Debug, PartialEq, Eq, Hash)] $item)* };
}

pub(super) use {verus, verus as scalars};

mod census;
mod changes;
#[allow(unreachable_pub)]
#[path = "../data.rs"]
mod data;
mod hir;
mod judge;
mod mir;
mod programs;
#[path = "../../../tests/support/random_records.rs"]
mod random_records;
#[path = "../wire.rs"]
mod wire;

use crate::{Closure, Declaration};
use data::{Hir, Mir, Verdict};
use judge::Outcome;
use wire::Wire;

/// What a number of a captured program stands for. Both captures share the numbering.
#[derive(PartialEq, Eq, Hash, Debug)]
enum Name {
    Export(String),
    Function(u32),
    /// The properties of an object literal in insertion order.
    Object(Vec<usize>),
    Operator(&'static str),
    Property(String),
    Text(String),
    /// A variable of the module.
    Variable(u32),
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

    fn judge(&mut self, h: &Hir, m: &Mir) -> Verdict {
        let mut words = Vec::new();
        h.write(&mut words);
        m.write(&mut words);
        self.ask(&words)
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

/// The extracted source of a function or closure.
struct Source {
    id: u32,
    display: String,
    hir: Hir,
    names: Names,
}

struct Compilation {
    sources: Vec<Source>,
    exports: HashMap<u32, Vec<String>>,
    interfaces: hir::Interfaces,
    lowered: Lowered,
}

/// Compile a program and extract the functions that its author wrote.
fn compile(path: &str, text: &str) -> Compilation {
    let sources = Default::default();
    let types = Default::default();
    let program = perry_input::prepare(text, path, &sources, &types, None).unwrap();
    let functions = &program.source.bodies.functions;
    let display: HashMap<_, _> = functions.iter().map(|f| (f.id, f.name.clone())).collect();
    let mut exports: HashMap<_, Vec<_>> = HashMap::new();
    for witness in &program.exports {
        if let Witness::Export(ExportDeclaration::Source(name), Target::Function(id)) = witness {
            exports.entry(*id).or_default().push(name.clone());
        }
    }
    let module = hir::Module::new(&program);
    let sources = (module.codes.iter())
        .filter(|code| !program.source.locations.is_embedded(code.offset))
        .map(|code| {
            let mut names = Names::new();
            Source {
                id: code.id,
                display: (display.get(&code.id).cloned())
                    .unwrap_or_else(|| format!("closure {}", code.id)),
                hir: hir::extract(&module, code, &mut names),
                names,
            }
        })
        .collect();
    let interfaces = module.interfaces;
    Compilation {
        sources,
        exports,
        interfaces,
        lowered: lower(program, &types),
    }
}

/// The MIR of a program after slot promotion.
struct Lowered {
    ctx: Context,
    module: ModuleOp,
    declarations: HashMap<Identifier, Declaration>,
    closures: HashMap<TypeHandle, Closure>,
    functions: HashMap<u32, u32>,
}

impl Lowered {
    fn functions(&self) -> impl Iterator<Item = FuncOp> {
        pliron_control::functions(self.module.get_operation(), &self.ctx).into_iter()
    }

    fn declaration(&self, f: &FuncOp) -> Option<&Declaration> {
        self.declarations.get(&f.get_symbol_name(&self.ctx))
    }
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
        closures,
        functions,
        ..
    } = crate::lower::program::build_module(&mut ctx, plan).unwrap();
    let root = module.get_operation();
    mem2reg(root, &mut ctx, &mut AnalysisManager::default()).unwrap();
    verify_operation(root, &ctx).unwrap();
    Lowered {
        ctx,
        module,
        declarations,
        closures,
        functions,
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

fn failing(mut outcomes: Vec<(String, Outcome)>) -> Vec<(String, Outcome)> {
    outcomes.retain(|(_, outcome)| outcome.fails());
    outcomes
}

/// Compile every program and judge its functions. The shortest program with a problem is reported.
fn check(
    programs: Vec<String>,
    problems: impl Fn(Vec<(String, Outcome)>) -> Vec<(String, Outcome)> + Sync,
) {
    let found = distribute(programs, |validator, text| {
        let problems = problems(compile("fixture.ts", text).outcomes(validator));
        (!problems.is_empty()).then(|| format!("{problems:#?}\n{text}"))
    });
    let found: Vec<_> = found.into_iter().flatten().collect();
    if let Some(shortest) = found.iter().min_by_key(|problem| problem.len()) {
        panic!("{} programs failed\n{shortest}", found.len());
    }
}

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn every_function_validates() {
    let programs = programs::VALID.iter().map(ToString::to_string);
    check(programs.chain(programs::large()).collect(), failing);
}

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn unsupported_sources() {
    let mut programs: Vec<_> = programs::UNSUPPORTED.map(str::to_owned).into();
    programs.push(programs::flat(hir::LONGEST + 1));
    check(programs, |outcomes| {
        let last = outcomes.into_iter().last().into_iter();
        last.filter(|(_, outcome)| *outcome != Outcome::UnsupportedSource)
            .collect()
    });
}

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn random_programs() {
    use random_records::{CALLEES, PROGRAMS, program};
    // The functions of one module share the time to start the compiler.
    const SHARED: usize = 20;
    let module = |first| {
        let functions = (first..PROGRAMS.min(first + SHARED as u64))
            .map(|seed| format!("export {}\n", program(&format!("f{seed}"), seed)));
        format!("{CALLEES}\n{}", functions.collect::<String>())
    };
    check((0..PROGRAMS).step_by(SHARED).map(module).collect(), failing);
}
