//! Actual pre-specialization HIR and post-promotion MIR in a frontend test.
use indexmap::IndexSet;
use perry_input::{
    Program,
    hir_compat::{Target, Witness},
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

#[cfg(test)]
mod census;
#[cfg(test)]
mod changes;
#[allow(unreachable_pub)]
#[path = "../data.rs"]
mod data;
mod hir;
#[cfg(test)]
#[path = "../../../tests/support/loops.rs"]
mod loops;
#[cfg(test)]
mod measure;
mod mir;
#[cfg(test)]
mod programs;
#[cfg(test)]
#[path = "../../../tests/support/random_records.rs"]
mod random_records;
#[path = "../wire.rs"]
mod wire;

use data::{Constant, Judgment, Report, SourceModule, TargetModule};
use perry_mir::{
    Argument, Instance, Local, Parameters, SourceAttribute, StaticFunctionOp, StaticFunctionType,
};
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
    Layout(TypeHandle),
}

type Names = IndexSet<Name>;

impl Constant {
    fn new(local: u32, function: u32) -> Self {
        Self {
            local: local as usize,
            function: function as usize,
        }
    }
}

fn request(h: &SourceModule, m: &TargetModule) -> String {
    let mut words = Vec::new();
    h.write(&mut words);
    m.write(&mut words);
    wire::line(&words)
}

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
        let replies = BufReader::new(child.stdout.take().expect("piped validator output"));
        Self { child, replies }
    }

    fn validate(&mut self, h: &SourceModule, m: &TargetModule) -> Report {
        self.query(&request(h, m))
    }

    fn query(&mut self, request: &str) -> Report {
        let stdin = self.child.stdin.as_mut().expect("piped validator input");
        writeln!(stdin, "{request}").expect("send query");
        let mut reply = String::new();
        let bytes = self.replies.read_line(&mut reply).expect("read verdict");
        assert_ne!(bytes, 0, "validator stopped before sending a verdict");
        Report::read(
            &mut reply
                .split_whitespace()
                .map(|n| n.parse().expect("integer")),
        )
    }

    fn finish(mut self) {
        let status = self.child.wait().expect("wait for validator");
        assert!(status.success(), "validator failed with {status}");
    }
}

struct Compilation {
    sources: SourceModule,
    display: HashMap<u32, String>,
    unbound: Vec<usize>,
    names: Names,
    interfaces: hir::Interfaces,
    lowered: Lowered,
}

impl Compilation {
    fn declaration_name(&self, symbol: usize) -> &str {
        let Name::Function(id) = self.names[symbol] else {
            unreachable!("HIR declaration without a function symbol");
        };
        &self.display[&id]
    }

    fn snapshot(mut self) -> String {
        use std::fmt::Write;

        let exports = self
            .sources
            .functions
            .iter()
            .map(|f| f.exports.len())
            .sum::<usize>()
            + self.unbound.len();
        let init = self.lowered.initializer().is_some();
        let command = self
            .lowered
            .functions()
            .any(|f| f.get_symbol_name(&self.lowered.ctx).as_ref() == crate::MAIN);
        let targets = self.targets();
        let body = request(&self.sources, &targets);
        let mut snapshot = format!(
            "{exports} {} {} {}\n{body}\n",
            usize::from(command),
            usize::from(init),
            usize::from(!targets.unbound_exports.is_empty())
        );
        for source in &self.sources.functions {
            writeln!(snapshot, "{:?}", self.declaration_name(source.symbol)).unwrap();
        }
        snapshot
    }

    fn report(&mut self, validator: &mut Validator) -> Report {
        let targets = self.targets();
        validator.validate(&self.sources, &targets)
    }

    fn targets(&mut self) -> TargetModule {
        let lowered = &self.lowered;
        let mut functions = Vec::new();
        let mut unbound_exports = self.unbound.clone();
        for f in lowered.functions() {
            if let Some(instance) = Instance::of(&lowered.ctx, &f) {
                functions.push(mir::extract(
                    lowered,
                    &self.interfaces,
                    &f,
                    instance,
                    &mut self.names,
                ));
            } else {
                for name in perry_mir::export_names(&lowered.ctx, &f) {
                    unbound_exports.push(
                        self.names
                            .insert_full(Name::Export(name.as_str().to_owned()))
                            .0,
                    );
                }
            }
        }
        TargetModule {
            functions,
            constants: lowered.constants().collect(),
            unbound_exports,
        }
    }
}

/// Compile a program and extract the functions that its author wrote.
fn compile(path: &str, text: &str) -> Compilation {
    let sources = Default::default();
    let types = Default::default();
    let program =
        perry_input::prepare(text, path, &sources, &types, None).expect("prepare fixture");
    capture(program, &types).expect("lower fixture")
}

fn capture(
    program: Program<'_, '_>,
    types: &WorldTypes,
) -> perry_wit_diagnostics::Result<Compilation> {
    let functions = &program.source.bodies.functions;
    let mut display: HashMap<_, _> = functions.iter().map(|f| (f.id, f.name.clone())).collect();
    let mut names = Names::new();
    let mut exports: HashMap<_, Vec<_>> = HashMap::new();
    let mut unbound = Vec::new();
    for witness in &program.exports {
        if let Witness::Export(declaration, target) = witness {
            let name = names.insert_full(Name::Export(declaration.name())).0;
            match target {
                Target::Function(id) => exports.entry(*id).or_default().push(name),
                _ => unbound.push(name),
            }
        }
    }
    let module = hir::Module::new(&program);
    let functions = (module.codes.iter())
        .filter(|code| !program.source.locations.is_embedded(code.offset))
        .map(|code| {
            display
                .entry(code.id)
                .or_insert_with(|| format!("closure {}", code.id));
            let mut source = hir::extract(&module, code, &mut names);
            source.exports = exports.remove(&code.id).unwrap_or_default();
            source
        })
        .collect();
    unbound.extend(exports.into_values().flatten());
    let sources = SourceModule {
        functions,
        constants: module.constants(),
    };
    let interfaces = module.interfaces;
    Ok(Compilation {
        sources,
        unbound,
        names,
        display,
        interfaces,
        lowered: lower(program, types)?,
    })
}

// Only the integration measurement workspace includes this module outside a unit test.
#[cfg(not(test))]
pub(super) fn record(program: perry_wit_diagnostics::Result<Program<'_, '_>>, types: &WorldTypes) {
    use std::{
        path::PathBuf,
        sync::atomic::{AtomicUsize, Ordering},
    };
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let Some(directory) = std::env::var_os("PERRY_VALIDATE_INPUTS") else {
        return;
    };
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let file = PathBuf::from(directory).join(format!("{}-{id}", std::process::id()));
    let line = program
        .and_then(|p| capture(p, types))
        .map(Compilation::snapshot)
        .unwrap_or_default();
    std::fs::write(file, line).expect("record frontend attempt");
}

/// The MIR of a program after slot promotion.
struct Lowered {
    ctx: Context,
    module: ModuleOp,
}

impl Lowered {
    fn functions(&self) -> impl Iterator<Item = FuncOp> {
        pliron_control::functions(self.module.get_operation(), &self.ctx).into_iter()
    }

    fn initializer(&self) -> Option<FuncOp> {
        self.functions()
            .find(|f| f.get_symbol_name(&self.ctx).as_ref() == perry_mir::INITIALIZER)
    }

    fn constants(&self) -> impl Iterator<Item = Constant> + '_ {
        let ctx = &self.ctx;
        self.initializer()
            .into_iter()
            .flat_map(|f| perry_mir::operations(ctx, &f))
            .filter_map(|op| {
                use pliron::{builtin::op_interfaces::OneResultInterface, r#type::Typed};
                let constant = pliron::operation::Operation::get_op::<StaticFunctionOp>(op, ctx)?;
                let Local(local) = Local::of(ctx, &constant)?;
                let ty = constant.get_result(ctx).get_type(ctx);
                let function = perry_mir::typed::<StaticFunctionType>(ctx, ty)?;
                Some(Constant::new(local, function.deref(ctx).function()))
            })
    }

    fn resolve(&self, call: &perry_mir::CallOp) -> Option<FuncOp> {
        let symbol = call.get_attr_perry_callee(&self.ctx)?;
        let mut table = pliron::symbol_table::SymbolTableCollection::default();
        let symbol = table.lookup_symbol_in_nearest_table(
            &self.ctx,
            call.get_operation(),
            symbol.as_ref(),
        )?;
        pliron::operation::Operation::get_op::<FuncOp>(symbol.get_operation(), &self.ctx)
    }
}

fn lower(program: Program<'_, '_>, types: &WorldTypes) -> perry_wit_diagnostics::Result<Lowered> {
    let Program {
        mut source,
        exports,
    } = program;
    let mut ctx = Context::new();
    let plan = crate::engine::specialize(&ctx, &mut source, exports, types)?;
    let crate::LoweredProgram { module, .. } = crate::lower::program::build_module(&mut ctx, plan)?;
    let root = module.get_operation();
    mem2reg(root, &mut ctx, &mut AnalysisManager::default()).expect("promote MIR slots");
    verify_operation(root, &ctx).expect("well-formed promoted MIR");
    Ok(Lowered { ctx, module })
}

/// Check every input on its own validator per thread.
fn distribute<T: Send + Sync, R: Send>(
    inputs: Vec<T>,
    check: impl Fn(&mut Validator, &T) -> R + Sync,
) -> Vec<R> {
    let threads = std::thread::available_parallelism().map_or(1, usize::from);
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
            .flat_map(|worker| worker.join().expect("validator worker failed"))
            .collect()
    })
}

/// Report the shortest program that misses its expected verdict.
fn check(programs: Vec<String>, accepts: impl Fn(&Report) -> bool + Sync) {
    let found = distribute(programs, |validator, text| {
        let report = compile("fixture.ts", text).report(validator);
        (!accepts(&report)).then(|| format!("{report:#?}\n{text}"))
    });
    let found: Vec<_> = found.into_iter().flatten().collect();
    if let Some(shortest) = found.iter().min_by_key(|problem| problem.len()) {
        panic!("{} programs failed\n{shortest}", found.len());
    }
}

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn every_function_validates() {
    let loops = loops::LOOPS.iter().map(|(_, text)| text);
    let programs = (programs::VALID.iter().chain(loops)).map(ToString::to_string);
    check(programs.chain(programs::large()).collect(), |report| {
        report.linked
    });
}

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn unsupported_sources() {
    let mut programs: Vec<_> = programs::UNSUPPORTED.map(str::to_owned).into();
    programs.push(programs::flat(hir::LONGEST + 1));
    check(programs, |report| {
        !report.linked && matches!(report.outcomes.last(), Some(Judgment::UnsupportedSource))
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
    check(
        (0..PROGRAMS).step_by(SHARED).map(module).collect(),
        |report| report.linked,
    );
}
