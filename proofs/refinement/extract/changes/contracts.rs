//! Linkage and specialization contract mutations.
use super::*;

#[test]
fn function_identity_survives_until_preparation() -> Result<(), &'static str> {
    use perry_mir::{StaticFunctionOp, StaticFunctionType};

    let mut lowered = compile(
        "reference.ts",
        "function twice(n: number) { return n * 2; }
        function pick() { return twice; }
        function invoke(f, n: number) { return f(n); }
        export function run(n: number) { return invoke(pick(), n); }",
    )
    .lowered;
    let ctx = &lowered.ctx;
    let code = |v: pliron::value::Value| {
        Some(
            perry_mir::typed::<StaticFunctionType>(ctx, v.get_type(ctx))?
                .deref(ctx)
                .function(),
        )
    };
    let returned = lowered
        .functions()
        .flat_map(|f| operations::<ReturnOp>(ctx, &f))
        .find_map(|ret| {
            let value = ret.get_operation().deref(ctx).operands().next()?;
            Operation::get_op::<StaticFunctionOp>(value.defining_op()?, ctx)?;
            code(value)
        })
        .ok_or("missing return of twice")?;
    let calls = || {
        lowered
            .functions()
            .flat_map(|f| operations::<CallOp>(ctx, &f))
    };
    assert!(calls().any(|op| {
        op.get_operation()
            .deref(ctx)
            .results()
            .any(|v| code(v) == Some(returned))
    }));
    assert!(calls().any(|op| {
        op.get_operation()
            .deref(ctx)
            .operands()
            .any(|v| code(v) == Some(returned))
    }));
    assert!(lowered.functions().any(|f| {
        f.get_entry_block(ctx)
            .deref(ctx)
            .arguments()
            .any(|v| code(v) == Some(returned))
    }));

    let root = lowered.module.get_operation();
    perry_mir::canonicalize(root, &mut lowered.ctx).map_err(|_| "canonicalization failed")?;
    let ctx = &lowered.ctx;
    verify_operation(root, ctx).map_err(|_| "invalid canonical MIR")?;
    for f in lowered.functions() {
        let values = perry_mir::function_values(ctx, &f);
        let types = values
            .into_iter()
            .map(|v| v.get_type(ctx))
            .chain(f.get_type(ctx).deref(ctx).res_types());
        assert!(!perry_mir::nested_types(ctx, types).any(|ty| StaticFunctionType::is(ctx, ty)));
    }
    Ok(())
}

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn named_initializer_cannot_shadow_an_export() -> Result<(), &'static str> {
    let mut validator = Validator::start();
    let mut c = compile(
        "module.ts",
        "let g = 1; export function run(x: number): number { return x + g; }",
    );
    let before = c.report(&mut validator);
    assert!(before.linked);
    let init = c.lowered.initializer().ok_or("missing initializer")?;
    perry_mir::add_export(&mut c.lowered.ctx, &init, "run");
    verify_operation(c.lowered.module.get_operation(), &c.lowered.ctx)
        .map_err(|_| "Pliron rejected the duplicate export")?;
    let after = c.report(&mut validator);
    validator.finish();
    assert!(!after.linked, "{after:?}");
    assert_eq!(before.outcomes, after.outcomes);
    Ok(())
}

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn initializer_cannot_justify_a_wrong_call() -> Result<(), &'static str> {
    use perry_mir::{StaticFunctionOp, StaticFunctionType};

    let mut validator = Validator::start();
    let mut c = compile(
        "module.ts",
        "function twice(n: number): number { return n * 2; }
        function half(n: number): number { return n / 2; }
        const g = twice;
        export function run(n: number): number { return g(n) - half(n); }",
    );
    let mut original = c.targets();
    let before = validator.validate(&c.sources, &original);
    assert!(before.linked);
    let lowered = &c.lowered;
    let ctx = &lowered.ctx;
    let run = lowered
        .functions()
        .find(|f| !perry_mir::export_names(ctx, f).is_empty())
        .ok_or("missing export")?;
    let calls = operations::<CallOp>(ctx, &run);
    let [first, second] = calls.as_slice() else {
        return Err("expected two calls");
    };
    let half = Instance::of(ctx, second).ok_or("missing instance")?;
    redirect(ctx, first, second).ok_or("missing callee")?;
    let root = lowered.module.get_operation();
    verify_operation(root, ctx).map_err(|_| "Pliron rejected the redirected call")?;
    assert!(!c.report(&mut validator).linked);

    let init = c.lowered.initializer().ok_or("missing initializer")?;
    let ctx = &mut c.lowered.ctx;
    let refs = operations::<StaticFunctionOp>(ctx, &init);
    let [reference] = refs.as_slice() else {
        return Err("expected one initializer reference");
    };
    let wrong = StaticFunctionType::get(ctx, half.function);
    reference.get_result(ctx).set_type(ctx, wrong.into());
    verify_operation(root, ctx).map_err(|_| "Pliron rejected the changed initializer")?;
    let both = c.targets();
    let after = validator.validate(&c.sources, &both);
    assert!(!after.linked, "{after:?}");
    assert!(
        after
            .outcomes
            .iter()
            .any(|o| matches!(o, Judgment::Different(_)))
    );

    // Isolate the initializer check while keeping every original body.
    original.constants = both.constants;
    let initializer_only = validator.validate(&c.sources, &original);
    validator.finish();
    assert!(!initializer_only.linked, "{initializer_only:?}");
    assert_eq!(before.outcomes, initializer_only.outcomes);
    Ok(())
}

/// Pliron ties the type of a load to its cell, so only the contract can name another layout.
#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn indirect_reader_rejects_the_wrong_capture_layout() -> Result<(), &'static str> {
    use data::{Kind, Operator};
    let mut validator = Validator::start();
    let mut c = compile("indirect.ts", programs::INDIRECT);
    let mut targets = c.targets();
    let before = validator.validate(&c.sources, &targets);
    assert!(before.linked, "{before:?}");

    // One cell holds `read`, which captures the other cell.
    let indirect = (targets.functions.iter_mut())
        .find(|f| matches!(f.result.kind, Some(Kind::Function(_))))
        .ok_or("missing indirect closure")?;
    let holder = indirect.facts.inputs[0].kind;
    let load = (indirect.facts.answers.iter_mut())
        .find(|a| a.operator == Operator::Read && Some(a.kind) == indirect.result.kind)
        .ok_or("missing cell read")?;
    assert_eq!(load.captures, indirect.result.captures);
    assert!(matches!(load.captures[..], [Some(Kind::Record(_))]));
    assert_ne!(load.captures[0], holder);
    load.captures[0] = holder;
    let after = validator.validate(&c.sources, &targets);
    validator.finish();
    assert!(!after.linked, "{after:?}");
    assert_eq!(before.outcomes, after.outcomes);
    Ok(())
}

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn module_contracts() -> Result<(), &'static str> {
    use data::{Kind, Linkage, MirOp, Operator};
    let mut validator = Validator::start();
    let mut c = compile(
        "module.ts",
        "function choose(x): number { return x ? 1 : 2; }
        export function run(a: boolean): number { return choose({ k: a }) + choose(3); }",
    );
    let targets = c.targets();
    let report = validator.validate(&c.sources, &targets);
    assert!(report.linked, "{report:?} {targets:?}");
    assert!(
        report
            .outcomes
            .iter()
            .any(|o| matches!(o, Judgment::Proven(data::Scope::Typed, _)))
    );
    let mut duplicate = c
        .targets()
        .functions
        .into_iter()
        .find(|f| f.linkage == Linkage::Export)
        .ok_or("missing export")?;
    duplicate.instance = usize::MAX;
    let mut ambiguous = c.targets();
    ambiguous.functions.push(duplicate);
    assert!(!validator.validate(&c.sources, &ambiguous).linked);

    let mut altered = c.targets();
    let caller = altered
        .functions
        .iter_mut()
        .find(|m| m.linkage == Linkage::Export)
        .ok_or("missing caller")?;
    let mut calls = caller.body.iter_mut().filter_map(|op| match op {
        MirOp::Operate(_, Operator::Call(_), _, Some(id)) => Some(id),
        _ => None,
    });
    let (a, b) = (
        calls.next().ok_or("missing first call")?,
        calls.next().ok_or("missing second call")?,
    );
    assert_ne!(*a, *b);
    std::mem::swap(a, b);
    let swapped = validator.validate(&c.sources, &altered);
    assert!(!swapped.linked);
    assert_eq!(report.outcomes, swapped.outcomes);

    let mut c = compile(
        "capture.ts",
        "export function run(n: number) {
        const add = (x: number) => n + x; return add(2);
    }",
    );
    let targets = c.targets();
    let report = validator.validate(&c.sources, &targets);
    assert!(report.linked, "{report:?} {targets:?}");
    let mut reject = |targets: &TargetModule| {
        let after = validator.validate(&c.sources, targets);
        assert!(!after.linked, "{targets:?}");
        assert_eq!(report.outcomes, after.outcomes);
    };
    let mut targets = targets;
    let closure = targets
        .functions
        .iter()
        .position(|m| m.captures == 1)
        .ok_or("missing closure")?;
    for position in 0..2 {
        let old = targets.functions[closure].facts.inputs[position]
            .kind
            .replace(Kind::Boolean);
        reject(&targets);
        targets.functions[closure].facts.inputs[position].kind = old;
    }
    let answer = targets
        .functions
        .iter_mut()
        .flat_map(|m| &mut m.facts.answers)
        .find(|a| matches!(a.operator, Operator::Call(_)))
        .ok_or("missing call contract")?;
    answer.kind = Kind::Boolean;
    reject(&targets);
    // Even agreeing declarations cannot override the value returned by the body.
    targets.functions[closure].result.kind = Some(Kind::Boolean);
    reject(&targets);

    let mut factory = compile(
        "factory.ts",
        "function adder(n: number) { return (x: number) => x + n; }
        export function run(n: number) { return adder(n)(1); }",
    );
    let mut targets = factory.targets();
    let before = validator.validate(&factory.sources, &targets);
    assert!(before.linked);
    let add = targets
        .functions
        .iter_mut()
        .find(|f| f.captures == 1)
        .ok_or("missing adder")?;
    add.facts.inputs[0].kind = Some(Kind::Boolean);
    let after = validator.validate(&factory.sources, &targets);
    assert!(!after.linked);
    assert_eq!(before.outcomes, after.outcomes);
    validator.finish();
    Ok(())
}
