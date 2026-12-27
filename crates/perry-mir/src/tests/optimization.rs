use super::*;
use pliron::{
    graph::walkers::WALKCONFIG_PREORDER_REVERSE,
    irbuild::match_rewrite::{RewriterOrder, apply_match_rewrite},
    opts::canonicalize::CanonicalizeRewrite,
};

/// An edge passing `x` as a block argument to one successor while the other reads it directly.
const LIVE_EDGES: &str = r#"
builtin.module @live { ^module():
  builtin.func @run: builtin.function <(builtin.integer i1, builtin.fp64, builtin.fp64) -> (builtin.fp64)> {
    ^entry(flag: builtin.integer i1, x: builtin.fp64, y: builtin.fp64):
      perry.cond_br if flag ^left(x) else ^right()
    ^left(argument: builtin.fp64):
      sum = perry.binary Add argument, y : builtin.fp64;
      perry.return sum
    ^right():
      perry.return x
  }
}
"#;

/// Verify live-in sets per block and check live-after sets against pliron below.
#[test]
fn shared_liveness_distinguishes_edges_and_block_definitions() -> Result<()> {
    let ctx = &mut Context::new();
    let root = parse(ctx, LIVE_EDGES);
    verify_operation(root, ctx)?;
    let blocks: Vec<_> = function(ctx, root, "run")
        .get_region(ctx)
        .deref(ctx)
        .iter(ctx)
        .collect();
    let args: Vec<_> = blocks[0].deref(ctx).arguments().collect();
    let argument = blocks[1].deref(ctx).get_argument(0);
    let mut analyses = AnalysisManager::default();
    let live = analyses.get_analysis::<LiveValues>(root, ctx)?;
    assert!(!live.on_entry(blocks[1], args[1]));
    assert!(live.on_entry(blocks[1], args[2]));
    assert!(!live.on_entry(blocks[1], argument));
    assert!(live.on_entry(blocks[2], args[1]));
    Ok(())
}

#[test]
fn dce_removes_unused_allocation_and_reads() -> Result<()> {
    let ctx = &mut Context::new();
    let module = parse(
        ctx,
        &single_block(
            "p = perry.alloc Unassigned (v, v) : perry.record <Point { x: builtin.fp64, y: builtin.fp64 }>; x = perry.field_get p.\"x\" : builtin.fp64; s = perry.binary Add x, v : builtin.fp64;\n\
             absolute = perry.intrinsic MathAbs (s) : builtin.fp64;\n\
             sign = perry.intrinsic MathSign (absolute) : builtin.fp64;",
        ),
    );
    assert_eq!(dce(module, ctx)?, IRStatus::Changed);
    verify_operation(module, ctx)?;
    let printed = print(ctx, module);
    assert!(
        !printed.contains("perry.alloc")
            && !printed.contains("perry.field_get")
            && !printed.contains("perry.binary")
            && !printed.contains("perry.intrinsic"),
        "{printed}"
    );
    Ok(())
}

/// The sum loop as the builder emits it: mutable `let` bindings as slots, no SSA joins.
const SLOTTED_LOOP: &str = r#"
builtin.module @m {
  ^module():
    builtin.func @run: builtin.function <(builtin.fp64) -> (builtin.fp64)> {
      ^entry(n: builtin.fp64):
        i = perry.local : perry.slot <builtin.fp64>;
        sum = perry.local : perry.slot <builtin.fp64>;
        zero = builtin.constant <builtin.double 0.0> : builtin.fp64;
        perry.store i = zero;
        perry.store sum = zero;
        perry.br ^header()
      ^header():
        iv = perry.load i : builtin.fp64;
        more = perry.compare Lt iv, n : builtin.integer i1;
        perry.cond_br if more ^body() else ^exit()
      ^body():
        ib = perry.load i : builtin.fp64;
        sb = perry.load sum : builtin.fp64;
        next_sum = perry.binary Add sb, ib : builtin.fp64;
        perry.store sum = next_sum;
        one = builtin.constant <builtin.double 1.0> : builtin.fp64;
        next_i = perry.binary Add ib, one : builtin.fp64;
        perry.store i = next_i;
        perry.br ^header()
      ^exit():
        result = perry.load sum : builtin.fp64;
        perry.return result
    }
}
"#;

#[test]
fn mem2reg_turns_slots_into_block_arguments() -> Result<()> {
    let ctx = &mut Context::new();
    let module = parse(ctx, SLOTTED_LOOP);
    verify_operation(module, ctx)?;
    let status = mem2reg(module, ctx, &mut AnalysisManager::default())?;
    assert_eq!(status, IRStatus::Changed);
    verify_operation(module, ctx)?;
    let printed = print(ctx, module);
    for gone in ["perry.local", "perry.load", "perry.store"] {
        assert!(!printed.contains(gone), "{gone} survived:\n{printed}");
    }
    let header = printed
        .lines()
        .find(|line| line.trim_start().starts_with("^header"))
        .expect("header block");
    assert_eq!(
        header.matches("builtin.fp64").count(),
        2,
        "loop header must carry i and sum: {header}"
    );
    Ok(())
}

#[test]
fn scalar_replacement_removes_iteration_local_records() -> Result<()> {
    let ctx = &mut Context::new();
    let module = parse(ctx, TEMPORARY_RECORDS);
    canonicalize(module, ctx)?;
    let printed = print(ctx, module);
    assert!(!printed.contains("perry.alloc"), "{printed}");
    assert!(!printed.contains("perry.field_get"), "{printed}");
    assert!(!printed.contains("perry.local"), "{printed}");
    Ok(())
}

#[test]
fn append_ownership_requires_a_fresh_return_and_exclusive_branch_arguments() -> Result<()> {
    let concat = "perry.concat s, s";
    for (source, other, exclusive) in [
        (concat, "suffix", true),
        (concat, "fresh", false),
        ("perry.call make (s)", "suffix", false),
    ] {
        let ctx = &mut Context::new();
        let module = parse(
            ctx,
            &format!(
                r#"
builtin.module @m {{ ^module():
    builtin.func @make: builtin.function <(perry.string) -> (perry.string)> {{
      ^entry(s: perry.string):
        x = {source} : perry.string;
        perry.return x
    }};
    builtin.func @run: builtin.function <(builtin.integer i1, perry.string) -> (perry.string)> {{
      ^entry(flag: builtin.integer i1, suffix: perry.string):
        fresh = perry.call make (suffix) : perry.string;
        perry.cond_br if flag ^join(fresh, suffix) else ^join(fresh, {other})
      ^join(a: perry.string, b: perry.string):
        result = perry.concat a, b : perry.string;
        perry.return result
    }}
}}"#
            ),
        );
        verify_operation(module, ctx)?;
        crate::append::reuse(module, ctx, &mut AnalysisManager::default())?;
        assert_eq!(
            print(ctx, module).contains("perry.concat_reuse [0]"),
            exclusive
        );
    }
    Ok(())
}

#[test]
fn append_rewriting_expands_each_site_once_and_keeps_fallbacks() -> Result<()> {
    let ctx = &mut Context::new();
    let module = parse(
        ctx,
        r#"
builtin.module @appends {
  ^module():
    builtin.func @run: builtin.function <(perry.string, perry.string) -> (perry.string)> {
      ^entry(prefix: perry.string, suffix: perry.string):
        first = perry.concat_reuse [0] prefix, suffix : perry.string;
        second = perry.concat_reuse [0] first, suffix : perry.string;
        perry.return second
    }
}
"#,
    );
    let mut analyses = AnalysisManager::default();
    let mut pass = PassWrapper::new(
        "expand-appends",
        crate::fast_paths::ExpandAppends::default(),
    );
    assert_eq!(
        pass.run(module, ctx, &mut analyses)?.ir_changed,
        IRStatus::Changed
    );
    verify_operation(module, ctx)?;
    let printed = print(ctx, module);
    assert_eq!(
        printed.matches("perry.intrinsic StringTryAppend").count(),
        2,
        "{printed}"
    );
    assert_eq!(
        printed.matches("perry.concat_reuse").count(),
        2,
        "{printed}"
    );
    assert_eq!(printed.matches("perry.cond_br").count(), 2, "{printed}");
    assert_eq!(
        pass.run(module, ctx, &mut analyses)?.ir_changed,
        IRStatus::Unchanged
    );
    assert_eq!(print(ctx, module), printed);
    Ok(())
}

#[test]
fn canonicalization_replaces_optional_users() -> Result<()> {
    let ctx = &mut Context::new();
    let module = parse(
        ctx,
        r#"
builtin.module @optional {
  ^module():
    builtin.func @run: builtin.function <(builtin.integer i1, builtin.fp64, builtin.fp64) -> (builtin.fp64)> {
      ^entry(flag: builtin.integer i1, x: builtin.fp64, y: builtin.fp64):
        left = perry.wrap x : perry.optional <builtin.fp64,Undefined>;
        right = perry.wrap y : perry.optional <builtin.fp64,Undefined>;
        done = builtin.constant <builtin.integer <0: i1>> : builtin.integer i1;
        perry.cond_br if flag ^join(flag, left) else ^join(flag, right)
      ^join(repeat: builtin.integer i1, wrapped: perry.optional <builtin.fp64,Undefined>):
        perry.cond_br if repeat ^join(done, wrapped) else ^exit()
      ^exit():
        numeric = perry.to_number wrapped : builtin.fp64;
        unwrapped = perry.unwrap wrapped : builtin.fp64;
        sum = perry.binary Add numeric, unwrapped : builtin.fp64;
        perry.return sum
    }
}
"#,
    );
    canonicalize(module, ctx)?;
    let printed = print(ctx, module);
    for removed in ["perry.wrap", "perry.unwrap", "perry.to_number"] {
        assert!(!printed.contains(removed), "{removed} survived:\n{printed}");
    }
    assert!(
        normalized(&printed).contains("perry.binary Add wrapped, wrapped"),
        "{printed}"
    );
    Ok(())
}

#[test]
fn local_folds_revisit_users_and_keep_caught_unwraps() -> Result<()> {
    let ctx = &mut Context::new();
    let module = parse(
        ctx,
        &single_block(
            r#"
        wrapped = perry.wrap v : perry.optional <builtin.fp64,Both>;
        alias = perry.numeric_cast wrapped : perry.optional <builtin.fp64,Both>;
        value = perry.to_number alias : builtin.fp64;
        checked = perry.unwrap alias : builtin.fp64;
        status = perry.caught : builtin.integer i32;
        omitted = perry.omitted : perry.optional <builtin.fp64,Both>;
        nullish = perry.null : perry.optional <builtin.fp64,Both>;
        missing = perry.is_absent Undefined omitted : builtin.integer i1;
        isnull = perry.is_absent Null nullish : builtin.integer i1;
        distinct = perry.is_absent Undefined nullish : builtin.integer i1;
        present = perry.is_absent Null alias : builtin.integer i1;
        either = perry.is_absent Both omitted : builtin.integer i1;
        sum = perry.binary Add value, checked : builtin.fp64;
        "#,
        ),
    );
    verify_operation(module, ctx)?;
    // Visit users before the identity cast that exposes their wrapped input.
    let order = RewriterOrder {
        collect: WALKCONFIG_PREORDER_REVERSE,
        ..Default::default()
    };
    assert_eq!(
        apply_match_rewrite(ctx, &mut CanonicalizeRewrite, order, module)?,
        IRStatus::Changed
    );
    verify_operation(module, ctx)?;
    let ir = normalized(&print(ctx, module));
    assert!(ir.contains("perry.binary Add v, checked"), "{ir}");
    assert!(ir.contains("perry.unwrap wrapped"), "{ir}");
    let predicates: Vec<_> = crate::aggregates::operations(ctx, &function(ctx, module, "f"))
        .into_iter()
        .filter_map(|op| Operation::get_op::<ConstantOp>(op, ctx))
        .filter_map(|constant| {
            let attr = constant.get_attr_builtin_constant_value(ctx)?;
            Some(attr.downcast_ref::<IntegerAttr>()?.value().to_u64())
        })
        .collect();
    assert_eq!(predicates, [1, 1, 0, 0, 1], "{ir}");
    assert_eq!(
        apply_match_rewrite(ctx, &mut CanonicalizeRewrite, Default::default(), module)?,
        IRStatus::Unchanged
    );
    Ok(())
}

#[test]
fn local_folds_preserve_rounding_and_saturation() -> Result<()> {
    let ctx = &mut Context::new();
    let module = parse(
        ctx,
        r#"
builtin.module @casts {
  ^module():
    builtin.func @run: builtin.function <(builtin.integer si32, builtin.integer si64) -> ()> {
      ^entry(x: builtin.integer si32, y: builtin.integer si64):
        exact = perry.numeric_cast x : builtin.fp64;
        wider = perry.numeric_cast exact : builtin.integer si64;
        saturated = perry.numeric_cast exact : builtin.integer ui64;
        rounded = perry.numeric_cast y : builtin.fp64;
        back = perry.numeric_cast rounded : builtin.integer si64;
        perry.return
    }
}
"#,
    );
    verify_operation(module, ctx)?;
    apply_match_rewrite(ctx, &mut CanonicalizeRewrite, Default::default(), module)?;
    verify_operation(module, ctx)?;
    let ir = normalized(&print(ctx, module));
    assert!(ir.contains("wider = perry.numeric_cast x"), "{ir}");
    assert!(ir.contains("saturated = perry.numeric_cast exact"), "{ir}");
    assert!(ir.contains("back = perry.numeric_cast rounded"), "{ir}");
    Ok(())
}

#[test]
fn unwrap_reuse_respects_dominance_and_caught_failures() -> Result<()> {
    let ctx = &mut Context::new();
    let module = parse(
        ctx,
        r#"
builtin.module @unwraps {
  ^module():
    builtin.func @run: builtin.function <(builtin.integer i1, perry.optional <builtin.fp64,Undefined>) -> (builtin.fp64)> {
      ^entry(flag: builtin.integer i1, maybe: perry.optional <builtin.fp64,Undefined>):
        perry.cond_br if flag ^left() else ^right()
      ^left():
        first = perry.unwrap maybe : builtin.fp64;
        perry.br ^deeper()
      ^deeper():
        second = perry.unwrap maybe : builtin.fp64;
        perry.return second
      ^right():
        caught = perry.unwrap maybe : builtin.fp64;
        status = perry.caught : builtin.integer i32;
        retry = perry.unwrap maybe : builtin.fp64;
        perry.return retry
    }
}
"#,
    );
    verify_operation(module, ctx)?;
    let mut analyses = AnalysisManager::default();
    let mut pending = crate::pipeline::Pending::default();
    let mut edits = crate::pipeline::Edits::new(ctx, &mut pending);
    crate::unwraps::reuse_unwraps(module, &mut edits, &mut analyses)?;
    assert_eq!(edits.result.ir_changed, IRStatus::Changed);
    assert!(
        pending
            .local
            .iter()
            .copied()
            .eq(crate::functions(module, ctx))
    );
    verify_operation(module, ctx)?;
    let printed = print(ctx, module);
    assert_eq!(printed.matches("perry.unwrap").count(), 3, "{printed}");
    assert!(
        normalized(&printed).contains("perry.return first"),
        "{printed}"
    );
    let mut edits = crate::pipeline::Edits::new(ctx, &mut pending);
    crate::unwraps::reuse_unwraps(module, &mut edits, &mut analyses)?;
    assert_eq!(edits.result.ir_changed, IRStatus::Unchanged);
    Ok(())
}

#[test]
fn sccp_propagates_block_arguments_and_removes_constant_branches() -> Result<()> {
    let ctx = &mut Context::new();
    let module = parse(
        ctx,
        r#"
builtin.module @constants {
  ^module():
    builtin.func @run: builtin.function <() -> (builtin.fp64)> {
      ^entry():
        two = builtin.constant <builtin.double 2.0> : builtin.fp64;
        perry.br ^calculate(two)
      ^calculate(x: builtin.fp64):
        four = perry.binary Mul x, x : builtin.fp64;
        take = perry.compare Gt four, x : builtin.integer i1;
        perry.cond_br if take ^yes(four) else ^no(x)
      ^yes(answer: builtin.fp64):
        perry.return answer
      ^no(wrong: builtin.fp64):
        perry.return wrong
    }
}

"#,
    );
    canonicalize(module, ctx)?;
    let printed = print(ctx, module);
    for removed in [
        "perry.binary",
        "perry.compare",
        "perry.cond_br",
        "^no",
        "^calculate",
        "^yes",
    ] {
        assert!(!printed.contains(removed), "{removed} survived:\n{printed}");
    }
    assert!(printed.contains("builtin.double 4>"), "{printed}");
    Ok(())
}

#[test]
fn sccp_keeps_loop_variants_and_folds_loop_invariants() -> Result<()> {
    let ctx = &mut Context::new();
    let module = parse(
        ctx,
        r#"
builtin.module @loop {
  ^module():
    builtin.func @run: builtin.function <(builtin.fp64) -> (builtin.fp64)> {
      ^entry(n: builtin.fp64):
        zero = builtin.constant <builtin.double 0.0> : builtin.fp64;
        seven = builtin.constant <builtin.double 7.0> : builtin.fp64;
        perry.br ^header(zero, seven)
      ^header(i: builtin.fp64, invariant: builtin.fp64):
        more = perry.compare Lt i, n : builtin.integer i1;
        perry.cond_br if more ^body() else ^exit()
      ^body():
        one = builtin.constant <builtin.double 1.0> : builtin.fp64;
        next = perry.binary Add i, one : builtin.fp64;
        perry.br ^header(next, invariant)
      ^exit():
        result = perry.binary Mul invariant, seven : builtin.fp64;
        perry.return result
    }
}
"#,
    );
    canonicalize(module, ctx)?;
    let printed = print(ctx, module);
    assert!(
        printed.contains("perry.cond_br"),
        "loop was erased:\n{printed}"
    );
    assert!(
        printed.contains("perry.binary Add"),
        "induction was folded:\n{printed}"
    );
    assert!(
        !printed.contains("perry.binary Mul"),
        "invariant was not folded:\n{printed}"
    );
    assert!(printed.contains("builtin.double 49>"), "{printed}");
    Ok(())
}

/// Verify that integer folds wrap at every width and signedness, float folds preserve IEEE
/// special values, and ordered or equality comparisons with `NaN` other than `!=` fold to false.
#[test]
fn sccp_folds_scalar_constants() {
    use crate::attrs::Integral;
    let ctx = &mut Context::new();
    let limit = -(i128::MIN as f64);
    for value in [limit, f64::MAX, -f64::MAX, f64::NAN, f64::INFINITY, 0.5] {
        assert_eq!(
            Integral::of_number(value),
            None,
            "spurious interval for {value}"
        );
    }
    let wide = 9007199254740994.0;
    for (value, expected) in [
        (-limit, Integral::Bound(i128::MIN)),
        (-0.0, Integral::Bound(0)),
        (wide, Integral::Literal(9007199254740994)),
    ] {
        assert_eq!(Integral::of_number(value), Some(expected));
        assert_eq!(
            Integral::of(ctx, &FPDoubleAttr::from(value)),
            Some(expected)
        );
    }
    for width in [1, 8, 16, 32, 64] {
        for signedness in [Signedness::Signed, Signedness::Unsigned] {
            let ty = IntegerType::get(ctx, width, signedness);
            let max = if width == 64 {
                u64::MAX
            } else {
                (1u64 << width) - 1
            };
            let int = |value| IntegerAttr::new(ty, APInt::from_u64(value, bw(width as usize)));
            let low = if width > 1 && signedness == Signedness::Signed {
                1 << (width - 1)
            } else {
                0
            };
            let high = max ^ low;
            for (a, b, expected) in [
                (None, Some(low), Some(false)),
                (Some(high), None, Some(false)),
                (Some(low), None, None),
                (Some(low), Some(high), Some(true)),
            ] {
                let [lhs, rhs] = [a, b]
                    .map(|x| ConstantOp::new(ctx, Box::new(int(x.unwrap_or(0)))).get_result(ctx));
                let less = CompareOp::new(ctx, CompareKind::Lt, lhs, rhs);
                let operands = [a, b].map(|x| x.map(|n| Box::new(int(n)) as AttrObj));
                let result = less.check_fold(ctx, &operands);
                let actual = result[0]
                    .as_ref()
                    .map(|a| !a.downcast_ref::<IntegerAttr>().unwrap().value().is_zero());
                assert_eq!(actual, expected, "{signedness:?}{width}: {a:?} < {b:?}");
            }
            for (kind, lhs, rhs, expected) in [
                (BinaryKind::Add, max, 1, 0),
                (BinaryKind::Sub, 0, 1, max),
                (BinaryKind::Mul, max, 2, max - 1),
            ] {
                let folded = fold(
                    ctx,
                    |ctx, a, b| BinaryOp::new(ctx, kind, a, b),
                    int(lhs),
                    int(rhs),
                );
                assert_eq!(
                    folded
                        .downcast_ref::<IntegerAttr>()
                        .unwrap()
                        .value()
                        .to_u64(),
                    expected,
                    "{kind:?} {signedness:?}{width}"
                );
            }
        }
    }
    for (kind, lhs, rhs, expected) in [
        (BinaryKind::Mul, -0.0, 2.0, -0.0),
        (BinaryKind::Div, 1.0, 0.0, f64::INFINITY),
        (BinaryKind::Rem, -5.0, 2.0, -1.0),
    ] {
        let folded = fold(
            ctx,
            |ctx, a, b| BinaryOp::new(ctx, kind, a, b),
            FPDoubleAttr::from(lhs),
            FPDoubleAttr::from(rhs),
        );
        let value = f64::from(folded.downcast_ref::<FPDoubleAttr>().unwrap().clone());
        assert_eq!(value.to_bits(), expected.to_bits(), "{kind:?}");
    }
    for kind in [
        CompareKind::Lt,
        CompareKind::Le,
        CompareKind::Gt,
        CompareKind::Ge,
        CompareKind::Eq,
        CompareKind::Ne,
    ] {
        let nan = FPDoubleAttr::from(f64::NAN);
        let folded = fold(
            ctx,
            |ctx, a, b| CompareOp::new(ctx, kind, a, b),
            nan.clone(),
            nan,
        );
        let value = folded.downcast_ref::<IntegerAttr>().unwrap().value();
        assert_eq!(!value.is_zero(), kind == CompareKind::Ne, "{kind:?}");
    }
}

#[test]
fn local_live_intervals_match_pliron_queries_through_loops() -> Result<()> {
    for fixture in [TEMPORARY_RECORDS, LIVE_EDGES, SLOTTED_LOOP] {
        let ctx = &mut Context::new();
        let root = parse(ctx, fixture);
        let mut analyses = AnalysisManager::default();
        analyses.get_analysis::<LiveValues>(root, ctx)?;
        analyses.get_analysis::<Liveness<LivenessTq>>(root, ctx)?;
        let intervals = analyses.try_get_analysis::<LiveValues>(root).unwrap();
        let mut upstream = analyses
            .try_get_analysis_mut::<Liveness<LivenessTq>>(root)
            .unwrap();
        let mut dominance = analyses.try_get_analysis_mut::<DomInfo>(root).unwrap();
        for function in crate::aggregates::functions(root, ctx) {
            let values: Vec<_> = crate::function_values(ctx, &function);
            for op in crate::aggregates::operations(ctx, &function) {
                for &value in &values {
                    for (set, point) in [
                        (intervals.before(op), OpInsertionPoint::BeforeOperation(op)),
                        (intervals.after(op), OpInsertionPoint::AfterOperation(op)),
                    ] {
                        assert_eq!(
                            set.contains(&value),
                            upstream.is_live_at_point(ctx, &mut dominance, value, point),
                            "{value:?} at {point:?}"
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

/// Verify that cleanup reaches a fixed point over several rounds while `run_to_fixpoint`
/// asserts that every changing round strictly lowers the IR potential.
#[test]
fn cleanup_rounds_strictly_decrease_ir_potential() -> Result<()> {
    let ctx = &mut Context::new();
    let root = parse(
        ctx,
        r#"
builtin.module @cascade {
  ^module():
    builtin.func @run: builtin.function <() -> (builtin.fp64)> {
      ^entry():
        two = builtin.constant <builtin.double 2.0> : builtin.fp64;
        four = builtin.constant <builtin.double 4.0> : builtin.fp64;
        p = perry.alloc Unassigned (two, four) : perry.record <Pair { a: builtin.fp64, b: builtin.fp64 }>;
        a = perry.field_get p."a" : builtin.fp64;
        b = perry.field_get p."b" : builtin.fp64;
        take = perry.compare Lt a, b : builtin.integer i1;
        perry.cond_br if take ^yes(b) else ^no(a)
      ^yes(ans: builtin.fp64):
        perry.return ans
      ^no(fallback: builtin.fp64):
        perry.return fallback
    }
}
"#,
    );
    canonicalize(root, ctx)?;
    let printed = print(ctx, root);
    for removed in ["perry.alloc", "perry.compare", "perry.cond_br"] {
        assert!(!printed.contains(removed), "{removed} survived:\n{printed}");
    }
    assert!(crate::pipeline::optimization_statistics(root, ctx).cleanup_rounds >= 3);
    canonicalize(root, ctx)?;
    // Both cleanup phases stop after their first, unchanged round.
    assert_eq!(
        crate::pipeline::optimization_statistics(root, ctx).cleanup_rounds,
        2
    );
    Ok(())
}

#[test]
#[should_panic(expected = "non-monotonic cleanup round")]
fn fixpoint_rejects_non_monotonic_pass() {
    let ctx = &mut Context::new();
    let root = parse(ctx, &single_block(""));
    let mut passes = Passes::default();
    passes.add_pass(pass("claims-change", |_, _, _| {
        let mut result = PassResult::default();
        result.ir_changed = IRStatus::Changed;
        Ok(result)
    }));
    let _ = crate::pipeline::run_to_fixpoint(
        &mut passes,
        &mut crate::pipeline::Pending::all(root, ctx),
        root,
        ctx,
        &mut AnalysisManager::default(),
    );
}

#[test]
fn cleanup_reopens_only_the_inlined_caller() -> Result<()> {
    let ctx = &mut Context::new();
    let root = parse(
        ctx,
        r#"
builtin.module @local {
  ^module():
    builtin.func @id: builtin.function <(builtin.fp64) -> (builtin.fp64)> {
      ^entry(v: builtin.fp64):
        perry.return v
    };
    builtin.func @run: builtin.function <(builtin.fp64) -> (builtin.fp64)> {
      ^entry(v: builtin.fp64):
        result = perry.call id (v) : builtin.fp64;
        perry.return result
    };
    builtin.func @idle: builtin.function <() -> ()> {
      ^entry():
        perry.return
    }
}
"#,
    );
    let mut passes = Passes::default();
    passes.add_pass(pliron::opts::simplify_cfg::SimplifyCFGPass);
    let mut analyses = AnalysisManager::default();
    let rounds = crate::pipeline::run_to_fixpoint(
        &mut passes,
        &mut crate::pipeline::Pending::all(root, ctx),
        root,
        ctx,
        &mut analyses,
    )?;
    assert_eq!(
        function(ctx, root, "run").get_region(ctx).iter(ctx).count(),
        1
    );
    // Three initial visits, then only the rewritten caller, plus one inline pass per round.
    assert_eq!(
        analyses.pm_data().state().pass_run_count,
        3 + rounds as usize - 1 + rounds as usize
    );
    verify_operation(root, ctx)
}

#[test]
fn sharing_keeps_operand_proofs_and_redirects_calls() -> Result<()> {
    let ctx = &mut Context::new();
    let mut source = String::from("builtin.module @m { ^module():");
    for name in ["left", "right", "copy", "public"] {
        write!(source, r#"
          builtin.func @{name}: builtin.function <(builtin.fp64, builtin.fp64) -> (builtin.integer si32)> {{
            ^entry(x: builtin.fp64, y: builtin.fp64):
              n = perry.intrinsic BitOr (x, y) : builtin.integer si32;
              perry.return n
          }};"#).unwrap();
    }
    source.push_str(r#"
          builtin.func @run: builtin.function <(builtin.fp64, builtin.fp64) -> (builtin.integer si32)> {
            ^entry(x: builtin.fp64, y: builtin.fp64):
              m = perry.call left (x, y) : builtin.integer si32;
              n = perry.call copy (x, y) : builtin.integer si32;
              perry.return n
          }
    }"#);
    let module = parse(ctx, &source);
    let public = function(ctx, module, "public");
    set_exported(ctx, &public);
    for (name, position) in [("left", 0), ("right", 1), ("copy", 0), ("public", 0)] {
        let op = first::<IntrinsicOp>(ctx, &function(ctx, module, name));
        let bounds = Some((0, 10));
        let pair = crate::word::WordOperands::new(
            true,
            if position == 0 { bounds } else { None },
            if position == 1 { bounds } else { None },
        );
        op.deref_mut(ctx)
            .attributes
            .set(pliron::ident!("perry_word_operands"), pair);
        assert_eq!(
            crate::word_proof(ctx, op, position),
            crate::WordProof::FitsWord
        );
    }
    crate::sharing::share(module, ctx, &mut AnalysisManager::default())?;
    verify_operation(module, ctx)?;
    assert_eq!(crate::functions(module, ctx).len(), 4);
    let run = function(ctx, module, "run");
    let targets: Vec<_> = crate::block_operations(ctx, &run)
        .filter_map(|(_, op)| crate::calls::callee(ctx, op))
        .collect();
    assert_eq!(targets.len(), 2);
    assert_eq!(targets[0], targets[1]);
    assert!(matches!(targets[0].as_ref(), "left" | "copy"));
    assert_eq!(
        function(ctx, module, "public").get_operation(),
        public.get_operation()
    );
    let _ = function(ctx, module, "right");
    Ok(())
}

#[test]
fn rewritten_operands_discard_stale_word_proofs() -> Result<()> {
    let ctx = &mut Context::new();
    let root = parse(
        ctx,
        r#"
builtin.module @refresh { ^module():
    builtin.func @run: builtin.function <(builtin.fp64) -> (builtin.integer si32)> {
        ^entry(x: builtin.fp64):
            one = builtin.constant <builtin.double 1.0> : builtin.fp64;
            n = perry.intrinsic BitOr (one, x) : builtin.integer si32;
            perry.return n
    }
}"#,
    );
    let f = function(ctx, root, "run");
    set_exported(ctx, &f);
    let op = first::<IntrinsicOp>(ctx, &f);
    crate::conversions::annotate(root, ctx, &facts(ctx, root)?);
    let one = op.deref(ctx).get_operand(0);
    let x = op.deref(ctx).get_operand(1);
    assert_eq!(crate::word_proof(ctx, op, 0), crate::WordProof::FitsWord);
    Operation::replace_operand(op, ctx, 0, x);
    Operation::replace_operand(op, ctx, 1, one);
    verify_operation(root, ctx)?;
    crate::conversions::annotate(root, ctx, &facts(ctx, root)?);
    assert_eq!(crate::word_proof(ctx, op, 0), crate::WordProof::General);
    assert_eq!(crate::word_proof(ctx, op, 1), crate::WordProof::FitsWord);
    Ok(())
}
