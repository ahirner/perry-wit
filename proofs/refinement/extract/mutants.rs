use super::data::{MirOp, Operator, Relation, Sort};
use super::*;
use perry_mir::{AllocOp, CallOp, FieldGetOp, FieldOrder};
use pliron::{
    builtin::{attributes::StringAttr, op_interfaces::OneResultInterface},
    operation::Operation,
};

fn operations<O: Op>(ctx: &Context, f: &FuncOp) -> Vec<O> {
    perry_mir::operations(ctx, f)
        .into_iter()
        .filter_map(|p| Operation::get_op::<O>(p, ctx))
        .collect()
}

fn live(
    validator: &mut Validator,
    label: &str,
    text: &str,
    change: impl FnOnce(&Context, &FuncOp),
) {
    let mut c = compile(validator, text);
    let original = c.validate(validator, text);
    change(&c.lowered.ctx, &c.function);
    verify_operation(c.function.get_operation(), &c.lowered.ctx)
        .unwrap_or_else(|_| panic!("Pliron rejected the {label} mutation"));
    let changed = c.extract();
    assert_ne!(original, changed, "no target for {label}");
    assert!(!validator.accepts(&c.h, &changed), "survived {label}");
    eprintln!("Rejected live {label}");
}

type Mutation = (&'static str, fn(&mut Mir));

fn extracted(validator: &mut Validator, text: &str, cases: &[Mutation]) {
    let mut c = compile(validator, text);
    let original = c.validate(validator, text);
    let mut words = Vec::new();
    original.write(&mut words);
    for (name, change) in cases {
        let mut m = Mir::read(&mut words.iter().copied());
        change(&mut m);
        assert_ne!(original, m, "no target for {name}");
        assert!(!validator.accepts(&c.h, &m), "survived {name}");
        eprintln!("Rejected {name}");
    }
}

fn operands(m: &mut Mir) -> &mut Vec<usize> {
    let MirOp::Alloc(_, operands, _) = &mut m.body[0] else {
        panic!("missing allocation in select");
    };
    operands
}

fn join(m: &mut Mir) -> &mut Vec<data::Def> {
    m.body
        .iter_mut()
        .find_map(|op| match op {
            MirOp::Block(_, args) if !args.is_empty() => Some(args),
            _ => None,
        })
        .expect("missing block argument")
}

/// The test and both successors of the first branch.
fn branch(m: &mut Mir) -> (&mut usize, &mut usize, &mut usize) {
    m.body
        .iter_mut()
        .find_map(|op| match op {
            MirOp::CondBr(test, then, other) => Some((test, then, other)),
            _ => None,
        })
        .expect("missing branch")
}

/// The join of the first branch and the value that each arm passes to it.
fn arms(m: &mut Mir) -> [(&mut usize, &mut usize); 2] {
    let passed = m.body.iter_mut().filter_map(|op| match op {
        MirOp::Br(join, value) => Some((join, value)),
        _ => None,
    });
    (passed.take(2).collect::<Vec<_>>())
        .try_into()
        .expect("missing arm")
}

// An operation follows the record of its operands.
fn operations_of(m: &Mir) -> Vec<usize> {
    let tests = |op: &MirOp| matches!(op, MirOp::Operate(_, Operator::Truthy, _));
    (0..m.body.len())
        .filter(|&i| matches!(m.body[i], MirOp::Operate(..)) && !tests(&m.body[i]))
        .collect()
}

#[test]
#[ignore = "scripts/check.sh mutants supplies the verified executable"]
fn reject() {
    let mut v = Validator::start();
    live(&mut v, "same-typed operands", SELECT, |ctx, f| {
        let op = operations::<AllocOp>(ctx, f)[0].get_operation();
        let (a, b) = (op.deref(ctx).get_operand(0), op.deref(ctx).get_operand(1));
        Operation::replace_operand(op, ctx, 0, b);
        Operation::replace_operand(op, ctx, 1, a);
    });
    live(
        &mut v,
        "declaration order in place of insertion order",
        "export function ordered(a: boolean, b: boolean) { return { right: b, left: a }; }",
        |ctx, f| {
            operations::<AllocOp>(ctx, f)[0]
                .set_attr_perry_field_order(ctx, FieldOrder(vec![0, 1]));
        },
    );
    live(
        &mut v,
        "same-shaped receiver",
        "export function receiver(a: boolean, b: boolean) {
        const r = { left: a, right: b };
        const s = { left: b, right: a };
        return r.left;
    }",
        |ctx, f| {
            let other = operations::<AllocOp>(ctx, f)[1].get_result(ctx);
            let read = operations::<FieldGetOp>(ctx, f)[0].get_operation();
            Operation::replace_operand(read, ctx, 0, other);
        },
    );
    live(
        &mut v,
        "wrong nested field",
        "export function nested(a: boolean, b: boolean) {
        return { inner: { left: a, right: b } }.inner.left;
    }",
        |ctx, f| {
            operations::<FieldGetOp>(ctx, f)[1]
                .set_attr_perry_get_field(ctx, StringAttr::new("right".into()));
        },
    );

    live(
        &mut v,
        "another declaration with the name of a specialization",
        "function f(x: boolean) { return x; }
    function f_instance_1(x: boolean) { return false; }
    export function retargeted(x: boolean) {
        const other = f_instance_1(x);
        return f(x);
    }",
        |ctx, f| {
            let calls = operations::<CallOp>(ctx, f);
            let other = calls[0].get_attr_perry_callee(ctx).unwrap().clone();
            calls[1].set_attr_perry_callee(ctx, other);
        },
    );

    extracted(
        &mut v,
        "export function positional(a: boolean, b: boolean, unread: boolean) {
        return { left: a, right: b };
    }",
        &[
            ("permuted exported parameters", |m| {
                m.parameters.swap(0, 1);
                m.args.swap(0, 1);
            }),
            ("dropped exported parameter", |m| {
                m.parameters.pop();
                m.inputs.pop();
                m.args.pop();
            }),
        ],
    );

    extracted(
        &mut v,
        SELECT,
        &[
            ("wrong export", |m| m.symbol = usize::MAX),
            ("argument permutation", |m| m.args.swap(0, 1)),
            ("layout permutation", |m| m.layouts[0].swap(0, 1)),
            ("missing operand", |m| {
                operands(m).pop();
            }),
            ("unknown SSA operand", |m| operands(m)[1] = usize::MAX),
            ("use before definition", |m| m.body.swap(0, 1)),
            ("duplicate SSA definition", |m| m.args[1].id = m.args[0].id),
            ("invalid insertion order", |m| {
                let MirOp::Alloc(_, _, order) = &mut m.body[0] else {
                    panic!("no allocation")
                };
                order[0] = order[1];
            }),
            ("wrong projection type", |m| {
                let MirOp::FieldGet(d, _, _) = &mut m.body[1] else {
                    panic!("no projection")
                };
                d.ty = Sort::Record(0);
            }),
            ("wrong function result type", |m| m.output = Sort::Record(0)),
            ("unsupported instruction", |m| {
                m.body.insert(0, MirOp::Unsupported)
            }),
            ("ignored trailing instruction", |m| {
                m.body.push(MirOp::Unsupported)
            }),
        ],
    );
    extracted(
        &mut v,
        "export function branch(c: boolean, a: boolean, b: boolean) {
        return c ? a : b;
    }",
        &[
            ("swapped incoming arguments", |m| {
                let [(_, a), (_, b)] = arms(m);
                std::mem::swap(a, b);
            }),
            ("wrong guard", |m| {
                let other = m.args[1].id;
                *branch(m).0 = other;
            }),
            ("swapped successors", |m| {
                let (_, a, b) = branch(m);
                std::mem::swap(a, b);
            }),
            ("wrong join edge", |m| {
                let entry = m.entry;
                *arms(m)[0].0 = entry;
            }),
            ("missing block argument", |m| join(m).clear()),
            ("wrong block argument type", |m| {
                join(m)[0].ty = Sort::Record(0)
            }),
        ],
    );
    extracted(
        &mut v,
        CHOOSE,
        &[("non-dominating branch operand", |m| {
            let [(_, a), (_, b)] = arms(m);
            *b = *a;
        })],
    );
    extracted(
        &mut v,
        "export function both(a: boolean, b: boolean) { return a ? b : false; }",
        &[("wrong literal in the other arm", |m| {
            for op in &mut m.body {
                if let MirOp::Constant(_, data::Literal::Bit(b)) = op {
                    *b = !*b;
                }
            }
        })],
    );
    extracted(
        &mut v,
        "export function decided(a: boolean, b: boolean) {
        const on = true;
        return on ? a : b;
    }",
        &[("wrong arm of a constant condition", |m| {
            let Some(MirOp::Return(value)) = m.body.last_mut() else {
                panic!("missing return")
            };
            *value = m.args[1].id;
        })],
    );
    extracted(
        &mut v,
        CALLS,
        &[
            ("reordered calls", |m| {
                let calls = operations_of(m);
                m.body.swap(calls[0], calls[1]);
                m.body.swap(calls[0] - 1, calls[1] - 1);
            }),
            ("dropped call", |m| {
                let call = operations_of(m)[0];
                m.body.drain(call - 1..=call);
            }),
            ("repeated call", |m| {
                let call = operations_of(m)[0];
                let MirOp::Operate(_, operator, operand) = m.body[call] else {
                    panic!("missing call")
                };
                let fresh = data::Def {
                    id: usize::MAX,
                    ty: Sort::Opaque,
                };
                m.body
                    .insert(call + 1, MirOp::Operate(fresh, operator, operand));
            }),
            ("call outside its arm", |m| {
                let call = operations_of(m)[2];
                let hoisted: Vec<_> = m.body.drain(call - 1..=call).collect();
                let branch = (m.body.iter())
                    .position(|op| matches!(op, MirOp::CondBr(..)))
                    .expect("missing branch");
                m.body.splice(branch..branch, hoisted);
            }),
            ("wrong callee", |m| {
                let calls = operations_of(m);
                let MirOp::Operate(_, second, _) = m.body[calls[1]] else {
                    panic!("missing call")
                };
                let MirOp::Operate(_, first, _) = &mut m.body[calls[0]] else {
                    panic!("missing call")
                };
                *first = second;
            }),
            ("wrong argument", |m| {
                let calls = operations_of(m);
                let n = m.args[1].id;
                let MirOp::Alloc(_, arguments, _) = &mut m.body[calls[2] - 1] else {
                    panic!("missing arguments")
                };
                arguments[0] = n;
            }),
        ],
    );
    extracted(
        &mut v,
        "export function less(a: number) { return a < 1; }",
        &[
            ("wrong relation", |m| {
                let compare = operations_of(m)[0];
                let MirOp::Operate(_, operator, _) = &mut m.body[compare] else {
                    panic!("missing comparison")
                };
                *operator = Operator::Compare(Relation::LessEqual);
            }),
            ("wrong number", |m| {
                for op in &mut m.body {
                    if let MirOp::Constant(_, data::Literal::Number(bits)) = op {
                        *bits += 1;
                    }
                }
            }),
        ],
    );
    v.finish();
}
