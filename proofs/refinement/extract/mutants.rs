use super::data::{MirOp, Sort};
use super::*;
use perry_mir::{AllocOp, FieldGetOp, FieldOrder};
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
    change(&c.ctx, &c.function);
    verify_operation(c.function.get_operation(), &c.ctx)
        .unwrap_or_else(|_| panic!("Pliron rejected the {label} mutation"));
    let changed = mir::extract(&c.ctx, &c.function, &mut c.names);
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
                let [_, _, MirOp::Br(_, a), _, MirOp::Br(_, b), ..] = &mut m.body[..] else {
                    panic!("missing conditional arms")
                };
                std::mem::swap(a, b);
            }),
            ("wrong guard", |m| {
                let MirOp::CondBr(test, _, _) = &mut m.body[0] else {
                    panic!("missing guard")
                };
                *test = m.args[1].id;
            }),
            ("swapped successors", |m| {
                let MirOp::CondBr(_, a, b) = &mut m.body[0] else {
                    panic!("missing conditional")
                };
                std::mem::swap(a, b);
            }),
            ("wrong join edge", |m| {
                let MirOp::Br(dst, _) = &mut m.body[2] else {
                    panic!("missing branch")
                };
                *dst = m.entry;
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
            let mut arms = m.body.iter_mut().filter_map(|op| match op {
                MirOp::Br(_, arg) => Some(arg),
                _ => None,
            });
            let then_value = *arms.next().expect("missing first arm");
            *arms.next().expect("missing second arm") = then_value;
        })],
    );
    extracted(
        &mut v,
        "export function both(a: boolean, b: boolean) { return a ? b : false; }",
        &[("wrong literal in the other arm", |m| {
            for op in &mut m.body {
                if let MirOp::Constant(_, value) = op {
                    *value = !*value;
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
    v.finish();
}
