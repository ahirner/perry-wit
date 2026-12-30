use super::{
    HashMap, TemplateId, Ty,
    arithmetic::Expression,
    body::{Branch, Callee, Effect, Receiver, Routes, Summary},
};
use crate::engine::relation::{Place, Register};
use perry_wit_diagnostics::{Diagnostic, Result};

pub(super) fn partition(
    code: &mut Vec<Summary>,
    types: &mut super::TypeTable,
) -> Result<Option<TemplateId>> {
    let n = u32::try_from(code.len()).map_err(|_| Diagnostic::internal("too many templates"))?;
    if !code.iter().any(|b| {
        b.calls
            .iter()
            .any(|c| !matches!(c.callee, Callee::Direct(_)))
    }) {
        return Ok(None);
    }
    let bits = u32::BITS - (n - 1).leading_zeros();
    let mut groups = HashMap::default();
    let mut branches = vec![rejection(types)];
    for body in code.iter_mut() {
        for call in &mut body.calls {
            let Callee::Callback(receiver, routes) = &mut call.callee else {
                continue;
            };
            if call.spread.is_some() {
                continue;
            }
            let shape = (call.arguments.len(), receiver.is_some());
            if let Some(&known) = groups.get(&shape) {
                routes.split = Some(known);
                continue;
            }
            let base = u32::try_from(n as usize + branches.len())
                .map_err(|_| Diagnostic::internal("too many dispatchers"))?;
            let group = (TemplateId(base), bits);
            routes.split = Some(group);
            groups.insert(shape, group);
            let arity = u32::try_from(shape.0 + shape.1 as usize)
                .map_err(|_| Diagnostic::internal("callback arity"))?;
            for i in 0..bits {
                branches.push(branch(arity, shape.1, 1u32 << i, group));
            }
        }
    }
    code.append(&mut branches);
    Ok(Some(TemplateId(n)))
}
fn branch(arity: Register, receiver: bool, mask: u32, group: (TemplateId, u32)) -> Summary {
    let mut body = Summary {
        arity,
        receives_this: receiver,
        dispatches: true,
        requests: vec![Ty::OPEN; arity as usize],
        ..Default::default()
    };
    let function = receiver as Register;
    let matches = body.compute(Expression::FunctionCase(function, mask));
    for yes in [true, false] {
        body.boundary(if yes {
            Branch::If(matches)
        } else {
            Branch::Else
        });
        let selected = body.register();
        body.effects
            .push(Effect::Callable(function, selected, Some((mask, yes))));
        let args = std::iter::once(selected)
            .chain(function + 1..arity)
            .collect();
        let target = Callee::Callback(
            receiver.then_some(0),
            Routes {
                check: None,
                split: Some(group),
            },
        );
        let result = body.call(target, args, None, None);
        body.effects.push(Effect::Copy(result, Place::Result));
    }
    body.boundary(Branch::End);
    body
}

fn rejection(types: &mut super::TypeTable) -> Summary {
    let mut body = Summary::default();
    let name = body.scalar(types.literal("TypeError"));
    let message = body.scalar(types.literal("callee is not a function"));
    let error = body.compute(Expression::Run(
        perry_input::Routine::NewError,
        name,
        Some(message),
        None,
    ));
    body.effects
        .push(Effect::Copy(error, Place::Exception(None)));
    body
}

pub(super) fn guarded_member(
    types: &mut super::TypeTable,
    arity: Register,
    arms: &[(Receiver, TemplateId)],
    property: TemplateId,
) -> Option<Summary> {
    use super::arithmetic::{Operands, Yield};
    use perry_input::Routine;
    let mut body = Summary::default();
    let mut depth = 0;
    for &(receiver, target) in arms {
        if matches!(receiver, Receiver::Native(_)) {
            continue;
        }
        if depth == 0 {
            body.arity = arity;
            body.requests.resize(arity as usize, Ty::OPEN);
        }
        let test = match receiver {
            Receiver::Typed => body.compute(Expression::Service(
                perry_mir::Intrinsic::JsonIsTypedArray,
                Operands::One([0]),
                Yield::Fixed(Ty::BOOLEAN),
            )),
            Receiver::Array => body.compute(Expression::Run(Routine::ArrayIsArray, 0, None, None)),
            Receiver::Branded(_, name) => {
                let name = body.scalar(name);
                body.compute(Expression::Service(
                    perry_mir::Intrinsic::JsonHasBrand,
                    Operands::Two([0, name]),
                    Yield::Fixed(Ty::BOOLEAN),
                ))
            }
            Receiver::Text => {
                let ty = body.compute(Expression::Run(Routine::TypeOf, 0, None, None));
                let text = body.scalar(types.literal("string"));
                body.compute(Expression::Compare(perry_hir::ir::CompareOp::Eq, ty, text))
            }
            _ => continue,
        };
        body.boundary(Branch::If(test));
        forward(&mut body, target);
        body.boundary(Branch::Else);
        depth += 1;
    }
    if depth == 0 {
        return None;
    }
    forward(&mut body, property);
    for _ in 0..depth {
        body.boundary(Branch::End);
    }
    Some(body)
}

fn forward(body: &mut Summary, target: TemplateId) {
    let result = body.call(
        Callee::Direct(target),
        (0..body.arity).collect(),
        None,
        None,
    );
    body.effects.push(Effect::Copy(result, Place::Result));
}
