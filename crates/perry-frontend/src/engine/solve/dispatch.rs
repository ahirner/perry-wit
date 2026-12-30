use super::{
    HashMap, TemplateId, Ty,
    arithmetic::Expression,
    body::{Branch, Callee, Effect, Summary},
};
use crate::engine::relation::{Place, Register};
use perry_wit_diagnostics::{Diagnostic, Result};

pub(super) fn partition(code: &mut Vec<Summary>) -> Result<()> {
    let n = u32::try_from(code.len()).map_err(|_| Diagnostic::internal("too many templates"))?;
    if n < 2 {
        return Ok(());
    }
    let bits = u32::BITS - (n - 1).leading_zeros();
    let mut groups = HashMap::default();
    let mut branches = Vec::new();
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
                *routes = Some(known);
                continue;
            }
            let base = u32::try_from(n as usize + branches.len())
                .map_err(|_| Diagnostic::internal("too many dispatchers"))?;
            let group = (TemplateId(base), bits);
            *routes = Some(group);
            groups.insert(shape, group);
            let arity = u32::try_from(shape.0 + shape.1 as usize)
                .map_err(|_| Diagnostic::internal("callback arity"))?;
            for i in 0..bits {
                branches.push(branch(arity, shape.1, 1u32 << i, group));
            }
        }
    }
    code.append(&mut branches);
    Ok(())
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
        let target = Callee::Callback(receiver.then_some(0), Some(group));
        let result = body.call(target, args, None, None);
        body.effects.push(Effect::Copy(result, Place::Result));
    }
    body.boundary(Branch::End);
    body
}
