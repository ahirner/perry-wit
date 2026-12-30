use super::*;
use crate::engine::types::FuncIdentity;
use perry_input::{GlobalMember, GlobalValue, Math, PrototypeCall, Routine};

impl ModuleIndex<'_> {
    pub(super) fn install(
        &self,
        body: &mut Summary,
        types: &mut TypeTable,
        realm: Register,
        functions: &HashMap<TemplateId, Register>,
    ) {
        let define = |body: &mut Summary, types: &mut TypeTable, object, key: &str, value| {
            let name = body.scalar(types.literal(key));
            body.compute(Expression::Run(
                Routine::DefineMethod,
                object,
                Some(name),
                Some(value),
            ));
        };
        let mut namespace = None;
        for (&(owner, key), id) in &self.globals {
            let target = match owner {
                None => realm,
                Some(name) if self.globals.contains_key(&(None, name)) => {
                    functions[&self.globals[&(None, name)]]
                }
                Some(name) => match namespace {
                    Some((k, o)) if k == name => o,
                    _ => {
                        let object = body.scalar(types.literal("Object"));
                        let parent = body.compute(Expression::Run(
                            Routine::BuiltinPrototype,
                            object,
                            None,
                            None,
                        ));
                        let space = body.compute(Expression::Run(
                            Routine::ObjectCreate,
                            parent,
                            None,
                            None,
                        ));
                        define(body, types, realm, name, space);
                        namespace = Some((name, space));
                        space
                    }
                },
            };
            define(body, types, target, key, functions[id]);
        }
    }
}

impl<'h> Input<'_, 'h> {
    pub(super) fn global(&mut self, member: GlobalMember<'h>) -> Result<()> {
        let key = (member.owner, member.key);
        if (member.owner.is_none() && Classes::ERRORS.contains(&member.key))
            || self.index.globals.contains_key(&key)
        {
            return Ok(());
        }
        let id = match member.value {
            GlobalValue::Script(f) => self.index.script(f)?,
            GlobalValue::Math(op) => {
                let mut f = Input::new(self.ctx, self.types, self.index);
                let result = if matches!(op, Math::MathMin | Math::MathMax) {
                    f.signature(1, true);
                    f.extremum(op, 0)
                } else {
                    let n = op.intrinsic().arity();
                    f.signature(n, false);
                    f.body.compute(Expression::Math(
                        op,
                        (n > 0).then_some(0),
                        (n > 1).then_some(1),
                    ))
                };
                let body = f.finish();
                self.index.prepared_method(body, result)
            }
        };
        self.types.func(FuncIdentity::Static(id));
        self.index.globals.insert(key, id);
        Ok(())
    }

    pub(super) fn prototype_call(&mut self, call: PrototypeCall<'h>) -> Result<Register> {
        match call {
            PrototypeCall::Uncurry(name) => {
                let id = self.index.builtin(name)?;
                Ok(self.body.fresh(self.types.func(FuncIdentity::Fresh(id))))
            }
            PrototypeCall::Invoke(name, args) => {
                let id = self.index.builtin(name)?;
                let operands = args
                    .iter()
                    .map(|arg| self.expr(arg))
                    .collect::<Result<Vec<_>>>()?;
                Ok(self
                    .body
                    .call(Callee::Direct(id), operands, None, self.handler))
            }
            PrototypeCall::Capture(expr) => {
                let target = self.expr(expr)?;
                Ok(self.capture_call(&[target], true))
            }
        }
    }

    pub(super) fn function_method(&mut self, name: &str, count: u32) -> Register {
        let receiver = (count > 1).then_some(1);
        match name {
            "bind" => self.capture_call(&(0..count).collect::<Vec<_>>(), false),
            "apply" => self
                .body
                .callback(receiver, vec![0], (count > 2).then_some(2), None),
            "call" => self.body.callback(
                receiver,
                std::iter::once(0).chain(2..count).collect(),
                None,
                None,
            ),
            _ => unreachable!(),
        }
    }

    fn capture_call(&mut self, values: &[Register], uncurry: bool) -> Register {
        use super::super::{LocalIdx, body::Capture};
        let mut inner = Input::new(self.ctx, self.types, self.index);
        let tail = 1 + u32::from(uncurry);
        inner.signature(tail as usize + 1, true);
        let mut args = Vec::with_capacity(values.len());
        let mut receiver = uncurry.then_some(1);
        for (i, &outer) in values.iter().enumerate() {
            let local = inner.body.register();
            inner.body.environment.push(Capture {
                outer,
                inner: local,
            });
            inner.body.links.push(Link {
                address: Address::Captured(0, LocalIdx(i as u32)),
                local,
                read: true,
                write: false,
            });
            if i == 1 {
                receiver = Some(local);
            } else {
                args.push(local);
            }
        }
        let reply = inner.body.callback(receiver, args, Some(tail), None);
        let body = inner.finish();
        let id = self.index.prepared_method(body, reply);
        let at = self
            .body
            .fresh(self.types.func(FuncIdentity::Capturing(id)));
        for (i, &local) in values.iter().enumerate() {
            self.body.links.push(Link {
                address: Address::Enclose(at, LocalIdx(i as u32), false),
                local,
                read: false,
                write: true,
            });
        }
        at
    }
}
