//! Local writes in lexical regions and their selected callees.
use super::*;
use std::collections::HashSet;

pub(crate) enum Write {
    Properties,
    Reentry,
}

impl Write {
    fn invalidate(self, guards: &mut crate::narrowing::Guards, locals: &crate::hir_compat::Locals) {
        match self {
            Self::Properties => guards.write_property(),
            Self::Reentry => guards.reenter(locals),
        }
    }
}

pub(crate) enum CallWrites {
    Body(InstanceId),
    Invalidates(Write),
    None,
}

impl SiteEntry {
    pub(crate) fn call_writes(
        &self,
        expr: Option<&Expr>,
        expressions: &super::super::plans::Expressions,
    ) -> CallWrites {
        use SiteResolution::*;
        match self.resolution {
            Some(Call(call)) => match call.callee() {
                Some(FunctionTarget::Direct(id) | FunctionTarget::Closure(id)) => {
                    CallWrites::Body(id)
                }
                Some(_) => CallWrites::Invalidates(Write::Reentry),
                None => CallWrites::None,
            },
            Some(ReadMember(id) | WriteMember(id) | Callback { target: id }) => {
                CallWrites::Body(id)
            }
            Some(
                DynamicMember(_)
                | UpdateMember { .. }
                | ResourceCall(_)
                | ClassNew(_)
                | PromiseNew { .. },
            ) => CallWrites::Invalidates(Write::Reentry),
            _ if expr.is_some_and(|expr| {
                crate::source::SourceCall::of(expr).is_some()
                    || matches!(expr, Expr::New { .. })
                        && matches!(
                            expressions.wit_member(expr),
                            Some(crate::wit::BoundMember::Static(_))
                        )
                    || matches!(expr, Expr::Await(..) | Expr::ReflectSet { .. })
                    || crate::hir_compat::super_method(expr).is_some()
            }) =>
            {
                CallWrites::Invalidates(Write::Reentry)
            }
            _ if expr.is_some_and(crate::narrowing::writes_property) => {
                CallWrites::Invalidates(Write::Properties)
            }
            _ => CallWrites::None,
        }
    }
}

impl<'h> Solver<'h, '_> {
    pub(super) fn invalidate_call(&self, s: &mut EvalState<'h>, expr: &'h Expr) {
        if s.guards.depth() == 0 {
            return;
        }
        let entry = self
            .index
            .expressions
            .index(expr)
            .and_then(|i| self.state.inst_sites[s.inst].get(i))
            .copied()
            .unwrap_or_default();
        let writes = entry.call_writes(Some(expr), &self.index.expressions);
        self.state
            .invalidate_call(self.index, writes, &mut s.guards);
    }

    pub(super) fn invalidate_writes(
        &self,
        s: &mut EvalState<'h>,
        body: &'h [Stmt],
        expressions: impl IntoIterator<Item = &'h Expr>,
    ) {
        self.state
            .invalidate_writes(self.index, s.inst, body, expressions, &mut s.guards);
    }
}

impl<'h> Inference<'h> {
    pub(crate) fn invalidate_call(
        &self,
        index: &ModuleIndex<'h>,
        writes: CallWrites,
        guards: &mut Guards<'h>,
    ) {
        match writes {
            CallWrites::None => {}
            CallWrites::Invalidates(write) => write.invalidate(guards, &index.locals),
            CallWrites::Body(id) => {
                let view = index.view(self.instances[id].template);
                self.invalidate_writes(
                    index,
                    id,
                    view.body,
                    view.params.iter().filter_map(|p| p.default.as_ref()),
                    guards,
                );
            }
        }
    }

    pub(crate) fn invalidate_writes(
        &self,
        index: &ModuleIndex<'h>,
        owner: InstanceId,
        body: &'h [Stmt],
        expressions: impl IntoIterator<Item = &'h Expr>,
        guards: &mut Guards<'h>,
    ) {
        if guards.depth() == 0 {
            return;
        }
        let mut pending = Vec::new();
        index
            .regions
            .of(&index.expressions, body, expressions, &mut |region| {
                pending.push((owner, region))
            });
        let mut visited = HashSet::new();
        while let Some((owner, region)) = pending.pop() {
            if !visited.insert((owner, region)) {
                continue;
            }
            let indexed = &index.source_regions[region];
            let events = &index.events;
            let boundary =
                |site| events.partition_point(|&(key, _)| key < (indexed.template, site));
            for &((_, site), expr) in
                &events[boundary(indexed.sites.start)..boundary(indexed.sites.end)]
            {
                match expr {
                    Expr::LocalSet(id, _) | Expr::Update { id, .. } => guards.assign(*id),
                    _ => {
                        let entry = self.inst_sites[owner]
                            .get(site)
                            .copied()
                            .unwrap_or_default();
                        if let CallWrites::Invalidates(effect) =
                            entry.call_writes(Some(expr), &index.expressions)
                        {
                            effect.invalidate(guards, &index.locals);
                        }
                    }
                }
            }
            for (_, entry) in self.inst_sites[owner].range(indexed.sites.clone()) {
                match entry.call_writes(None, &index.expressions) {
                    CallWrites::None => {}
                    CallWrites::Invalidates(effect) => effect.invalidate(guards, &index.locals),
                    CallWrites::Body(id) => {
                        let view = index.view(self.instances[id].template);
                        index.regions.of(
                            &index.expressions,
                            view.body,
                            view.params.iter().filter_map(|p| p.default.as_ref()),
                            &mut |region| pending.push((id, region)),
                        );
                    }
                }
            }
        }
    }
}
