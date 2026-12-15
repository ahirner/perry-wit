use super::*;
use crate::engine::types::{IdxVec, LocalFlags, LocalIdx};

#[derive(Clone, Copy)]
pub(super) enum Binding {
    Module(LocalBinding<TypeHandle>),
    Local(LocalBinding),
}

/// The initializer leaves each module binding's layout behind. Functions materialize
/// its address on first use and restore the layout on exit.
pub(super) struct Bindings<'s> {
    locals: &'s hir_compat::Locals<'s>,
    values: IdxVec<LocalIdx, Option<Binding>>,
    saved: Vec<(LocalIdx, Option<Binding>)>,
}

#[derive(Clone, Copy)]
pub(super) struct Scope(usize);

impl<'s> Bindings<'s> {
    pub(super) fn new(locals: &'s hir_compat::Locals<'s>) -> Self {
        Self {
            locals,
            values: locals.rows.filled(None),
            saved: Vec::new(),
        }
    }

    pub(super) fn is_checked(&self, id: LocalId) -> bool {
        self.locals.is_checked(id)
    }

    pub(super) fn is_global(&self, id: LocalId) -> bool {
        self.locals
            .row(id)
            .is_some_and(|row| row.flags.contains(LocalFlags::GLOBAL_SLOT))
    }

    pub(super) fn get(&self, id: LocalId) -> Option<Binding> {
        self.values[self.locals.index(id)?]
    }

    pub(super) fn declare_global(
        &mut self,
        id: LocalId,
        layout: LocalBinding<TypeHandle>,
    ) -> Result<()> {
        let local = self.index(id)?;
        self.values[local] = Some(Binding::Module(layout));
        Ok(())
    }

    fn index(&self, id: LocalId) -> Result<LocalIdx> {
        self.locals
            .index(id)
            .ok_or_else(|| internal!("binding of unindexed local {id}"))
    }

    pub(super) fn insert(&mut self, id: LocalId, value: LocalBinding) -> Result<()> {
        let local = self.index(id)?;
        let previous = self.values[local].replace(Binding::Local(value));
        self.saved.push((local, previous));
        Ok(())
    }

    pub(super) fn scope(&self) -> Scope {
        Scope(self.saved.len())
    }

    pub(super) fn restore(&mut self, scope: Scope) {
        for (local, previous) in self.saved.drain(scope.0..).rev() {
            self.values[local] = previous;
        }
    }
}
