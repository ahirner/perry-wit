use super::*;
use crate::engine::types::{IdxVec, LocalIdx};

#[derive(Clone, Copy)]
pub(super) struct LocalBinding<S = Value> {
    pub(super) slot: S,
    pub(super) writes: BindingType,
    pub(super) cell: Option<CellLayout>,
}

impl<S> LocalBinding<S> {
    pub(super) fn slot(slot: S, writes: BindingType) -> Self {
        Self {
            slot,
            writes,
            cell: None,
        }
    }
    pub(super) fn at(self, slot: Value) -> LocalBinding {
        LocalBinding {
            slot,
            writes: self.writes,
            cell: self.cell,
        }
    }
    pub(super) fn captured(self, (layout, payload): (CellLayout, TypeHandle)) -> Self {
        Self {
            writes: BindingType::plain(payload),
            cell: Some(layout),
            ..self
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Binding {
    Module(LocalBinding<TypeHandle>),
    Local(LocalBinding),
}

/// The initializer leaves each module binding's layout behind. Functions materialize
/// its address on first use and restore the layout on exit.
pub(super) struct Bindings<'s> {
    locals: &'s crate::engine::iteration::Locals<'s>,
    values: IdxVec<LocalIdx, Option<Binding>>,
    saved: Vec<(LocalIdx, Option<Binding>)>,
}

#[derive(Clone, Copy)]
pub(super) struct Scope(usize);

impl<'s> Bindings<'s> {
    pub(super) fn new(locals: &'s crate::engine::iteration::Locals<'s>) -> Self {
        Self {
            locals,
            values: locals.slots(),
            saved: Vec::new(),
        }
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
        while self.saved.len() > scope.0
            && let Some((local, previous)) = self.saved.pop()
        {
            self.values[local] = previous;
        }
    }
}
