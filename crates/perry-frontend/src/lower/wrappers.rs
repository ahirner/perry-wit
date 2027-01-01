//! Async host and promise adapters shared across function bodies.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Wrapper<'s> {
    Host {
        binding: &'s str,
        signature: TypedHandle<FunctionType>,
        result: TypeHandle,
    },
    Promise {
        source: TypeHandle,
        target: TypeHandle,
        action: Adoption,
    },
}

pub(super) enum Definition {
    Reuse(Identifier),
    Emit(Identifier),
}

pub(super) struct Wrappers<'s> {
    op: ModuleOp,
    names: HashMap<Wrapper<'s>, Identifier>,
    next_host: usize,
    next_promise: usize,
}

impl<'s> Wrappers<'s> {
    pub(super) fn new(op: ModuleOp) -> Self {
        Self {
            op,
            names: HashMap::new(),
            next_host: 0,
            next_promise: 0,
        }
    }

    /// Reserve the name before lowering a body that can itself need another wrapper.
    pub(super) fn reserve(
        &mut self,
        functions: &Definitions<'_>,
        wrapper: Wrapper<'s>,
    ) -> Result<Definition> {
        use std::collections::hash_map::Entry;
        let vacant = match self.names.entry(wrapper) {
            Entry::Occupied(entry) => return Ok(Definition::Reuse(entry.get().clone())),
            Entry::Vacant(entry) => entry,
        };
        let (prefix, next) = match wrapper {
            Wrapper::Host { .. } => ("perry_host_wrapper", &mut self.next_host),
            Wrapper::Promise { .. } => ("perry_promise_coerce", &mut self.next_promise),
        };
        loop {
            let name = format!("{prefix}_{next}");
            *next += 1;
            if !functions
                .named
                .values()
                .any(|signature| signature.name.as_ref() == name)
            {
                let symbol = identifier(&name)?;
                vacant.insert(symbol.clone());
                return Ok(Definition::Emit(symbol));
            }
        }
    }

    pub(super) fn define(&self, ctx: &mut Context, body: FuncOp) {
        self.op.append_operation(ctx, body.get_operation(), 0);
    }
}
