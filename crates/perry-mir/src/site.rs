use pliron::r#type::TypeHandle;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Access<T> {
    Pending,
    Direct,
    Guard(T),
    Validate(T),
}

pub struct Decision<T, H = TypeHandle> {
    pub storage: H,
    pub access: Access<T>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Extent {
    Live,
    Resume(u32),
    Snapshot,
}

impl Extent {
    pub fn array_like(self) -> bool {
        matches!(self, Self::Snapshot)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Sequence {
    Each(Extent),
    Append,
    Hole,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Route<T> {
    Native,
    Guard(T),
    General,
    Validate(T),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Wire {
    Parameter(usize),
    Result,
    Argument(usize),
    Reply,
}

/// Validation uses the declared WIT port even when the handles coincide.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Crossing<T, V> {
    pub port: Wire,
    pub value: V,
    pub contract: T,
    pub source: TypeHandle,
    pub target: TypeHandle,
}

/// Both arms of a guard use the same evaluated operands.
#[derive(Clone, Copy)]
pub struct Instruction<T, V> {
    pub storage: TypeHandle,
    pub value: V,
    pub route: Route<T>,
}

impl<T: Copy> Decision<T> {
    pub fn at(storage: TypeHandle, access: Access<T>) -> Self {
        Self { storage, access }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open), verus_spec(returns self.command(value,native)))]
    pub fn command<V>(&self, value: V, native: bool) -> Instruction<T, V> {
        let route = match self.access {
            Access::Validate(t) => Route::Validate(t),
            Access::Direct if native => Route::Native,
            Access::Guard(t) if native => Route::Guard(t),
            _ => Route::General,
        };
        Instruction {
            storage: self.storage,
            value,
            route,
        }
    }
}
