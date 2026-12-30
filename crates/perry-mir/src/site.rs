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
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.array_like()))]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: Copy, V: Copy> Instruction<T, V> {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.cross(port,wire)))]
    pub fn cross(&self, port: Wire, wire: TypeHandle) -> Option<Crossing<T, V>> {
        match self.route {
            Route::Validate(contract) => {
                let (source, target) = match port {
                    Wire::Parameter(_) | Wire::Reply => (wire, self.storage),
                    Wire::Argument(_) | Wire::Result => (self.storage, wire),
                };
                Some(Crossing {
                    port,
                    value: self.value,
                    contract,
                    source,
                    target,
                })
            }
            _ => None,
        }
    }
}

/// Both arms of a guard use the same evaluated operands.
pub struct Instruction<T, V> {
    pub storage: TypeHandle,
    pub value: V,
    pub route: Route<T>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: Copy> Decision<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.access==access, out.storage==storage, out.simulates()))]
    pub fn at(storage: TypeHandle, access: Access<T>) -> Self {
        let site = Self { storage, access };
        #[cfg(verus_keep_ghost)]
        proof_decl! { site.simulation(); }
        site
    }

    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec,open),verus_spec(out=>ensures out.value==value,out.storage==self.storage,self.permits(out.route,native),returns self.command(value,native)))]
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
