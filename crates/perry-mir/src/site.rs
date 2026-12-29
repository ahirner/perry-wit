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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Action<V, K> {
    Get(K),
    Set(K, V),
    ReflectSet(V, K, V),
    ReflectGet(V, K),
    Has(K),
    Delete(K),
    Same(V),
    Cast,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Sequence {
    Iterate,
    Append,
    Spread,
    Hole,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Operation<V, K> {
    Sequence(V, Sequence, V),
    FieldGet(V, K),
    FieldSet(V, K, V),
    ReflectSet(V, V, K, V),
    ReflectGet(V, V, K),
    FieldPresent(V, K),
    FieldDelete(V, K),
    Compare(V, V),
    Alias(V),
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
impl<T: Copy, V: Copy> Instruction<T, V, ()> {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.cross(port,wire)))]
    pub fn cross(&self, port: Wire, wire: TypeHandle) -> Option<Crossing<T, V>> {
        match (self.operation, self.route) {
            (Operation::Alias(value), Route::Validate(contract)) => {
                let (source, target) = match port {
                    Wire::Parameter(_) => (wire, self.storage),
                    Wire::Result => (self.storage, wire),
                };
                Some(Crossing {
                    port,
                    value,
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
pub struct Instruction<T, V, K> {
    pub storage: TypeHandle,
    pub operation: Operation<V, K>,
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

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.command(base,action,native)))]
    pub fn command<V, K>(
        &self,
        base: V,
        action: Action<V, K>,
        native: bool,
    ) -> Instruction<T, V, K> {
        let operation = match action {
            Action::Get(k) => Operation::FieldGet(base, k),
            Action::Set(k, v) => Operation::FieldSet(base, k, v),
            Action::ReflectSet(target, k, v) => Operation::ReflectSet(target, base, k, v),
            Action::ReflectGet(receiver, k) => Operation::ReflectGet(base, receiver, k),
            Action::Has(k) => Operation::FieldPresent(base, k),
            Action::Delete(k) => Operation::FieldDelete(base, k),
            Action::Same(other) => Operation::Compare(base, other),
            Action::Cast => Operation::Alias(base),
        };
        self.issue(operation, native)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(out=>ensures out.operation==operation,out.storage==self.storage,returns self.issue(operation,native)))]
    pub fn issue<V, K>(&self, operation: Operation<V, K>, native: bool) -> Instruction<T, V, K> {
        let route = match self.access {
            Access::Validate(t) => Route::Validate(t),
            Access::Direct if native => Route::Native,
            Access::Guard(t) if native => Route::Guard(t),
            _ => Route::General,
        };
        Instruction {
            storage: self.storage,
            operation,
            route,
        }
    }
}
