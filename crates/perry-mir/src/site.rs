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
    Has(K),
    Delete(K),
    Same(V),
    Cast,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Operation<V, K> {
    FieldGet(V, K),
    FieldSet(V, K, V),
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
        let route = match self.access {
            Access::Validate(t) => Route::Validate(t),
            Access::Direct if native => Route::Native,
            Access::Guard(t) if native => Route::Guard(t),
            _ => Route::General,
        };
        let operation = match action {
            Action::Get(k) => Operation::FieldGet(base, k),
            Action::Set(k, v) => Operation::FieldSet(base, k, v),
            Action::Has(k) => Operation::FieldPresent(base, k),
            Action::Delete(k) => Operation::FieldDelete(base, k),
            Action::Same(other) => Operation::Compare(base, other),
            Action::Cast => Operation::Alias(base),
        };
        Instruction {
            storage: self.storage,
            operation,
            route,
        }
    }
}
