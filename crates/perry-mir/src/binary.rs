/// Arithmetic on IEEE-754 doubles with ECMAScript semantics (`%` is `fmod`).
#[cfg_attr(
    not(verus_keep_ghost),
    pliron::derive::pliron_attr(name = "perry.binary_kind", format, verifier = "succ")
)]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub enum BinaryKind {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

impl BinaryKind {
    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec,open),verus_spec(returns self.is_ring_operation()))]
    pub(crate) fn is_ring_operation(self) -> bool {
        matches!(self, Self::Add | Self::Sub | Self::Mul)
    }
}
