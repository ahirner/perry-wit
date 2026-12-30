/// Arithmetic on IEEE-754 doubles with ECMAScript semantics (`%` is `fmod`).
#[pliron::derive::pliron_attr(name = "perry.binary_kind", format, verifier = "succ")]
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub enum BinaryKind {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

impl BinaryKind {
    pub(crate) fn is_ring_operation(self) -> bool {
        matches!(self, Self::Add | Self::Sub | Self::Mul)
    }
}
