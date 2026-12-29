#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binding {
    Module,
    PerIteration,
    Element,
}
