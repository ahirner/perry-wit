verus! {
impl<T> EntryPoint<T> {
    pub(crate) open spec fn runs(self, function: T) -> bool { function == self.export || self.initializer == Some(function) || self.cleanup == Some(function) }
}
}
