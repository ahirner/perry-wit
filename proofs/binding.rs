verus! {
/// The arguments before the first array spread.
pub(super) open spec fn fixed<T>(args: Seq<T>, spread: Option<usize>) -> Seq<T> { match spread { Some(i) if i < args.len() => args.take(i as int), _ => args } }

impl Actuals<'_> {
    pub(super) open spec fn prefix(self) -> Seq<Value> { fixed(self.args@, self.spread) }
}
}
