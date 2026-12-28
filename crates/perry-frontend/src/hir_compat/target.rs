use crate::wit::ResourceId;

#[derive(Clone, Copy)]
pub(crate) enum Target<F> {
    Function(F),
    Constructor(ResourceId),
    Method(ResourceId, F),
    Static(ResourceId, F),
    Destructor(ResourceId, Option<F>),
}
