use crate::form::{Content, admits, alternatives, carries, integral, joins, kind_of, named, refers, nullish, textual};
verus! {
broadcast use crate::form::laws::lists;
pub(crate) open spec fn scalar(ty: Ty) -> bool { ty == Ty::NEVER || kind_of(ty).scalar() is Some }
}
