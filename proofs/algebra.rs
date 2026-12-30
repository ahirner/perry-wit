use crate::form::{Content, admits, alternatives, carries, every, identified, integral, joins, kind_of, refers, nullish};
verus! {
broadcast use crate::form::laws::lists;
pub(crate) open spec fn scalar(ty: Ty) -> bool { ty == Ty::NEVER || kind_of(ty).scalar() is Some }
}
