verus! {
use crate::{Facts, TemplateId, Ty, form::{Content, admits, within}};
use CaptureOwner::Instance as Inside;
pub(super) closed spec fn depth(from: CaptureOwner) -> int { match from { Inside(id) => id.0 + 1, _ => 0 } }
/// A function starts inside an activation that already exists.
pub(super) closed spec fn enclosed(all: Seq<Instance>) -> bool { forall |i: int| 0 <= i < all.len() ==> depth(#[trigger] all[i].capture_owner) <= i }
pub(super) closed spec fn home(from: CaptureOwner, owner: TemplateId, all: Seq<Instance>) -> CaptureOwner
    decreases depth(from) when enclosed(all) && depth(from) <= all.len()
{
    match from { Inside(id) => if all[id.0 as int].template == owner { from } else { home(all[id.0 as int].capture_owner, owner, all) }, _ => from }
}
pub(super) closed spec fn resolve(addr: LocalAddress, from: CaptureOwner, all: Seq<Instance>, collapsed: Option<LocId>) -> Option<LocId> {
    match (addr.storage, home(from, addr.owner, all)) {
        (LocalStorage::Module(loc), _) => Some(loc),
        (LocalStorage::Activation(i), Inside(id)) => all[id.0 as int].activation.address(i),
        (_, CaptureOwner::Template(..)) => collapsed,
        _ => None,
    }
}
spec fn keeps_or_grows(before: Facts, after: Facts, loc: LocId) -> bool { after.held(loc) == before.held(loc) || exists |ty: Ty| #[trigger] after.grows(&before, loc, ty) }
/// A read through any alias admits the write across intervening increases.
proof fn reads(history: Seq<Facts>, addr: LocalAddress, all: Seq<Instance>, collapsed: Option<LocId>, writer: CaptureOwner, reader: CaptureOwner, loc: LocId, written: Ty, found: Ty, v: Content)
    requires
        enclosed(all), depth(writer) <= all.len(), depth(reader) <= all.len(),
        admits(written, v), history.len() > 1, resolve(addr, writer, all, collapsed) == Some(loc),
        addr.storage is Module || home(writer, addr.owner, all) == home(reader, addr.owner, all),
        history[1].grows(&history[0], loc, written),
        forall |i: int| 0 < i < history.len() ==> keeps_or_grows(history[i - 1], #[trigger] history[i], loc),
        within(history.last().held(loc), found),
    ensures resolve(addr, reader, all, collapsed) == Some(loc), admits(found, v),
    decreases history.len(),
{
    let before = history.drop_last();
    if before.len() > 1 { reads(before, addr, all, collapsed, writer, reader, loc, written, before.last().held(loc), v); }
}
}
