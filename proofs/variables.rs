verus! {
use crate::{Facts, LocId, Ty, form::{Content, admits, within}};
use CaptureOwner::Instance as Inside;
pub(super) closed spec fn depth(from: CaptureOwner) -> int { match from { Inside(id) => id.0 + 1, _ => 0 } }
/// A function starts inside an activation that already exists.
pub(super) closed spec fn enclosed(all: Seq<Instance>) -> bool { forall |i: int| 0 <= i < all.len() ==> depth(#[trigger] all[i].capture_owner) <= i }
pub(super) closed spec fn home(from: CaptureOwner, owner: TemplateId, all: Seq<Instance>) -> CaptureOwner
    decreases depth(from) when enclosed(all) && depth(from) <= all.len()
{
    match from { Inside(id) => if all[id.0 as int].template == owner { from } else { home(all[id.0 as int].capture_owner, owner, all) }, _ => from }
}
spec fn keeps_or_grows(before: Facts, after: Facts, loc: LocId) -> bool { after.held(loc) == before.held(loc) || exists |ty: Ty| #[trigger] after.grows(&before, loc, ty) }
/// A variable is its location: a function and the ones inside it find there what any of them wrote, whichever type `found` widens the recorded one.
proof fn reads(history: Seq<Facts>, at: spec_fn(CaptureOwner) -> LocId, all: Seq<Instance>, owner: TemplateId, body: InstanceId, writer: CaptureOwner, reader: CaptureOwner, written: Ty, found: Ty, v: Content)
    requires
        enclosed(all), body.0 < all.len(), all[body.0 as int].template != owner, admits(written, v), history.len() > 1,
        ({ let outer = all[body.0 as int].capture_owner; writer == Inside(body) && reader == outer || writer == outer && reader == Inside(body) }),
        history[1].grows(&history[0], at(home(writer, owner, all)), written),
        forall |i: int| 0 < i < history.len() ==> keeps_or_grows(history[i - 1], #[trigger] history[i], at(home(reader, owner, all))),
        within(history.last().held(at(home(reader, owner, all))), found),
    ensures admits(found, v),
    decreases history.len(),
{
    let before = history.drop_last();
    if before.len() > 1 { reads(before, at, all, owner, body, writer, reader, written, before.last().held(at(home(reader, owner, all))), v); }
}
}
