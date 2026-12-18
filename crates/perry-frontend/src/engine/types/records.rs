use super::{NameId, ObjectProp, Ty};
#[cfg(not(verus_keep_ghost))]
use Handles as RecordModel;

pub(crate) trait Handles: Sized {
    type Name: Copy;
    type Carrier: Copy;
    type Function: Copy;
    type Class: Copy;
}

pub(crate) type Kind<T> = super::Form<
    <T as Handles>::Name,
    <T as Handles>::Carrier,
    <T as Handles>::Function,
    <T as Handles>::Class,
>;

pub(crate) trait Join: Structure {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires pair(old(self),a,b), ensures joined(old(self),final(self),a,b,out),
    ))]
    fn join(&mut self, a: Ty, b: Ty) -> Ty;
}

pub(crate) trait Structure: RecordModel {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires self.valid(t), ensures out==self.tag(t),
    ))]
    fn inspect(&self, t: Ty) -> Kind<Self>;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires canonical(old(self)),forall|i:int| 0<=i<members.len() ==> old(self).valid(#[trigger] members@[i]),
        ensures extends(old(self),final(self)),final(self).valid(out),denotation(old(self),members@).subset_of(final(self).values(out)),
    ))]
    fn union(&mut self, members: &[Ty]) -> Ty;

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires self.valid(ty), ensures fields_of(self,ty,out),
    ))]
    fn record_fields(&self, ty: Ty) -> Option<&[ObjectProp]>;

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires self.valid(left), self.valid(right),
        ensures out == self.compatible(left, right, widen_fields),
    ))]
    fn pairable(&self, left: Ty, right: Ty, widen_fields: bool) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).valid(ty), well_formed(old(self),fields@),
        ensures extends(old(self),final(self)), final(self).valid(out), final(self).fields(out) == Some(fields@),
    ))]
    fn rebuild_record(&mut self, ty: Ty, fields: &[ObjectProp]) -> Ty;
}

#[cfg_attr(verus_keep_ghost, verus_spec(found =>
    requires forall |n:NameId| #[trigger] matches.requires((n,)),
    ensures located(fields@, matches, found),
))]
pub(super) fn field_index<F: Fn(NameId) -> bool>(
    fields: &[ObjectProp],
    position: usize,
    matches: F,
) -> Option<usize> {
    if position < fields.len() && matches(fields[position].name) {
        return Some(position);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= fields.len(), forall |n:NameId| #[trigger] matches.requires((n,)),
            forall |j:int| 0<=j<i ==> matches.ensures((#[trigger] fields@[j].name,), false),
        decreases fields.len() - i,
    ))]
    while i < fields.len() {
        if matches(fields[i].name) {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Pairing {
    Exact,
    Widen,
    Join,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires types.valid(a), types.valid(b), ensures paired(types, a, b, mode, out),
))]
pub(super) fn paired_records<T: Structure>(
    types: &T,
    a: Ty,
    b: Ty,
    mode: Pairing,
) -> Option<Vec<ObjectProp>> {
    let source = types.record_fields(a)?;
    let target = types.record_fields(b)?;
    if source.len() != target.len() {
        return None;
    }
    let mut fields = if mode == Pairing::Join {
        Vec::with_capacity(source.len())
    } else {
        Vec::new()
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant valid_pair(types,a,b,source@,target@), i <= source.len(),
            aligned(types, source@, target@, mode, fields@, i as int),
        decreases source.len() - i,
    ))]
    while i < source.len() {
        let left = source[i];
        let index = field_index(
            target,
            i,
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == (name == left.name)))]
            |name: NameId| -> bool { name == left.name },
        )?;
        let right = target[index];
        if left.optional != right.optional
            || left.readonly != right.readonly
            || !types.pairable(left.ty, right.ty, mode != Pairing::Exact)
        {
            return None;
        }
        if mode == Pairing::Join {
            fields.push(right);
        }
        i += 1;
    }
    Some(fields)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires canonical(old(types)),old(types).valid(a), old(types).valid(b),
    ensures extends(old(types),final(types)), record_bound(old(types),final(types),a,b,out),
        out.is_some() ==> covers_both(final(types),a,b,out.unwrap()),
))]
pub(super) fn join_records<T: Join>(types: &mut T, a: Ty, b: Ty) -> Option<Ty> {
    let mut fields = paired_records(types, a, b, Pairing::Join)?;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant canonical(old(types)),old(types).valid(a),old(types).valid(b),
            extends(old(types),types), merging(old(types),types,a,b,fields@,i as int),
        decreases fields.len() - i,
    ))]
    while i < fields.len() {
        let left = types.record_fields(a)?[i].ty;
        let right = fields[i].ty;
        fields[i].ty = types.join(left, right);
        proof! { assert(covers_both(types,left,right,fields@[i as int].ty)); }
        i += 1;
    }
    let built = types.rebuild_record(a, &fields);
    proof! {lift_fields(old(types),types,a,b,built);}
    Some(built)
}
