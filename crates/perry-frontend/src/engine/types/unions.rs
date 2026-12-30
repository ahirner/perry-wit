use super::{Ty, TyKind, TypeTable};
use perry_mir::join::Monotone;

pub(crate) fn extend(out: &mut Vec<Ty>, items: &[Ty]) {
    for i in 0..items.len() {
        let item = items[i];
        if let Err(k) = out.binary_search(&item) {
            out.insert(k, item);
        }
    }
}

impl TypeTable {
    pub(super) fn wit_option(
        &mut self,
        item: Ty,
        optional: bool,
        declared: perry_mir::Absence,
    ) -> Ty {
        let states = if optional {
            perry_mir::Absence::Undefined
        } else {
            declared
        };
        let none = match states.prefer_null() {
            perry_mir::Absent::Null => Ty::NULL,
            _ => Ty::VOID,
        };
        self.union(&[item, none])
    }

    pub(super) fn intern_alternatives(&mut self, items: &[Ty]) -> Ty {
        if items.is_empty() {
            return Ty::NEVER;
        }
        if items.len() == 1
            && !items[0].is_empty()
            && !matches!(self.kind(items[0]), TyKind::Union(_))
        {
            return items[0];
        }
        let span = self.type_list(items);
        self.intern_kind(TyKind::Union(span))
    }

    pub(crate) fn union(&mut self, members: &[Ty]) -> Ty {
        let mut flat = Vec::new();
        std::mem::swap(&mut flat, &mut self.scratch);
        flat.clear();
        for i in 0..members.len() {
            extend(&mut flat, self.alternatives(&members[i]));
        }
        let id = self.intern_alternatives(&flat);
        self.scratch = flat;
        id
    }

    fn admits(&self, wide: Ty, a: Ty) -> bool {
        let options = self.alternatives(&wide);
        let item = self.kind(a).observation(a);
        for i in 0..options.len() {
            let b = options[i];
            if item.is_subset_of(self.kind(b).observation(b)) {
                return true;
            }
        }
        false
    }

    pub(crate) fn covers(&self, wide: Ty, inputs: &[Ty]) -> bool {
        for i in 0..inputs.len() {
            if !self.admits(wide, inputs[i]) {
                return false;
            }
        }
        true
    }
}
