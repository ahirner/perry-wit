use super::transfer::Element;
use super::*;
use crate::engine::relation::Flow;
use crate::engine::solve::{ExportRoot, sites::Actuals};
use crate::engine::types::TypeListId;

impl Origins {
    fn element_effect(&self, dst: OriginId, input: Provenance) -> Option<Flow<Origin>> {
        let name = |id| self.objects[id].name;
        crate::engine::solve::binding::element_effect(input, self.ids(input).map(name), dst, name)
    }
}

impl Facts {
    pub(in crate::engine::solve::origins) fn publish_element(&mut self, object: OriginId, ty: Ty) {
        let Some(&slot) = self.origins.inventories.elements.get(&object) else {
            return;
        };
        self.origins.inventories.transfer.seed(
            slot,
            Value::scalar(ty),
            &mut self.subscriptions,
            &mut self.pending,
        );
    }
}

impl Solver<'_, '_> {
    fn element_cell(&mut self, reader: InstanceId, object: OriginId) -> Option<Element> {
        let origin = &self.facts.origins.objects[object];
        self.facts.subscriptions.read(reader, Fact::Origin(object));
        if origin.visibility.exposed() {
            return None;
        }
        let array = match origin.name {
            Origin::Input(owner, Port::Parameter(i)) => *self
                .types
                .tuple_slice(self.instances[owner].args)
                .get(i as usize)?,
            Origin::Input(owner, Port::Receiver) => match self.instances[owner].receiver? {
                Receiver::Object(ty) => ty,
                _ => return None,
            },
            Origin::Alloc(_) => self.allocation_layout(object)?,
            _ => return None,
        };
        let ty = match self.types.array_storage_loc(array) {
            Some(loc) => self.facts.read_storage(reader, loc).1,
            None => self.types.listed(array)?,
        };
        if self.types.is_open(ty) || ty == Ty::BOTTOM {
            return None;
        }
        let inv = &mut self.facts.origins.inventories;
        let slot = *inv
            .elements
            .entry(object)
            .or_insert_with(|| inv.transfer.rows.push(Row::default()));
        self.facts.publish_element(object, ty);
        let mut entries = Cursor::All(self.facts.origins.objects[object].slots);
        while let Some((key, loc)) = entries.entry(&self.facts.origins.slots) {
            if !matches!(key, Selector::Absent(_))
                && key.overlaps(Member(Data, Property::Element), self.types)
            {
                let (_, ty) = self.facts.read_storage(reader, loc);
                let present = self.types.strip_nullish(ty).0;
                self.facts.publish_element(object, present);
            }
        }
        Some(Element { object, slot })
    }

    pub(in crate::engine::solve::origins) fn copied_element(
        &mut self,
        call: Actuals<'_>,
        dst: OriginId,
        raw: Value,
        base: Provenance,
    ) -> Option<Ty> {
        let write = self.facts.origins.element_effect(dst, raw.origin)?;
        let pair = call.element_write(write)?;
        for endpoint in [write.source, write.target] {
            if let Origin::Input(owner, Port::Receiver) = endpoint
                && self
                    .index
                    .view(self.instances[owner].template)
                    .captures_this
            {
                return None;
            }
        }
        if base != Provenance::one(pair.target) {
            return None;
        }
        let reader = call.site.owner;
        let source = self.element_cell(reader, pair.source)?;
        let target = if pair.source == pair.target {
            source
        } else {
            self.element_cell(reader, pair.target)?
        };
        let facts = &mut self.facts;
        facts.origins.inventories.transfer.element_type(
            call,
            write,
            Flow { source, target },
            reader,
            &mut facts.subscriptions,
            &mut facts.pending,
        )
    }
}

impl Facts {
    pub(in crate::engine::solve) fn list_root(
        &mut self,
        owner: InstanceId,
        params: TypeListId,
        returned: Provenance,
        layout: Ty,
        element: Ty,
        required: Ty,
    ) -> Option<ExportRoot> {
        let Provenance::Known(Members::One(object)) = returned else {
            return None;
        };
        let inventory = &mut self.origins.inventories;
        let slot = *inventory.elements.get(&object)?;
        let result = transfer::ListResult {
            params,
            returned,
            layout,
            element,
            required,
        };
        Some(inventory.transfer.list_root(
            owner,
            Element { object, slot },
            result,
            &mut self.subscriptions,
        ))
    }
}
