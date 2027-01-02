use super::{TypeHandle, Value};

pub(super) struct Allocation {
    pub(super) values: Vec<Value>,
    pub(super) order: Vec<u32>,
}

impl Allocation {
    pub(super) fn new(width: usize) -> Self {
        Self {
            values: Vec::with_capacity(width),
            order: vec![0; width],
        }
    }

    pub(super) fn push(&mut self, rank: usize, value: Value) -> Option<()> {
        let slot = u32::try_from(self.values.len()).ok()?;
        let destination = self.order.get_mut(rank)?;
        *destination = slot;
        self.values.push(value);
        Some(())
    }
}

pub(super) enum Operand {
    Omitted,
    Pending,
    Written(Value),
}

pub(super) struct Destination {
    slot: u32,
    pub(super) ty: TypeHandle,
}

impl Destination {
    pub(super) fn reserve(
        fields: &mut [(TypeHandle, Operand)],
        order: &mut Vec<u32>,
        index: usize,
    ) -> Option<Self> {
        let slot = u32::try_from(index).ok()?;
        let (ty, operand) = fields.get_mut(index)?;
        if matches!(operand, Operand::Omitted) {
            *operand = Operand::Pending;
            order.push(slot);
        }
        Some(Self { slot, ty: *ty })
    }

    pub(super) fn write(self, fields: &mut [(TypeHandle, Operand)], value: Value) -> Option<()> {
        let (_, operand) = fields.get_mut(self.slot as usize)?;
        *operand = Operand::Written(value);
        Some(())
    }
}
