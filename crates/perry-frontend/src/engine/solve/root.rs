use super::{
    Slot,
    member::{Key, Member, Port},
    property::{Part, Property},
};
use crate::engine::types::{Aggregate, Body, InstanceId, Site, Storage, Ty, TypeListId};
use perry_mir::{
    Carrier,
    site::{Action, Instruction},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Addressing {
    Fields,
    Elements,
    General,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Addressing {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==addressing(*s)))]
    pub(super) fn for_storage(s: &Carrier<Storage>) -> Self {
        if s.absent.is_some() {
            return Self::General;
        }
        match &s.present {
            Storage::Fixed(Aggregate::Record(_)) => Self::Fields,
            Storage::Fixed(Aggregate::Tuple(_) | Aggregate::Array(_)) => Self::Elements,
            Storage::Composite(b) => match &**b {
                Body::List(_) => Self::Elements,
                Body::Values(tags, _) if tags.is_empty() => Self::Fields,
                _ => Self::General,
            },
            _ => Self::General,
        }
    }
}

pub(super) struct RegisterPlan {
    pub(super) site: Site,
    pub(super) addressing: Addressing,
}

pub(super) struct MemberInstruction {
    pub(super) reference: super::member::Reference,
    pub(super) command: Instruction<Ty, Slot, Key<Slot>>,
}

#[derive(Clone, Copy)]
pub(super) struct Contract {
    pub(super) params: TypeListId,
    pub(super) result: Ty,
}

pub(super) enum Conversion {
    Identity,
    Adapt,
}

pub(super) struct FramePlan {
    pub(super) owner: InstanceId,
    pub(super) registers: Vec<RegisterPlan>,
    pub(super) captures: Vec<perry_mir::capture::Capture>,
    pub(super) result: Instruction<Ty, Slot, ()>,
    pub(super) boundary: Option<(TypeListId, Conversion)>,
}

impl FramePlan {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires m.base<self.registers@.len(),m.receiver<self.registers@.len(),
        ensures self.addresses(m,out)))]
    pub(super) fn member(&self, m: Member) -> MemberInstruction {
        let r = m.bind(self.owner);
        let at = r.storage();
        let receiver = &self.registers[at.0.1 as usize];
        let direct = m.base == m.receiver
            && matches!(m.part, Part::Data)
            && match (receiver.addressing, m.key) {
                (Addressing::Fields, Key::Fixed(Property::Field(_))) => true,
                (Addressing::Elements, Key::Fixed(Property::Item(_))) => true,
                _ => false,
            };
        let action = match r.port {
            Port::Read(_) => Action::Get(r.key),
            Port::Write(v) => Action::Set(r.key, v),
        };
        MemberInstruction {
            reference: r,
            command: receiver.site.command(at, action, direct),
        }
    }
}
