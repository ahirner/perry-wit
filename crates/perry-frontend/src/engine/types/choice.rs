use super::{Aggregate, PropertiesId, Record, Ty, TyKind, TypeTable, representation::Branch};
use crate::engine::{HashMap, types::Child};
use perry_mir::{
    Primitive,
    domain::{Class, Values},
    site,
};
pub(crate) type Decision = site::Decision<Ty, perry_mir::Carrier<Storage>>;
pub(crate) type Site = site::Decision<Ty>;
pub(crate) type Access = site::Access<Ty>;
pub(crate) enum Storage {
    Typed(pliron::r#type::TypeHandle),
    Fixed(Aggregate),
    Promise(Ty, Ty),
    Composite(Box<Body>),
    Projected(Child),
}

pub(crate) enum Checked {
    Fixed,
    Projected(Box<Body>),
}

pub(crate) type Recipes = HashMap<((u32, u32), u64), Option<Checked>>;

impl Child {
    pub(crate) fn address(self) -> ((u32, u32), u64) {
        (self.origin.0, self.ty.0 as u64)
    }
}

pub(crate) enum Body {
    List(super::Cell),
    Promise(super::Cell),
    Values(Vec<Primitive>, Record),
    Cases(Vec<Branch>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Need {
    Store,
    Guest(Ty),
    Wit(Ty),
}

impl TypeTable {
    pub(crate) fn registers(&self) -> &perry_mir::RegisterTypes {
        &self.registers
    }

    pub(crate) fn dynamic(&self) -> pliron::r#type::TypeHandle {
        self.registers.dynamic
    }

    pub(crate) fn wrapper(&self, s: &perry_mir::Carrier<Storage>) -> Option<perry_mir::Absence> {
        match s.present {
            Storage::Typed(h) if h == self.registers.dynamic => None,
            _ => s.absent,
        }
    }

    pub(crate) fn generalize(&self, need: Need, mut d: Decision) -> Decision {
        d.storage.present = Storage::Typed(self.registers.dynamic);
        if let Need::Guest(request) = need {
            d.access = Access::Guard(request);
        }
        d
    }

    pub(crate) fn primitive(&self, p: Primitive) -> pliron::r#type::TypeHandle {
        match p {
            Primitive::Boolean => self.registers.boolean,
            Primitive::String => self.registers.string,
            Primitive::BigInt => self.registers.bigint,
            Primitive::Int32 => self.registers.integer,
            Primitive::Number => self.registers.number,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(out=>ensures
        self.envelope(arms@,arms@.len() as int,out.0),
        out.1==match need {
            Need::Wit(t)=>Access::Validate(t),
            _ if forall |i:int| 0<=i<arms@.len() ==> self.bound(#[trigger] arms@[i])==Values::EMPTY => Access::Pending,
            Need::Guest(t) if !self.includes(t,arms@,arms@.len() as int)=>Access::Guard(t),
            _=>Access::Direct,
        }
    ))]
    pub(crate) fn authorization(&self, arms: &[Ty], need: Need) -> (Values, Access) {
        let seen = self.enclose(arms);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            crate::domain::bottom();
            assert(crate::join::Order::le(seen,Values::EMPTY)==(seen==Values::EMPTY));
        }
        let access = match need {
            Need::Wit(t) => Access::Validate(t),
            _ if seen == Values::EMPTY => Access::Pending,
            Need::Guest(t) if !self.covers(t, arms) => Access::Guard(t),
            _ => Access::Direct,
        };
        (seen, access)
    }

    pub(crate) fn decide(&self, arms: &[Ty], need: Need) -> Decision {
        let (seen, access) = self.authorization(arms, need);
        let read = seen.read();
        let types = self.registers;
        let present = match read.present {
            None => Storage::Typed(types.never),
            Some(b) => match (b.class, b.refinement) {
                (Class::Scalar(p), _) => Storage::Typed(self.primitive(p)),
                (Class::Open | Class::Dynamic | Class::Callable, _) => {
                    Storage::Typed(types.dynamic)
                }
                (Class::Tagged, _) | (Class::Record, None) => match self.combined(b.class, arms) {
                    Some(body) => Storage::Composite(Box::new(body)),
                    None => Storage::Typed(types.dynamic),
                },
                (_, Some(i)) => match self.kind(Ty::from_refinement(i)) {
                    TyKind::Promise(value, reason) => Storage::Promise(value, reason),
                    TyKind::Native(h) => Storage::Typed(h),
                    TyKind::Regex(_) => Storage::Typed(types.regex),
                    TyKind::BoxedReason => Storage::Typed(types.exception),
                    TyKind::Fixed(shape) => Storage::Fixed(shape),
                    _ => Storage::Typed(types.dynamic),
                },
                _ => Storage::Typed(types.dynamic),
            },
        };
        let storage = perry_mir::Carrier {
            present,
            absent: read.absent,
        };
        Decision { storage, access }
    }

    fn combined(&self, payload: Class, arms: &[Ty]) -> Option<Body> {
        let mut records: Vec<PropertiesId> = Vec::new();
        let mut cases: Vec<Primitive> = Vec::new();
        for i in 0..arms.len() {
            let item = arms[i];
            let kind = self.kind(item);
            if matches!(
                kind,
                TyKind::Void | TyKind::Null | TyKind::Bottom | TyKind::Never
            ) {
                continue;
            }
            match (payload, kind) {
                (Class::Tagged | Class::Record, TyKind::Fixed(Aggregate::Record(props))) => {
                    if !records.contains(&props) {
                        records.push(props);
                    }
                }
                (Class::Tagged, _) => {
                    let Class::Scalar(p) = kind.observation(item).present?.class else {
                        return None;
                    };
                    let tag = match p {
                        Primitive::Int32 => Primitive::Number,
                        _ => p,
                    };
                    if !cases.contains(&tag) {
                        cases.push(tag);
                    }
                }
                _ => return None,
            }
        }
        match payload {
            Class::Tagged | Class::Record => {
                if payload == Class::Record {
                    if let Some(tags) = self.disjoint_cases(&records) {
                        return Some(Body::Cases(tags));
                    }
                }
                Some(Body::Values(cases, self.merge_records(&records)))
            }
            _ => None,
        }
    }
}
