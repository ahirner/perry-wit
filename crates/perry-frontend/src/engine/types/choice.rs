use super::{Aggregate, PropertiesId, Record, Ty, TyKind, TypeTable, representation::Branch};
use crate::engine::{HashMap, types::Child};
use perry_mir::{Primitive, domain::Class, site};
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Child {
    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec,open),verus_spec(returns self.address()))]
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
pub(crate) enum Need {
    Store,
    Guest(Ty),
    Wit(Ty),
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures *out==self.registers))]
    pub(crate) fn registers(&self) -> &perry_mir::RegisterTypes {
        &self.registers
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(returns self.registers.dynamic))]
    pub(crate) fn dynamic(&self) -> pliron::r#type::TypeHandle {
        self.registers.dynamic
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
        if s.present==Storage::Typed(self.registers.dynamic) { out is None } else { out==s.absent }
    ))]
    pub(crate) fn wrapper(&self, s: &perry_mir::Carrier<Storage>) -> Option<perry_mir::Absence> {
        match s.present {
            Storage::Typed(h) if h == self.registers.dynamic => None,
            _ => s.absent,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.general(need,d)))]
    pub(crate) fn generalize(&self, need: Need, mut d: Decision) -> Decision {
        d.storage.present = Storage::Typed(self.registers.dynamic);
        if let Need::Guest(request) = need {
            d.access = Access::Guard(request);
        }
        d
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.scalar(p)))]
    pub(crate) fn primitive(&self, p: Primitive) -> pliron::r#type::TypeHandle {
        match p {
            Primitive::Boolean => self.registers.boolean,
            Primitive::String => self.registers.string,
            Primitive::BigInt => self.registers.bigint,
            Primitive::Int32 => self.registers.integer,
            Primitive::Number => self.registers.number,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures self.permits_access(arms@,need,seen,out)))]
    fn permission(&self, arms: &[Ty], seen: perry_mir::domain::Values, need: Need) -> Access {
        match need {
            Need::Wit(t) => Access::Validate(t),
            _ if seen == perry_mir::domain::Values::EMPTY => Access::Pending,
            Need::Guest(t) if !self.covers(t, arms) => Access::Guard(t),
            _ => Access::Direct,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures self.authorizes(arms@,need,out)))]
    pub(crate) fn authorization(&self, arms: &[Ty], need: Need) -> Access {
        self.permission(arms, self.enclose(arms), need)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures self.decided(arms@,need,out),
        out.storage.present matches Storage::Composite(b) ==> *b matches Body::Values(_,r) ==> r.keyed()))]
    pub(crate) fn decide(&self, arms: &[Ty], need: Need) -> Decision {
        let seen = self.enclose(arms);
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
        let access = self.permission(arms, seen, need);
        proof_decl! { assert(self.coverage(arms@,seen,storage)); }
        Decision { storage, access }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out matches Some(body) ==> self.combination(payload,arms@,body),
        out matches Some(Body::Values(_,r)) ==> r.keyed(),
        self.supported(payload,arms@) ==> out.is_some()
    ))]
    fn combined(&self, payload: Class, arms: &[Ty]) -> Option<Body> {
        let mut records: Vec<PropertiesId> = Vec::new();
        let mut cases: Vec<Primitive> = Vec::new();
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self.collected(payload,arms@.take(i as int),records@,cases@)
        ))]
        for i in 0..arms.len() {
            let item = arms[i];
            let kind = self.kind(item);
            proof_decl! {
                assert(arms@.contains(item));
            }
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
        proof_decl! { assert(self.collected(payload,arms@,records@,cases@)); }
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
