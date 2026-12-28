use super::{FuncIdentity, PropertiesId, Record, Ty, TyKind, TypeTable, representation::Branch};
use perry_mir::{Absence, TypeOf, domain::Class};

pub(crate) enum Body {
    Record(Record),
    Values(Vec<TypeOf>, Option<PropertiesId>),
    Cases(Vec<Branch>),
    Functions(Vec<FuncIdentity>),
}

pub(crate) enum Storage {
    Empty(Option<Absence>),
    One(Ty, Option<Absence>),
    Composite(Box<Body>, Option<Absence>),
    General,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Need {
    Store,
    Guest(Ty),
    Wit(Ty),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Access {
    Pending,
    Direct,
    Guard(Ty),
    Validate(Ty),
}

pub(crate) struct Decision {
    pub(crate) storage: Storage,
    pub(crate) access: Access,
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures self.decided(arms@,need,free@,out)))]
    pub(crate) fn decide(&self, arms: &[Ty], need: Need, free: &[bool]) -> Decision {
        let seen = self.enclose(arms);
        let read = seen.read();
        let storage = match read.present {
            None => Storage::Empty(read.absent),
            Some(b) => {
                let single = match b.class {
                    Class::Boolean => Some(Ty::BOOLEAN),
                    Class::Int32 => Some(Ty::INT32),
                    Class::Number => Some(Ty::NUMBER),
                    Class::String => Some(Ty::STRING),
                    Class::BigInt => Some(Ty::BIGINT),
                    Class::Dynamic | Class::Open | Class::Callable | Class::Tagged => None,
                    _ => match b.refinement {
                        Some(i) => Some(Ty::from_refinement(i)),
                        None => None,
                    },
                };
                if let Some(t) = single {
                    Storage::One(t, read.absent)
                } else if let Some(body) = self.combined(b.class, arms, free) {
                    Storage::Composite(Box::new(body), read.absent)
                } else {
                    Storage::General
                }
            }
        };
        let access = match need {
            Need::Wit(t) => Access::Validate(t),
            _ if seen == perry_mir::domain::Values::EMPTY => Access::Pending,
            Need::Guest(t) if !self.covers(t, arms) => Access::Guard(t),
            _ => Access::Direct,
        };
        proof_decl! { assert(self.picks(arms@,need,free@,seen,Decision{storage,access})); }
        Decision { storage, access }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out matches Some(body) ==> self.combination(payload,arms@,free@,body),
        self.supported(payload,arms@) ==> out.is_some()
    ))]
    fn combined(&self, payload: Class, arms: &[Ty], free: &[bool]) -> Option<Body> {
        if !matches!(payload, Class::Callable | Class::Tagged | Class::Record) {
            return None;
        }
        let mut records: Vec<PropertiesId> = Vec::new();
        let mut cases: Vec<TypeOf> = Vec::new();
        let mut functions: Vec<FuncIdentity> = Vec::new();
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self.collected(payload,arms@.take(i as int),records@,cases@,functions@)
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
                (Class::Tagged | Class::Record, TyKind::Object { props, index: None }) => {
                    if !records.contains(&props) {
                        records.push(props);
                    }
                }
                (Class::Callable, TyKind::Func(f)) => functions.push(f),
                (Class::Tagged, _) => {
                    let tag = match kind {
                        TyKind::Number | TyKind::NumberLiteral(_) | TyKind::Int32 => TypeOf::Number,
                        TyKind::String | TyKind::Literal(_) => TypeOf::String,
                        TyKind::BigInt => TypeOf::BigInt,
                        TyKind::Boolean | TyKind::BooleanLiteral(_) => TypeOf::Boolean,
                        _ => return None,
                    };
                    if !cases.contains(&tag) {
                        cases.push(tag);
                    }
                }
                _ => return None,
            }
        }
        match payload {
            Class::Callable => Some(Body::Functions(functions)),
            Class::Tagged => match records.len() {
                0 => Some(Body::Values(cases, None)),
                1 => {
                    proof_decl! { assert(records@ =~= seq![records@[0]]); }
                    Some(Body::Values(cases, Some(records[0])))
                }
                _ => {
                    proof_decl! { assert(records@.contains(records@[0]) && records@.contains(records@[1])); }
                    None
                }
            },
            Class::Record => {
                proof_decl! { assert(self.collected(payload,arms@,records@,seq![],seq![])); }
                if let Some(tags) = self.disjoint_cases(&records, free) {
                    Some(Body::Cases(tags))
                } else {
                    Some(Body::Record(self.merge_records(&records)))
                }
            }
            _ => None,
        }
    }
}
