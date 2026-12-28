use super::{
    BitSet, FuncIdentity, PropertiesId, Record, Ty, TyKind, TypeTable, representation::Branch,
};
use perry_mir::{Absence, TypeOf, domain::Class};

pub(crate) enum Body {
    One(Ty),
    Record(Record),
    Values(Vec<(TypeOf, Ty)>),
    Cases(Vec<Branch>),
    Functions(Vec<FuncIdentity>),
}

pub(crate) enum Storage {
    Empty(Option<Absence>),
    Present(Body, Option<Absence>),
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
    pub(crate) fn decide(&self, arms: &[Ty], need: Need, free: &BitSet) -> Decision {
        let seen = self.enclose(arms);
        let read = seen.read();
        let storage = match read.present {
            None => Storage::Empty(read.absent),
            Some(b) => {
                let body = match b.class {
                    Class::Boolean => Some(Body::One(Ty::BOOLEAN)),
                    Class::Int32 => Some(Body::One(Ty::INT32)),
                    Class::Number => Some(Body::One(Ty::NUMBER)),
                    Class::String => Some(Body::One(Ty::STRING)),
                    Class::BigInt => Some(Body::One(Ty::BIGINT)),
                    Class::Dynamic | Class::Open => None,
                    Class::Callable | Class::Tagged => self.combined(b.class, arms, free),
                    _ => match b.refinement {
                        Some(i) => Some(Body::One(Ty::from_refinement(i))),
                        None if b.class == Class::Record => self.combined(b.class, arms, free),
                        None => None,
                    },
                };
                match body {
                    Some(body) => Storage::Present(body, read.absent),
                    None => Storage::General,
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
    fn combined(&self, payload: Class, arms: &[Ty], free: &BitSet) -> Option<Body> {
        let mut records: Vec<PropertiesId> = Vec::new();
        let mut cases: Vec<(TypeOf, Ty)> = Vec::new();
        let mut functions: Vec<FuncIdentity> = Vec::new();
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self.collected(payload,arms@.take(i as int),records@,cases@,functions@)
        ))]
        for i in 0..arms.len() {
            let item = arms[i];
            let kind = self.kind(item);
            proof_decl! {
                let ghost prefix=arms@.take(i as int);
                assert(arms@.contains(item));
            }
            if matches!(
                kind,
                TyKind::Void | TyKind::Null | TyKind::Bottom | TyKind::Never
            ) {
                continue;
            }
            match (payload, kind) {
                (Class::Record, TyKind::Object { props, index: None }) => {
                    if !records.contains(&props) {
                        records.push(props);
                    }
                }
                (Class::Callable, TyKind::Func(f)) => functions.push(f),
                (Class::Tagged, _) => {
                    let pair = match kind {
                        TyKind::Number | TyKind::NumberLiteral(_) | TyKind::Int32 => {
                            (TypeOf::Number, Ty::NUMBER)
                        }
                        TyKind::String | TyKind::Literal(_) => (TypeOf::String, Ty::STRING),
                        TyKind::BigInt => (TypeOf::BigInt, Ty::BIGINT),
                        TyKind::Boolean | TyKind::BooleanLiteral(_) => {
                            (TypeOf::Boolean, Ty::BOOLEAN)
                        }
                        TyKind::Object { index: None, .. } => (TypeOf::Object, item),
                        _ => return None,
                    };
                    proof_decl! { let ghost old_cases=cases@; assert(self.tag(item)==Some(pair)); }
                    if !insert_case(&mut cases, pair) {
                        proof_decl! {
                            let ghost q=choose |q| #[trigger] old_cases.contains(q) && q.0==pair.0 && q!=pair;
                            let ghost j=prefix.map_values(|t:Ty|self.tag(t)).index_of(Some(q));
                            let ghost t=prefix[j];
                            assert(arms@.contains(t));
                        }
                        return None;
                    }
                }
                _ => return None,
            }
        }
        match payload {
            Class::Callable => Some(Body::Functions(functions)),
            Class::Tagged => Some(Body::Values(cases)),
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

#[cfg_attr(verus_keep_ghost,verus_spec(ok =>
    requires unique(old(cases)@),
    ensures !ok ==> exists |x| #[trigger] old(cases)@.contains(x) && x.0==pair.0 && x!=pair,
        ok ==> unique(final(cases)@) && (forall |x| #[trigger] final(cases)@.contains(x) == (old(cases)@.contains(x) || x==pair))
))]
fn insert_case(cases: &mut Vec<(TypeOf, Ty)>, pair: (TypeOf, Ty)) -> bool {
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant forall |j:int| 0<=j<i ==> (#[trigger] cases@[j]).0!=pair.0))]
    for i in 0..cases.len() {
        let (tag, ty) = cases[i];
        if tag == pair.0 {
            proof_decl! { assert(cases@.contains((tag,ty))); }
            return ty == pair.1;
        }
    }
    cases.push(pair);
    true
}
