use super::{BitSet, FuncIdentity, PropertiesId, Record, Ty, TyKind, TypeTable, VariantCase};
use perry_mir::{
    Absence, TypeOf,
    domain::{Layout, Payload},
};

pub(crate) enum Body {
    One(Ty),
    Record(Record),
    Values(Vec<(TypeOf, Ty)>),
    Result([Option<Ty>; 2]),
    Variants(Vec<VariantCase>),
    Functions(Vec<FuncIdentity>),
}

pub(crate) struct UnionPlan {
    pub(crate) body: Body,
    pub(crate) absent: Option<Absence>,
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        exists |v:Values,l:Layout| self.envelope(arms@,v) && v.stores(l) && self.chosen(arms@,free@,l,out)
    ))]
    pub(crate) fn plan(&self, arms: &[Ty], free: &BitSet) -> UnionPlan {
        let general = UnionPlan {
            body: Body::One(Ty::DYNAMIC),
            absent: None,
        };
        let (payload, absent) = match self.representation(arms) {
            Layout::Pending => {
                return UnionPlan {
                    body: Body::One(Ty::NEVER),
                    absent: None,
                };
            }
            Layout::General => return general,
            Layout::Absent(a) => {
                return UnionPlan {
                    body: Body::One(Ty::NEVER),
                    absent: Some(a),
                };
            }
            Layout::Present(payload, absent) => (payload, absent),
        };
        let body = match payload {
            Payload::Boolean => Body::One(Ty::BOOLEAN),
            Payload::Int32 => Body::One(Ty::INT32),
            Payload::Number => Body::One(Ty::NUMBER),
            Payload::String => Body::One(Ty::STRING),
            Payload::BigInt => Body::One(Ty::BIGINT),
            Payload::Exact(id) => Body::One(Ty::from_refinement(id)),
            Payload::Shared => return general,
            kind => {
                let Some(body) = self.combined(kind, arms, free) else {
                    return general;
                };
                body
            }
        };
        UnionPlan { body, absent }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out matches Some(body) ==> self.combination(payload,arms@,free@,body),
        self.supported(payload,arms@,free@) ==> out.is_some()
    ))]
    fn combined(&self, payload: Payload, arms: &[Ty], free: &BitSet) -> Option<Body> {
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
                let ghost next=arms@.take(i+1);
                assert(next =~= prefix.push(item));
                assert(arms@.contains(item));
                assert(next.contains(item));
                assert forall |p| #[trigger] cases@.contains(p) implies exists |t| #[trigger] next.contains(t) && self.tag(t)==Some(p) by {
                    let ghost t=choose |t| #[trigger] prefix.contains(t) && self.tag(t)==Some(p);
                    assert(next.contains(t));
                }
                assert forall |p| #[trigger] records@.contains(p) implies exists |t| #[trigger] next.contains(t) && self.form(t)==(TyKind::Object{props:p,index:None}) by {
                    let ghost t=choose |t| #[trigger] prefix.contains(t) && self.form(t)==(TyKind::Object{props:p,index:None});
                    assert(next.contains(t));
                }
            }
            if matches!(
                kind,
                TyKind::Void | TyKind::Null | TyKind::Bottom | TyKind::Never
            ) {
                continue;
            }
            match (payload, kind) {
                (Payload::Records, TyKind::Object { props, index: None }) => {
                    if !records.contains(&props) {
                        records.push(props);
                    }
                }
                (Payload::Functions, TyKind::Func(f)) => functions.push(f),
                (Payload::Tags, _) => {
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
                            let ghost t=choose |t| #[trigger] prefix.contains(t) && self.tag(t)==Some(q);
                            assert(arms@.contains(t));
                        }
                        return None;
                    }
                }
                _ => return None,
            }
        }
        proof_decl! { assert(arms@.take(arms@.len() as int)==arms@); }
        match payload {
            Payload::Functions => Some(Body::Functions(functions)),
            Payload::Tags => Some(Body::Values(cases)),
            Payload::Records => {
                proof_decl! { assert(self.collected(payload,arms@,records@,seq![],seq![])); }
                if let Some(values) = self.result_payloads(&records, free) {
                    Some(Body::Result(values))
                } else if let Some(tags) = self.disjoint_cases(&records, free) {
                    Some(Body::Variants(tags))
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
