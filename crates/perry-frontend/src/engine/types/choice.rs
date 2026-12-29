use super::{
    FuncIdentity, PropertiesId, Record, Ty, TyKind, TypeListId, TypeTable, representation::Branch,
};
use crate::engine::{HashMap, types::Child};
use perry_mir::{Primitive, domain::Class, site};
use std::rc::Rc;
pub(crate) type Decision = site::Decision<Ty, perry_mir::Carrier<Storage>>;
pub(crate) type Site = site::Decision<Ty>;
pub(crate) type Access = site::Access<Ty>;
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(crate) enum Aggregate {
    Record(PropertiesId),
    Tuple(TypeListId),
    Array(Ty),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TyKind {
    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec,open),verus_spec(returns self.aggregate()))]
    pub(crate) fn aggregate(self) -> Option<Aggregate> {
        match self {
            Self::Object { props, index: None } => Some(Aggregate::Record(props)),
            Self::Tuple(items) => Some(Aggregate::Tuple(items)),
            Self::Array(item) => Some(Aggregate::Array(item)),
            _ => None,
        }
    }
}

pub(crate) enum Storage {
    Typed(pliron::r#type::TypeHandle),
    Fixed(Aggregate),
    Promise(Ty, Ty),
    Composite(Rc<Body>, Option<Projection>),
}

pub(crate) type Recipes = HashMap<((u32, u32), u32), Option<Rc<Body>>>;

pub(crate) struct Projection {
    pub(crate) root: Child,
    pub(crate) recipes: Rc<Recipes>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Child {
    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec,open),verus_spec(returns self.address()))]
    pub(crate) fn address(self) -> ((u32, u32), u32) {
        (self.origin.0, self.ty.0)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Projection {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires vstd::std_specs::hash::hash_map_inv(&*self.recipes),
        ensures forall |c:Child| (out matches Some((id,_)) && id==c) <==>
            (!cell@.1.contains(None) && #[trigger] cell@.1.contains(Some(c)) && self.recipes@.contains_key(c.address()) &&
             self.recipes@[c.address()] is Some),
            out matches Some((id,b)) ==> (self.recipes@[id.address()] matches Some(r) && *r==*b)))]
    pub(crate) fn child(&self, cell: &super::Cell) -> Option<(Child, &Body)> {
        let c = cell.child()?;
        proof_decl! { assert(cell@.1.contains(Some(c))); assert(!cell@.1.contains(None)); }
        let Some(body) = self.recipes.get(&c.address())? else {
            return None;
        };
        Some((c, body))
    }
}

pub(crate) enum Body {
    List(super::Cell),
    Values(Vec<Primitive>, Record),
    Cases(Vec<Branch>),
    Functions {
        targets: Vec<FuncIdentity>,
        environment: bool,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Need {
    Store,
    Guest(Ty),
    Wit(Ty),
}

impl TypeTable {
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures self.decided(arms@,need,out)))]
    pub(crate) fn decide(&self, arms: &[Ty], need: Need) -> Decision {
        let seen = self.enclose(arms);
        let read = seen.read();
        let types = self.registers;
        let present = match read.present {
            None => Storage::Typed(types.never),
            Some(b) => match (b.class, b.refinement) {
                (Class::Scalar(p), _) => Storage::Typed(self.primitive(p)),
                (Class::Open | Class::Dynamic, _) => Storage::Typed(types.dynamic),
                (Class::Callable | Class::Tagged, _) | (Class::Record, None) => {
                    match self.combined(b.class, arms) {
                        Some(body) => Storage::Composite(Rc::new(body), None),
                        None => Storage::Typed(types.dynamic),
                    }
                }
                (_, Some(i)) => match self.kind(Ty::from_refinement(i)) {
                    TyKind::Promise(value, reason) => Storage::Promise(value, reason),
                    TyKind::WitCarrier(h) => Storage::Typed(h),
                    TyKind::Regex(_) => Storage::Typed(types.regex),
                    TyKind::BoxedReason => Storage::Typed(types.exception),
                    kind => match kind.aggregate() {
                        Some(shape) => Storage::Fixed(shape),
                        None => Storage::Typed(types.dynamic),
                    },
                },
                _ => Storage::Typed(types.dynamic),
            },
        };
        let storage = perry_mir::Carrier {
            present,
            absent: read.absent,
        };
        let access = match need {
            Need::Wit(t) => Access::Validate(t),
            _ if seen == perry_mir::domain::Values::EMPTY => Access::Pending,
            Need::Guest(t) if !self.covers(t, arms) => Access::Guard(t),
            _ => Access::Direct,
        };
        proof_decl! { assert(self.picks(arms@,need,seen,Decision{storage,access})); }
        Decision { storage, access }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out matches Some(body) ==> self.combination(payload,arms@,body),
        self.supported(payload,arms@) ==> out.is_some()
    ))]
    fn combined(&self, payload: Class, arms: &[Ty]) -> Option<Body> {
        let mut records: Vec<PropertiesId> = Vec::new();
        let mut cases: Vec<Primitive> = Vec::new();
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
                (Class::Callable, TyKind::Func(f)) => {
                    functions.push(f);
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
        proof_decl! { assert(self.collected(payload,arms@,records@,cases@,functions@)); }
        match payload {
            Class::Callable => Some(Body::Functions {
                environment: functions.iter().position(
                    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==(*x is Capturing)))]
                    |x:&FuncIdentity| -> bool { matches!(x,FuncIdentity::Capturing(_)) }
                ).is_some(),
                targets: functions,
            }),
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
