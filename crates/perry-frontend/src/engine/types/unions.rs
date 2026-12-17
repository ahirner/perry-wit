use super::{Form, Ty, algebra, records::Structure};
use crate::engine::sorted::include;
use perry_mir::{RegexShape, join::Monotone};
#[cfg(verus_keep_ghost)]
use {
    crate::{
        lattice::*,
        records_spec::{Observation, RecordModel, extends},
        sorted::ordered,
    },
    vstd::prelude::*,
};

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires canonical(types),known(types,members@),
    ensures flat(types,final(out)@),denotation(types,final(out)@)==denotation(types,members@),
))]
pub(super) fn flatten<T: Structure>(types: &T, out: &mut Vec<Ty>, members: &[Ty]) {
    out.clear();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=members.len(),canonical(types),known(types,members@),flat(types,out@),
            denotation(types,out@)==denotation(types,members@.take(i as int)),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        let options = types.alternatives_of(&members[i]);
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant j<=options.len(),i<members.len(),canonical(types),alternatives(types,members@[i as int],options@),flat(types,out@),
                denotation(types,out@)==denotation(types,members@.take(i as int)).union(denotation(types,options@.take(j as int))),
            decreases options.len()-j,
        ))]
        while j < options.len() {
            let ty = options[j];
            add(types, out, ty);
            proof! {
                appended(types,options@.take(j as int),ty);
                assert(options@.take(j+1) =~= options@.take(j as int).push(ty));
                assert(denotation(types,out@) =~= denotation(types,members@.take(i as int)).union(denotation(types,options@.take(j+1))));
            }
            j += 1;
        }
        proof! {
            assert(options@.take(j as int) =~= options@);
            appended(types,members@.take(i as int),members@[i as int]);
            assert(members@.take(i+1) =~= members@.take(i as int).push(members@[i as int]));
        }
        i += 1;
    }
    proof! {assert(members@.take(i as int) =~= members@);}
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Family {
    Absent,
    Value,
    Cell,
    Promise,
}

impl Family {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires canonical(t), t.valid(ty), known(t,x@), !conflict(t,x@), self.describes(t,x@),
        ensures out.is_none()==conflict(t,x@.push(ty)), out.is_some() ==> out.unwrap().describes(t,x@.push(ty)),
    ))]
    fn extend<T: Structure>(
        self,
        t: &T,
        ty: Ty,
        #[cfg(verus_keep_ghost)] x: Ghost<Seq<Ty>>,
    ) -> Option<Self> {
        proof! {conflict_step(t,x@,ty);}
        if ty.absence().is_some() {
            Some(self)
        } else if t.inspect(ty).is_promise() {
            if self == Self::Value {
                return None;
            }
            if matches!(t.inspect(ty), Form::Promise(..)) {
                if self == Self::Promise {
                    return None;
                }
                Some(Self::Promise)
            } else if self == Self::Promise {
                Some(self)
            } else {
                Some(Self::Cell)
            }
        } else if matches!(self, Self::Absent | Self::Value) {
            Some(Self::Value)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy)]
struct Scalars {
    number: Ty,
    boolean: Ty,
    regex: Option<RegexShape>,
}

impl Scalars {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires canonical(t), self.valid(t), t.valid(ty), ty!=Ty::NEVER,
        ensures out.is_some() <==> (numeric(t,ty) || t.tag(ty) is Boolean || t.tag(ty) is BooleanLiteral || t.tag(ty) is Regex),
            out.is_some() ==> out.unwrap().valid(t)
            && least(t,self.values(t).union(t.values(ty)),out.unwrap().values(t)),
    ))]
    fn grouped<T: Structure>(self, t: &T, ty: Ty) -> Option<Self> {
        match t.inspect(ty) {
            Form::Int32 | Form::Number | Form::NumberLiteral(_) => {
                let number = algebra::join_number(t, self.number, ty);
                proof! {
                    rounded(t,self.number,ty,number);
                    carry(t,t.values(self.number).union(t.values(ty)),t.values(number),t.values(self.boolean).union(regex(self.regex)));
                }
                Some(Self { number, ..self })
            }
            Form::Boolean | Form::BooleanLiteral(_) => {
                let boolean = if self.boolean == Ty::NEVER || self.boolean == ty {
                    ty
                } else {
                    proof! {truth(t,self.boolean,ty);}
                    Ty::BOOLEAN
                };
                Some(Self { boolean, ..self })
            }
            Form::Regex(shape) => {
                let regex = self.regex.join(Some(shape));
                proof! {patterns(t,self,shape,regex);}
                Some(Self { regex, ..self })
            }
            _ => None,
        }
    }
}

enum Reduction {
    Top(Ty),
    Grouped(Scalars),
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>
    requires canonical(t),flat(t,old(members)@),
    ensures reduced(t,old(members)@,final(members)@,out),
))]
fn reduce<T: Structure>(t: &T, members: &mut Vec<Ty>) -> Reduction {
    let mut family = Family::Absent;
    let mut scalars = Scalars {
        number: Ty::NEVER,
        boolean: Ty::NEVER,
        regex: None,
    };
    let mut i = 0;
    let mut kept = 0;
    proof_decl! { let ghost input=members@; }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant canonical(t),flat(t,input),input==old(members)@,kept<=i<=members.len()==input.len(),
            forall|j:int| i<=j<input.len() ==> #[trigger] members@[j]==input[j],
            forall|j:int,k:int| 0<=j<kept && i<=k<input.len() ==> #[trigger] members@[j].0<#[trigger] input[k].0,
            !input.take(i as int).contains(Ty::OPEN),!input.take(i as int).contains(Ty::DYNAMIC),
            !conflict(t,input.take(i as int)),family.describes(t,input.take(i as int)),
            processed(t,input.take(i as int),scalars,members@.take(kept as int)),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        let ty = members[i];
        if ty == Ty::OPEN {
            proof! {assert(input.contains(Ty::OPEN));}
            return Reduction::Top(Ty::OPEN);
        }
        proof! {
            if input.contains(Ty::OPEN) {
                let j=input.index_of(Ty::OPEN);
                assert(input[j]==Ty::OPEN);
                if j<i {assert(input.take(i as int)[j]==Ty::OPEN);}
                if j>i {assert(input[i as int].ordinal()<input[j].ordinal());}
            }
            assert(input.take(i+1) =~= input.take(i as int).push(ty));
        }
        if ty == Ty::DYNAMIC {
            proof! {assert(input.contains(Ty::DYNAMIC));}
            return Reduction::Top(Ty::DYNAMIC);
        }
        let Some(next) = family.extend(
            t,
            ty,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(input.take(i as int))),
        ) else {
            proof! {entails_conflict(t,input.take(i+1),input);}
            return Reduction::Top(Ty::DYNAMIC);
        };
        family = next;
        let grouped = scalars.grouped(t, ty);
        proof! {
            assert forall|k:int| i<k<input.len() implies ty.0<#[trigger] input[k].0 by {
                assert(input[i as int].ordinal()<input[k].ordinal());
            }
            reduction_step(t,input.take(i as int),scalars,members@.take(kept as int),ty,grouped);
        }
        if let Some(joined) = grouped {
            scalars = joined;
        } else {
            proof_decl! { let ghost prefix=members@.take(kept as int); }
            if i != kept {
                members[kept] = ty;
            }
            proof! {assert(members@.take(kept+1) =~= prefix.push(ty));}
            kept += 1;
        }
        i += 1;
    }
    proof! {assert(input.take(i as int) =~= input);}
    members.truncate(kept);
    Reduction::Grouped(scalars)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>
    requires canonical(old(t)),flat(old(t),members@),
    ensures extends(old(t),final(t)),final(t).valid(out),final(t).values(out)==denotation(old(t),members@),
))]
pub(super) fn intern<T: Structure>(t: &mut T, members: &[Ty]) -> Ty {
    match members.len() {
        0 => Ty::NEVER,
        1 => members[0],
        _ => t.store_union(members),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(
    requires canonical(_types),flat(_types,old(members)@),_types.valid(ty),!(_types.tag(ty) is Union),
    ensures flat(_types,final(members)@),denotation(_types,final(members)@)==denotation(_types,old(members)@).union(_types.values(ty)),
))]
fn add<T: Structure>(_types: &T, members: &mut Vec<Ty>, ty: Ty) {
    if !matches!(ty, Ty::BOTTOM | Ty::NEVER) {
        include(members, ty);
    }
    proof! {flattened_term(_types,old(members)@,members@,ty);}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires canonical(old(t)),flat(old(t),members@),
    ensures extends(old(t),final(t)),final(t).valid(out),normalized(old(t),members@,final(t).values(out)),
))]
pub(super) fn finish<T: Structure>(t: &mut T, mut members: Vec<Ty>) -> Ty {
    let result = match reduce(t, &mut members) {
        Reduction::Top(ty) => ty,
        Reduction::Grouped(s) => {
            proof_decl! { let ghost kept=members@; }
            add(t, &mut members, s.number);
            add(t, &mut members, s.boolean);
            if let Some(shape) = s.regex {
                let pattern = t.pattern(shape);
                proof! {stable_members(old(t),t,members@);}
                add(t, &mut members, pattern);
            }
            proof! {
                assert(denotation(t,members@) =~= denotation(old(t),kept).union(s.values(old(t))));
            }
            intern(t, &members)
        }
    };
    t.swap_buffer(members);
    result
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires canonical(old(t)),known(old(t),members@),
    ensures extends(old(t),final(t)),final(t).valid(out),denotation(old(t),members@).subset_of(final(t).values(out)),
        compressed(old(t),final(t),members@,out),
))]
pub(super) fn union<T: Structure>(t: &mut T, members: &[Ty]) -> Ty {
    let mut buffer = t.swap_buffer(Vec::new());
    proof! {stable_members(old(t),t,members@);}
    flatten(t, &mut buffer, members);
    proof_decl! { let ghost input=(*t,buffer@); }
    let out = finish(t, buffer);
    proof! {assert(flat(&input.0,input.1));}
    out
}
