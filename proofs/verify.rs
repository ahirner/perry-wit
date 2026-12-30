#![crate_name = "perry"]
#![feature(proc_macro_hygiene)]
#![allow(dead_code, unused_imports)]

macro_rules! checked {
    ($name:ident, $($file:expr),+) => {
        #[vstd::prelude::verus_verify]
        #[verifier::loop_isolation(false)]
        mod $name { use vstd::{prelude::*, std_specs::iter::IteratorSpec as _}; $(include!($file);)+ }
    };
}

macro_rules! modules {
    ($root:literal, $($name:ident),+) => {$(
        checked!($name, concat!($root,stringify!($name),".rs"),concat!(stringify!($name),".rs"));
    )+};
}

extern crate self as perry_mir;
extern crate self as perry_hir;
extern crate self as perry_input;
extern crate self as perry_contract;
checked!(names, "../crates/perry-contract/src/names/case.rs","names.rs");
#[path = "hir.rs"] mod ir;
use reference::{Access, MemberKey, Reference};
checked!(binding,"../crates/perry-input/src/binding.rs");
pub use binding::Binding;
checked!(operation, "../crates/perry-input/src/operation.rs");
pub use operation::{Math,Routine,Stream};
pub use ir::LocalDeclaration;
checked!(reference, "../crates/perry-input/src/hir_compat/reference.rs", "reference.rs");
extern crate self as pliron;
use crate as engine;
use crate as solve;

mod adapters;
checked!(kind, "../crates/perry-frontend/src/engine/types/idx/observe.rs", "kind.rs");
modules!("../crates/perry-frontend/src/engine/types/", values, unions, representation, choice, records);



modules!("../crates/perry-frontend/src/engine/", postings, construction);
checked!(literal, "../crates/perry-frontend/src/engine/types/context.rs", "context.rs");
mod law;
#[vstd::prelude::verus_verify] mod requests;
#[vstd::prelude::verus_verify] mod quotient;
checked!(relation, "../crates/perry-frontend/src/engine/relation.rs", "relations.rs");
use adapters::*;
use relation::{Slot,OriginId,InstanceId};
use records::{Cell,Record};
use carrier::Carrier;
mod types { pub(crate) use crate::{numeric::Integer,adapters::*,carrier::Carrier,TyKind,records::{Cell,Child,Columns,Record},literal::{Fields,Filter},representation::Label,choice::{Body,Checked,Need,Decision,Projection,Recipes,Storage,Access,Site},unions::extend as extend_types}; }
use vstd::prelude::verus;
verus! {
pub open spec fn work() -> bool { !cfg!(ignore_work) }
pub open spec fn space() -> bool { !cfg!(ignore_space) }
}

checked!(conversion,"../runtime/abi/src/conversion.rs","conversion.rs");
checked!(join, "../runtime/abi/src/join.rs", "join.rs");
checked!(domain, "../crates/perry-mir/src/domain.rs", "domain.rs");
checked!(capture, "../crates/perry-mir/src/capture.rs", "capture.rs");
checked!(movement, "../crates/perry-mir/src/movement.rs", "movement.rs");
checked!(site, "../crates/perry-mir/src/site.rs", "site.rs");
modules!("../crates/perry-frontend/src/engine/solve/", contexts, bindings, property, member, index, fact, dependencies, arguments, projection, issue, lexical, instances, agenda, packet, transfer, kernel);
use property::{Part, Property, Provenance};
use transfer::Reader;
checked!(worklist, "../crates/perry-mir/src/worklist.rs", "worklist.rs");
use property::Value;
checked!(root, "../crates/perry-frontend/src/engine/solve/root.rs","root.rs");


checked!(arithmetic, "../crates/perry-frontend/src/engine/solve/arithmetic.rs");
checked!(body, "../crates/perry-frontend/src/engine/solve/body.rs");

checked!(numeric, "../runtime/abi/src/layout/numeric.rs", "numeric.rs");
use numeric::{Integer, Interval};
mod heap { pub(crate) type ObjectId = u32; }
checked!(state, "../crates/perry-mir/src/facts/state.rs");
checked!(groups, "../crates/perry-mir/src/facts/groups.rs","groups.rs");
checked!(implementations, "../src/link/implementations.rs", "implementations.rs");
checked!(binary, "../crates/perry-mir/src/binary.rs");
pub use binary::BinaryKind;
checked!(precision, "../crates/perry-mir/src/facts/precision.rs", "precision.rs");
checked!(demand, "../crates/perry-mir/src/facts/demand.rs", "demand.rs");
checked!(requirements, "../crates/perry-mir/src/facts/requirements.rs", "requirements.rs");

checked!(json, "../runtime/abi/src/json/tags.rs");
use json::{Absent, ValueClass};
checked!(wide, "../crates/perry-codegen/src/boundary/wide.rs", "wide.rs");
checked!(native, "../runtime/abi/src/layout/native.rs", "native.rs");
checked!(ephemeron, "../runtime/abi/src/ephemeron.rs", "ephemeron.rs");
checked!(absence, "../crates/perry-mir/src/absence.rs", "absence.rs");
use absence::Absence;
checked!(carrier, "../crates/perry-mir/src/types/carrier.rs", "carrier.rs");
checked!(record, "../crates/perry-mir/src/json_copy/record.rs", "record.rs");

mod properties {
    use crate::adapters::heap_reads::*;
    checked!(holder, "../runtime/std/src/json/properties/holder.rs", "holder.rs");
}
