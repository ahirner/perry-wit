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
use hir_compat::Target;
extern crate self as perry_contract;
checked!(names, "../crates/perry-contract/src/names/case.rs","names.rs");
#[path = "hir.rs"] mod ir;
use reference::{Access, MemberKey, Reference};
checked!(reference, "../crates/perry-input/src/hir_compat/reference.rs", "reference.rs");
extern crate self as pliron;
use crate as engine;
use crate as solve;

mod adapters;
checked!(kind, "../crates/perry-frontend/src/engine/types/idx/observe.rs", "kind.rs");
modules!("../crates/perry-frontend/src/engine/types/", values, unions, representation, choice, records);

type VariantCase=(TypeName,Option<Ty>);

use json::TypeOf;

checked!(literal, "../crates/perry-frontend/src/engine/types/context.rs", "context.rs");
mod law;
checked!(relation, "../crates/perry-frontend/src/engine/relation.rs", "relations.rs");
use adapters::*;
use relation::{Slot,OriginId};
use records::Record;
mod types { pub(crate) use crate::{adapters::*,CellKind,TyKind}; }
use vstd::prelude::verus;
verus! {
pub open spec fn work() -> bool { !cfg!(ignore_work) }
pub open spec fn space() -> bool { !cfg!(ignore_space) }
}

checked!(join, "../runtime/abi/src/join.rs", "join.rs");
checked!(domain, "../crates/perry-mir/src/domain.rs", "domain.rs");
checked!(events, "../crates/perry-frontend/src/engine/solve/events.rs");
modules!("../crates/perry-frontend/src/engine/solve/", property, scheduling, member, index, fact, projection, sharing, specialize, agenda, transfer, kernel);
use property::{Part, Property, Provenance};
#[verifier::loop_isolation(false)]
mod bitmap {
    use vstd::prelude::*;
    include!("../crates/perry-frontend/src/engine/types/idx/bitmap.rs");
}

use events::Reader;
use scheduling::Worklist;
use property::Value;
mod wit { pub(crate) type ResourceId = u32; }
checked!(hir_compat, "../crates/perry-input/src/hir_compat/target.rs");
checked!(root, "../crates/perry-frontend/src/engine/solve/root.rs");
use root::ExportRoot;
use root::export_root;

checked!(body, "../crates/perry-frontend/src/engine/solve/body.rs");

checked!(numeric, "../runtime/abi/src/layout/numeric.rs", "numeric.rs");
use numeric::{Integer, Interval};
mod heap { pub(crate) type ObjectId = u32; }
mod value {
    use crate::demand::Demand;
    use vstd::prelude::*;
    verus! {
    #[derive(Clone, Copy, PartialEq, Eq, StructuralEq)]
    pub(crate) struct ValueFacts { pub(crate) domain: u64, pub(crate) shape: u64 }
    impl ValueFacts { pub(crate) fn parameter(self) -> Self returns (ValueFacts { domain: 0, ..self }) { Self { domain: 0, ..self } } }
    pub(crate) struct ValueState { pub(crate) facts: ValueFacts, pub(crate) demand: Demand }
    impl ValueState {
        pub(crate) fn facts(&self) -> ValueFacts returns self.facts { self.facts }
        pub(crate) fn demand(&self) -> Demand returns self.demand { self.demand }
    }
    }
}
checked!(implementations, "../src/link/implementations.rs", "implementations.rs");
checked!(demand, "../crates/perry-mir/src/facts/demand.rs", "demand.rs");
checked!(requirements, "../crates/perry-mir/src/facts/requirements.rs", "requirements.rs");

checked!(json, "../runtime/abi/src/json/tags.rs");
use json::{Absent, ValueClass};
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
