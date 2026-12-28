#![crate_name = "perry"]
#![feature(proc_macro_hygiene)]
#![allow(dead_code, unused_imports)]

macro_rules! checked {
    ($name:ident, $($file:literal),+) => {
        #[vstd::prelude::verus_verify]
        #[verifier::loop_isolation(false)]
        mod $name { use vstd::{prelude::*, std_specs::iter::IteratorSpec as _}; $(include!($file);)+ }
    };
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
checked!(values, "../crates/perry-frontend/src/engine/types/values.rs", "values.rs");
checked!(unions, "../crates/perry-frontend/src/engine/types/unions.rs", "unions.rs");
type VariantCase=(TypeName,Option<Ty>);
checked!(representation, "../crates/perry-frontend/src/engine/types/representation.rs", "representation.rs");
use json::TypeOf;
checked!(choice, "../crates/perry-frontend/src/engine/types/choice.rs", "choice.rs");
checked!(literal, "../crates/perry-frontend/src/engine/types/context.rs", "context.rs");
mod law;
checked!(relation, "../crates/perry-frontend/src/engine/relation.rs", "relations.rs");
use adapters::*;
mod types { pub(crate) use crate::{adapters::*,CellKind,TyKind, dense::materialize}; }
use vstd::prelude::verus;
verus! {
pub open spec fn work() -> bool { !cfg!(ignore_work) }
pub open spec fn space() -> bool { !cfg!(ignore_space) }
}

checked!(join, "../runtime/abi/src/join.rs", "join.rs");
checked!(domain, "../crates/perry-mir/src/domain.rs", "domain.rs");
checked!(execution, "../crates/perry-frontend/src/engine/solve/execution.rs", "execution.rs");
use execution::{Delivery, Execution};
checked!(events, "../crates/perry-frontend/src/engine/solve/events.rs");
checked!(property, "../crates/perry-frontend/src/engine/solve/property.rs", "property.rs");
use property::{Part, Property, Provenance};
#[verifier::loop_isolation(false)]
mod dense {
    use vstd::{prelude::*, std_specs::iter::IteratorSpec as _};
    include!("../crates/perry-frontend/src/engine/types/idx/dense.rs");
    include!("dense.rs");
}
checked!(scheduling, "../crates/perry-frontend/src/engine/solve/scheduling.rs", "scheduling.rs");
use events::Reader;
use scheduling::Worklist;
use property::Value;
mod wit { pub(crate) type ResourceId = u32; }
checked!(hir_compat, "../crates/perry-input/src/hir_compat/target.rs");
checked!(root, "../crates/perry-frontend/src/engine/solve/root.rs");
use root::ExportRoot;
use root::export_root;
checked!(member, "../crates/perry-frontend/src/engine/solve/member.rs","member.rs");
checked!(access,"../crates/perry-frontend/src/engine/solve/access.rs","access.rs");
checked!(fact, "../crates/perry-frontend/src/engine/solve/fact.rs", "fact.rs");
checked!(body, "../crates/perry-frontend/src/engine/solve/body.rs");
checked!(projection, "../crates/perry-frontend/src/engine/solve/projection.rs", "projection.rs");
checked!(sharing, "../crates/perry-frontend/src/engine/solve/sharing.rs","sharing.rs");
checked!(specialize, "../crates/perry-frontend/src/engine/solve/specialize.rs","specialize.rs");
checked!(agenda, "../crates/perry-frontend/src/engine/solve/agenda.rs", "agenda.rs");
checked!(transfer, "../crates/perry-frontend/src/engine/solve/transfer.rs", "transfer.rs");

checked!(kernel,"../crates/perry-frontend/src/engine/solve/kernel.rs","kernel.rs");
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
checked!(arrays, "../crates/perry-frontend/src/engine/types/arrays.rs", "arrays.rs");
checked!(records, "../crates/perry-frontend/src/engine/types/records.rs", "records.rs");
mod properties {
    use crate::adapters::heap_reads::*;
    checked!(holder, "../runtime/std/src/json/properties/holder.rs", "holder.rs");
}
