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
extern crate self as pliron;
use crate as engine;
use crate as solve;

mod adapters;
mod law;
use adapters::*;
mod types { pub(crate) use crate::{adapters::*, dense::materialize, form::{Layout, TyKind}, TypeTable}; }
mod shapes { pub(crate) use crate::adapters::TypeName; }
mod source { pub(crate) use crate::adapters::ClassId; }
use vstd::prelude::verus;
verus! {
pub open spec fn work() -> bool { !cfg!(ignore_work) }
pub open spec fn space() -> bool { !cfg!(ignore_space) }
}

checked!(word, "../crates/perry-mir/src/word.rs", "word.rs");
checked!(routing, "../crates/perry-mir/src/routing.rs", "routing.rs");
checked!(index, "../runtime/abi/src/json/index.rs", "index.rs");
use index::{array_index, array_position};
checked!(join, "../runtime/abi/src/join.rs", "join.rs");
checked!(execution, "../crates/perry-frontend/src/narrowing/execution.rs", "execution.rs");
use execution::{Delivery, Execution};
checked!(events, "../crates/perry-frontend/src/engine/solve/events.rs");
use events::Reader;
checked!(property, "../crates/perry-frontend/src/engine/solve/property.rs", "property.rs");
use property::{Part, Property, Provenance};
type Key = (Part, Property);
#[verifier::loop_isolation(false)]
mod dense {
    use vstd::{prelude::*, std_specs::iter::IteratorSpec as _};
    include!("../crates/perry-frontend/src/engine/types/idx/dense.rs");
    include!("dense.rs");
}
checked!(subscriptions, "../crates/perry-frontend/src/engine/solve/subscriptions.rs", "subscriptions.rs");
checked!(rows, "../crates/perry-frontend/src/engine/plans/rows.rs", "rows.rs");
checked!(function_ids, "../crates/perry-frontend/src/engine/function_ids.rs", "function_ids.rs");
checked!(scheduling, "../crates/perry-frontend/src/engine/solve/scheduling.rs", "scheduling.rs");
use scheduling::Worklist;
mod sites { pub(crate) use crate::adapters::Invocation; pub(crate) type Actuals<'a> = crate::adapters::Supplied<'a, crate::property::Value>; }
mod facts { pub(crate) use crate::subscriptions::Subscriptions; }
checked!(transfer, "../crates/perry-frontend/src/engine/solve/origins/inventory/transfer.rs", "transfer.rs");

checked!(numeric, "../runtime/abi/src/layout/numeric.rs", "numeric.rs");
use numeric::{Integer, Interval};
checked!(range, "../runtime/abi/src/layout/range.rs", "range.rs");
use range::Range;
use property::Value;
use events::Fact;
type Facts = adapters::Facts<locations::Locations, Fact>;
checked!(locations, "../crates/perry-frontend/src/engine/solve/locations.rs", "locations.rs");
mod lower { pub(crate) use crate::adapters::lowering::*; checked!(objects, "../crates/perry-frontend/src/lower/objects.rs"); }
mod heap { pub(crate) type ObjectId = u32; }
mod value {
    use crate::requirements::Demand;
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
checked!(requirements, "../crates/perry-mir/src/facts/requirements.rs", "requirements.rs");
checked!(slack, "../crates/perry-mir/src/ranges/slack.rs", "slack.rs");

checked!(json, "../runtime/abi/src/json/tags.rs");
use json::{Absent, ValueClass};
checked!(native, "../runtime/abi/src/layout/native.rs", "native.rs");
use native::dense_indices;
checked!(keys, "../crates/perry-mir/src/attrs/keys.rs", "keys.rs");
checked!(ephemeron, "../runtime/abi/src/ephemeron.rs", "ephemeron.rs");
checked!(absence, "../crates/perry-mir/src/attrs/absence.rs", "absence.rs");
use absence::Absence;
checked!(carrier, "../crates/perry-mir/src/optional/carrier.rs", "carrier.rs");
checked!(record, "../crates/perry-mir/src/json_copy/record.rs", "record.rs");
checked!(shape, "../crates/perry-mir/src/regex/shape.rs", "shape.rs");
use shape::RegexShape;
checked!(catalog, "../crates/perry-mir/src/types/kinds/catalog.rs");
use catalog::ValueKind;
checked!(form, "../crates/perry-frontend/src/engine/types/idx/form.rs", "form.rs");
use form::{Layout, TyKind};
type TypeTable = adapters::Table<TyKind>;
checked!(fields, "../crates/perry-frontend/src/engine/types/fields.rs", "fields.rs");
checked!(unions, "../crates/perry-frontend/src/engine/types/unions.rs", "unions.rs");
checked!(algebra, "../crates/perry-frontend/src/engine/types/algebra.rs", "algebra.rs");
checked!(joins, "../crates/perry-frontend/src/engine/types/joins.rs", "joins.rs");
checked!(arguments, "../crates/perry-frontend/src/engine/types/arguments.rs", "arguments.rs");
checked!(slots, "../crates/perry-frontend/src/engine/types/slots.rs", "slots.rs");
checked!(storage, "../crates/perry-frontend/src/engine/types/storage.rs", "storage.rs");
checked!(records, "../crates/perry-frontend/src/engine/types/records.rs", "records.rs");
mod properties {
    use crate::adapters::heap_reads::*;
    checked!(holder, "../runtime/std/src/json/properties/holder.rs", "holder.rs");
}
