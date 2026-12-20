#![crate_name = "perry"]
#![feature(proc_macro_hygiene)]
#![allow(dead_code)]

macro_rules! ranked_order {
    ($domain:path, open$(($scope:ident))? $this:ident <= $other:ident $order:tt, rank $rank:tt) => { verus! {
        impl $crate::order::Order for $domain {
            open$(($scope))? spec fn le($this, $other: Self) -> bool $order
            open$(($scope))? spec fn level($this) -> nat $rank
            proof fn ordered($this, $other: Self, c: Self) {}
        }
    }};
}

macro_rules! structural_equality {
    ($($t:ty),+) => { $(verus! {
        impl vstd::std_specs::cmp::PartialEqSpecImpl for $t {
            open spec fn obeys_eq_spec() -> bool { true }
            open spec fn eq_spec(&self, rhs: &Self) -> bool { *self == *rhs }
        }
    })+ };
}

macro_rules! checked {
    ($vis:vis $name:ident $([$($eq:ty),+])? $({ $($item:item)* })?, $($file:literal),+ $(,)?) => {
        #[vstd::prelude::verus_verify]
        #[verifier::loop_isolation(false)]
        $vis mod $name {
            use vstd::prelude::*;
            $(structural_equality!($($eq),+);)?
            $($($item)*)?
            $(include!($file);)+
        }
    };
}

mod order;
use vstd::prelude::verus;
verus! {
pub open spec fn work() -> bool { !cfg!(semantics_only) }
pub open spec fn space() -> bool { !cfg!(ignore_space) }
}
checked!(pub join {
    use vstd::std_specs::iter::IteratorSpec;
    use crate::order::*;
    verus! { broadcast use { strict, reflexive, crate::coverage::prefix_index, vstd::seq_lib::lemma_seq_skip_index2 }; }
}, "../runtime/abi/src/join.rs");
mod numeric;
use numeric::{Integer, Interval};
checked!(native, "../runtime/abi/src/layout/native.rs");
checked!(carriers[Range], "../crates/perry-mir/src/facts/carriers.rs", "ranges.rs");
use carriers::{Range, Fact};
use requirements::Demand;
checked!(value, "../crates/perry-mir/src/facts/value.rs", "values.rs");
checked!(pub worklist, "../crates/perry-mir/src/worklist/queue.rs",
    "../crates/perry-mir/src/worklist/read.rs", "schedule.rs");
checked!(requirements, "../crates/perry-mir/src/facts/requirements.rs", "demand.rs");

use crate as engine;
use crate as solve;
extern crate self as perry_mir;

mod coverage;
checked!(keys, "keys.rs", "../crates/perry-frontend/src/engine/types/idx/keys.rs");
use keys::*;
#[verifier::loop_isolation(false)]
mod dense {
    use vstd::prelude::*;
    include!("../crates/perry-frontend/src/engine/types/idx/dense.rs");
}
checked!(absence[Absence], "../crates/perry-mir/src/attrs/absence.rs", "absence.rs");
pub use absence::Absence;
checked!(optional, "../crates/perry-mir/src/optional/carrier.rs", "carrier.rs");
checked!(flags, "../runtime/regex/src/flags.rs", "flags.rs");
checked!(shape[RegexShape], "../crates/perry-mir/src/regex/shape.rs");
pub use shape::RegexShape;
checked!(catalog[ValueKind], "../crates/perry-mir/src/types/kinds/catalog.rs");
pub use catalog::ValueKind;
pub use json::{Absent, TypeOf, ValueClass};
checked!(form, "../crates/perry-frontend/src/engine/types/idx/form.rs", "numbers.rs");
use form::{Form, CellKind};
checked!(records[Pairing], "../crates/perry-frontend/src/engine/types/records.rs", "records.rs");
use records::{Join, Structure};
checked!(lattice, "lattice.rs", "../crates/perry-frontend/src/engine/types/fields.rs");
mod types { pub(crate) use crate::{ keys::*, Form, records::Structure, dense::materialize }; }

checked!(execution, "../crates/perry-frontend/src/narrowing/execution.rs", "execution.rs");
use execution::{Delivery, Execution};
checked!(events[Reader], "../crates/perry-frontend/src/engine/solve/events.rs", "events.rs");
use events::Reader;
checked!(subscriptions, "../crates/perry-frontend/src/engine/solve/subscriptions.rs", "subscriptions.rs");
mod decimal;
pub use decimal::array_index;
type LocalId = u32;
checked!(property[Provenance, Members, Selector, Probe],
    "../crates/perry-frontend/src/engine/solve/property.rs", "property.rs");
use property::{Part, Property, Selector, Provenance, Members, Value};
checked!(transfer[Input], "projection.rs", "ratchet.rs", "drain.rs",
    "../crates/perry-frontend/src/engine/solve/origins/inventory/transfer.rs");

extern crate self as perry_rt_sys;
checked!(pub json, "../runtime/abi/src/json/tags.rs");
checked!(lookup, "../runtime/std/src/json/properties/read.rs", "lookup.rs");
checked!(pub protocol, "protocol.rs", "../crates/perry-frontend/src/engine/solve/protocol.rs");
use protocol::Runtime;
checked!(sites, "../crates/perry-frontend/src/engine/solve/sites.rs");

checked!(effects, "../crates/perry-mir/src/effects/summary.rs", "effects.rs");
