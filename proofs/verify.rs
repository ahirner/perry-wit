#![crate_name = "perry"]
#![feature(proc_macro_hygiene)]
#![allow(dead_code)]

macro_rules! partial_order {
    ($domain:path, open$(($scope:ident))? $this:ident <= $other:ident $order:tt) => {
        partial_order!($domain, open$(($scope))? $this <= $other $order, c => {});
    };
    ($domain:path, open$(($scope:ident))? $this:ident <= $other:ident $order:tt, $c:ident => $body:tt) => { verus! {
        impl $crate::order::Order for $domain {
            open$(($scope))? spec fn le($this, $other: Self) -> bool $order
            proof fn ordered($this, $other: Self, $c: Self) $body
        }
    }};
}
macro_rules! checked {
    ($vis:vis $name:ident $({ $($item:item)* })?, $($file:literal),+ $(,)?) => {
        #[vstd::prelude::verus_verify]
        #[verifier::loop_isolation(false)]
        $vis mod $name { use vstd::{prelude::*, std_specs::iter::IteratorSpec as _}; $($($item)*)? $(include!($file);)+ }
    };
}

mod order;
mod closure;
use vstd::prelude::verus;
verus! {
pub open spec fn work() -> bool { !cfg!(semantics_only) }
pub open spec fn space() -> bool { !cfg!(ignore_space) }
}
checked!(pub join {
    use crate::order::*;
    verus! { broadcast use { strict, reflexive, chain, vstd::seq::lemma_seq_subrange_index_alt }; }
}, "../runtime/abi/src/join.rs");
mod numeric;
use numeric::{Integer, Interval};
use native::Repr;
checked!(native, "../runtime/abi/src/layout/native.rs");
checked!(carriers { use crate::order::Order; }, "../crates/perry-mir/src/facts/carriers.rs");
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
checked!(keys, "../crates/perry-frontend/src/engine/types/idx/keys.rs");
use keys::*;
#[verifier::loop_isolation(false)]
mod dense {
    use vstd::prelude::*;
    include!("../crates/perry-frontend/src/engine/types/idx/dense.rs");
}
checked!(absence, "../crates/perry-mir/src/attrs/absence.rs", "absence.rs");
pub use absence::Absence;
checked!(optional, "../crates/perry-mir/src/optional/carrier.rs", "carrier.rs");
checked!(record, "../crates/perry-mir/src/json_copy/record.rs", "mapping.rs");
checked!(shape, "../crates/perry-mir/src/regex/shape.rs");
pub use shape::RegexShape;
checked!(catalog, "../crates/perry-mir/src/types/kinds/catalog.rs");
pub use catalog::ValueKind;
pub use json::{Absent, TypeOf, ValueClass};
checked!(form, "../crates/perry-frontend/src/engine/types/idx/form.rs", "numbers.rs");
use form::{Form, CellKind};
checked!(records, "../crates/perry-frontend/src/engine/types/records.rs", "records.rs");
use records::TypeStore;
checked!(fields, "lattice.rs", "../crates/perry-frontend/src/engine/types/fields.rs");
checked!(words, "../crates/perry-frontend/src/engine/types/idx/words.rs");
use dense::materialize;
checked!(bitmap, "../crates/perry-frontend/src/engine/types/idx/bitmap.rs", "bitmap.rs");
mod marks;
mod types { pub(crate) use crate::{ keys::*, Form, records::TypeStore, dense::materialize, bitmap::Bitmap, words::{OriginNode, OriginWord} }; }

checked!(execution, "../crates/perry-frontend/src/narrowing/execution.rs", "execution.rs");
use execution::{Delivery, Execution};
checked!(events { use crate::subscriptions::current; }, "../crates/perry-frontend/src/engine/solve/events.rs");
use events::Reader;
checked!(subscriptions, "../crates/perry-frontend/src/engine/solve/subscriptions.rs", "subscriptions.rs");
mod decimal;
pub use decimal::array_index;
type LocalId = u32;
checked!(property,
    "../crates/perry-frontend/src/engine/solve/property.rs", "property.rs");
use property::{Part, Property, Selector, Provenance, Members, Value};
checked!(transfer, "projection.rs", "drain.rs",
    "../crates/perry-frontend/src/engine/solve/origins/inventory/transfer.rs");

extern crate self as perry_rt_sys;
checked!(pub json, "../runtime/abi/src/json/tags.rs");
checked!(lookup, "../runtime/std/src/json/properties/read.rs", "lookup.rs");
checked!(descriptor, "../runtime/std/src/json/properties/attributes.rs", "descriptor.rs");
checked!(pub protocol, "protocol.rs", "../crates/perry-frontend/src/engine/solve/protocol.rs");
use protocol::Runtime;
checked!(sites, "../crates/perry-frontend/src/engine/solve/sites.rs");

checked!(exposure, "../crates/perry-frontend/src/engine/solve/origins/exposure/closure.rs", "exposure.rs");
