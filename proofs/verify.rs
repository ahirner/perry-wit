//! Import the compiler and runtime kernels in the same scope as their contracts.
//! The dense table module opts in only the row materialization function.
#![crate_name="perry_laws"]
#![feature(proc_macro_hygiene)]
#![allow(dead_code)]

macro_rules! checked {
    ($vis:vis $unit:ident $([$eq:ty])?, $($file:literal),+ $(,)?) => {
        #[vstd::prelude::verus_verify]
        $vis mod $unit {
            use vstd::prelude::*;
            $(structural_equality!($eq);)?
            $(include!($file);)+
        }
    }
}

macro_rules! structural_equality {
    ($name:ty) => {
        verus! {
            impl vstd::std_specs::cmp::PartialEqSpecImpl for $name {
                open spec fn obeys_eq_spec()->bool { true }
                open spec fn eq_spec(&self,other:&Self)->bool { *self==*other }
            }
        }
    };
}

mod coverage;
mod laws;
#[vstd::prelude::verus_verify]
pub mod join {
    use vstd::prelude::*;
    use crate::laws::*;
    include!("../runtime/abi/src/join.rs");
    verus! {
        broadcast use {strict,reflexive};
        pub trait Evidence: Order + Structural {}
        impl<T: Order + Structural> Evidence for T {}
    }
}
use crate as engine;
use crate as solve;
checked!(keys, "keys.rs", "../crates/perry-frontend/src/engine/types/idx/keys.rs");
use keys::*;

mod dense {
    use vstd::prelude::*;
    include!("../crates/perry-frontend/src/engine/types/idx/dense.rs");
}

use crate::keys::sealed;
checked!(records, "records.rs", "../crates/perry-frontend/src/engine/types/records.rs");

checked!(absence[Absence], "absence.rs", "../crates/perry-mir/src/attrs/absence.rs");
pub use absence::Absence;
checked!(shape[RegexShape], "../crates/perry-mir/src/regex/shape.rs");
pub use shape::RegexShape;
extern crate self as perry_mir;
checked!(catalog, "../crates/perry-mir/src/types/kinds/catalog.rs");
pub use catalog::ValueKind;
checked!(form, "../crates/perry-frontend/src/engine/types/idx/form.rs", "numbers.rs");
use form::{Form,CellKind};

mod lattice;

use records::{Join,Structure};
#[vstd::prelude::verus_verify]
mod fields {
    use vstd::prelude::*;
    use crate::{lattice::*, records::*};
    include!("../crates/perry-frontend/src/engine/types/fields.rs");
}

mod types { pub(crate) use crate::{keys::*,Form,records::Structure,dense::materialize}; }

checked!(execution, "../crates/perry-frontend/src/narrowing/execution.rs", "execution.rs");
use execution::{Delivery,Execution};

checked!(events, "../crates/perry-frontend/src/engine/solve/events.rs", "events.rs");

use events::Reader;
checked!(subscriptions, "../crates/perry-frontend/src/engine/solve/subscriptions.rs", "subscriptions.rs");

extern crate self as perry_rt_sys;
checked!(pub json, "../runtime/abi/src/json/tags.rs");
checked!(lookup, "../runtime/std/src/json/properties/read.rs", "lookup.rs");

checked!(decimal, "../runtime/abi/src/json/index.rs", "decimal.rs");
pub use decimal::array_index;

type LocalId=u32;
checked!(property[Provenance], "property.rs", "../crates/perry-frontend/src/engine/solve/property.rs");

use property::{Part,Property,Inventory,Selector,Provenance,Members,Value};
checked!(scan, "../crates/perry-frontend/src/engine/solve/origins/inventory/scan.rs", "scan.rs");
checked!(transfer, "../crates/perry-frontend/src/engine/solve/origins/inventory/transfer.rs", "boundary.rs", "ratchet.rs");
checked!(pub protocol, "protocol.rs", "../crates/perry-frontend/src/engine/solve/protocol.rs");
use protocol::Runtime;
checked!(sites,"../crates/perry-frontend/src/engine/solve/sites.rs");
