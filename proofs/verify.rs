#![crate_name = "perry"]
#![feature(proc_macro_hygiene)]
#![allow(dead_code, unused_imports)]

macro_rules! checked {
    (@ [$($attribute:tt)*] $name:ident $($file:expr),+) => {
        #[vstd::prelude::verus_verify]
        #[verifier::loop_isolation(false)]
        $($attribute)*
        mod $name { use vstd::{prelude::*, std_specs::iter::IteratorSpec as _}; $(include!($file);)+ }
    };
    ($($dir:literal $attributes:tt $($name:ident)+;)+) => { $($(checked!(@ $attributes $name concat!($dir, stringify!($name), ".rs"), concat!(stringify!($name), ".rs"));)+)+ };
}

extern crate alloc;
extern crate self as perry_rt_sys;
extern crate self as perry_mir;
extern crate self as pliron;
extern crate self as indexmap;
extern crate self as rustc_hash;
use crate as engine;
use crate as solve;

mod adapters;
mod law;
use adapters::*;
mod types { pub(crate) use crate::{adapters::*, bindings::{LocalAddress, LocalStorage}, dense::{IdxVec, LocationSpan, materialize}, form::{Layout, TyKind, Property}, TypeTable}; }
mod shapes { pub(crate) use crate::adapters::TypeName; }
mod source { pub(crate) use crate::adapters::ClassId; }

checked! {
    "../runtime/abi/src/" [] join ephemeron;
    "../runtime/abi/src/json/" [] index sequence;
    "../runtime/abi/src/layout/" [] numeric range native;
    "../crates/perry-input/src/hir_compat/" [] iterations;
    "../crates/perry-input/src/source/" [] scopes;
    "../crates/perry-frontend/src/engine/" [] function_ids;
    "../crates/perry-frontend/src/engine/solve/" [] subscriptions property effects locations variables;
    "../crates/perry-frontend/src/engine/types/idx/" [] form;
    "../crates/perry-frontend/src/engine/types/" [] fields algebra arguments slots storage;
    "../crates/perry-frontend/src/engine/types/" [#[verifier::exec_allows_no_decreases_clause]] unions joins records;
    "../crates/perry-mir/src/attrs/" [] keys absence;
    "../crates/perry-mir/src/facts/" [] requirements carriers;
    "../crates/perry-mir/src/" [] record;
    "../crates/perry-mir/src/types/" [] carrier;
    "../crates/perry-mir/src/ranges/" [] slack;
    "../crates/perry-mir/src/regex/" [] shape;
    "../src/link/" [] implementations;
}
checked!(@ [] bindings "../crates/perry-frontend/src/engine/types/idx/bindings.rs");
checked!(@ [] events "../crates/perry-frontend/src/engine/solve/events.rs");
#[vstd::prelude::verus_verify]
mod json {
    use vstd::prelude::*;
    pub(crate) use crate::sequence;
    include!("../runtime/abi/src/json/tags.rs");
}
checked!(@ [] schema "../runtime/abi/src/layout/schema.rs", "schema.rs");
checked!(@ [] choice "../runtime/json/src/choice.rs", "choice.rs");
checked!(@ [] catalog "../crates/perry-mir/src/types/kinds/catalog.rs", "catalog.rs");
#[verifier::loop_isolation(false)]
mod dense {
    use vstd::{prelude::*, std_specs::iter::IteratorSpec as _};
    include!("../crates/perry-frontend/src/engine/types/idx/dense.rs");
    include!("dense.rs");
}

use dense::IdxVec;
vstd::prelude::verus! { pub(crate) struct Instance { template: TemplateId, capture_owner: CaptureOwner, activation: dense::LocationSpan } }
use absence::Absence;
use catalog::ValueKind;
use events::Fact;
use form::{Layout, TyKind};
use index::{array_index, array_position};
use json::{Absent, ValueClass};
mod layout { pub(crate) use crate::numeric; pub mod descriptor { pub use crate::{native::{Repr,UnionKey},schema::Codec}; } }
use native::{dense_capacity, dense_indices};
use numeric::{Integer, Interval};
use range::Range;
use carriers::Demand;
use shape::RegexShape;
type Facts = adapters::Facts<IdxVec<LocId, Ty>, Fact>;
type TypeTable = adapters::Table<TyKind>;
mod heap { pub(crate) type ObjectId = u32; }
mod value {
    use crate::carriers::Demand;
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
