//! The verification crate shares the production modules directly. Every
//! executable item in a checked module is in scope, including new items.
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

macro_rules! structural_order {
    ($name:ty,$v:ident=>$rank:expr) => {
        verus! {
            impl vstd::std_specs::cmp::PartialOrdSpecImpl for $name {
                open spec fn obeys_partial_cmp_spec()->bool {true}
                open spec fn partial_cmp_spec(&self,other:&Self)->Option<core::cmp::Ordering>{
                    Some(self.by_rank(other))
                }
            }
            impl vstd::std_specs::cmp::OrdSpecImpl for $name {
                open spec fn obeys_cmp_spec()->bool {true}
                open spec fn cmp_spec(&self,other:&Self)->core::cmp::Ordering{ self.by_rank(other) }
            }
            impl $name {
                pub open(crate) spec fn by_rank(self,other:&Self)->core::cmp::Ordering {
                    let a={let $v=self; $rank};
                    let b={let $v=*other; $rank};
                    vstd::std_specs::cmp::OrdSpec::cmp_spec(&a,&b)
                }
            }
        }
    };
}

mod coverage;
mod laws;
mod fixed_point;
#[vstd::prelude::verus_verify]
pub mod join {
    use vstd::prelude::*;
    use crate::laws::*;
    include!("../runtime/abi/src/join.rs");
    verus!{
broadcast use {strict,reflexive};
pub trait Evidence:Order<()>+Structural {}
impl<T:Order<()>+Structural> Evidence for T {}
}
}
use crate as engine;
use crate as solve;
checked!(keys, "../crates/perry-frontend/src/engine/types/idx/keys.rs");
use keys::*;

checked!(words, "../crates/perry-frontend/src/engine/types/idx/words.rs", "words.rs");
use words::{OriginWord,OriginNode,LEAF_WORDS};
mod dense { include!("../crates/perry-frontend/src/engine/types/idx/dense.rs"); }
use dense::IdxVec;
use crate::keys::sealed;
#[path = "records.rs"]
mod records_spec;
checked!(records, "../crates/perry-frontend/src/engine/types/records.rs");

#[path = "../runtime/abi/src/layout/numeric.rs"]
mod numeric;
#[path = "numeric.rs"]
mod numeric_spec;

use numeric::{Integer, Interval};
#[path = "../crates/perry-mir/src/facts/carriers.rs"]
mod carriers;
#[path = "carriers.rs"]
mod carrier_spec;

checked!(absence[Absence], "absence.rs", "../crates/perry-mir/src/attrs/absence.rs");
pub use absence::Absence;
checked!(shape[RegexShape], "../crates/perry-mir/src/regex/shape.rs");
pub use shape::RegexShape;
use carriers::{ArgumentDomain, Range, Fact, ResultDomain};
checked!(value, "../crates/perry-mir/src/facts/value.rs", "value.rs");

checked!(sharing, "../crates/perry-mir/src/facts/rewrite/sharing.rs", "sharing.rs");

use value::{ValueState,Demand,Width};
checked!(ports, "../crates/perry-mir/src/facts/ports.rs", "ports.rs");

use ports::{Argument,Contract,Delta,Port,declared};
checked!(binding, "../crates/perry-mir/src/facts/binding.rs", "choices.rs", "family.rs", "selecting.rs", "signals.rs");

checked!(pub scan, "../crates/perry-mir/src/scan.rs", "scan.rs");
checked!(pub worklist, "../crates/perry-mir/src/worklist.rs", "worklist.rs");

checked!(requirements, "../crates/perry-mir/src/facts/requirements.rs", "requirements.rs");

extern crate self as perry_mir;
checked!(catalog, "../crates/perry-mir/src/types/kinds/catalog.rs");
pub use catalog::ValueKind;
checked!(form, "../crates/perry-frontend/src/engine/types/idx/form.rs", "numbers.rs");
use form::{Form,CellKind};

mod lattice;

checked!(algebra, "../crates/perry-frontend/src/engine/types/algebra.rs", "admission.rs");
use records::{Join,Structure};
use fields::Storage;
checked!(fields, "../crates/perry-frontend/src/engine/types/fields.rs", "storage.rs");

checked!(sorted, "../crates/perry-frontend/src/engine/sorted.rs", "sorted.rs");

checked!(scheduling, "../crates/perry-frontend/src/engine/solve/scheduling.rs", "scheduling.rs");

checked!(unions, "../crates/perry-frontend/src/engine/types/unions.rs", "unions.rs");

mod types { pub(crate) use crate::{keys::*,Form,records::Structure,dense::materialize}; }

checked!(execution, "../crates/perry-frontend/src/narrowing/execution.rs", "execution.rs");
use execution::{Delivery,Execution};

checked!(events, "../crates/perry-frontend/src/engine/solve/events.rs", "events.rs");

use scheduling::Reader;
checked!(subscriptions, "../crates/perry-frontend/src/engine/solve/subscriptions.rs", "subscriptions.rs");

extern crate self as perry_rt_sys;
checked!(pub json, "../runtime/abi/src/json/tags.rs");
checked!(lookup, "../runtime/std/src/json/properties/read.rs", "lookup.rs");

checked!(decimal, "../runtime/abi/src/json/index.rs", "decimal.rs");
pub use decimal::array_index;

type LocalId=u32;
checked!(property[Provenance], "property.rs", "../crates/perry-frontend/src/engine/solve/property.rs");

use property::{Part,Property,Inventory,Selector,Provenance,Members,Value};
use memo as cache;
checked!(memo, "../crates/perry-frontend/src/engine/solve/origins/inventory/cache.rs", "memo.rs");
checked!(transfer, "../crates/perry-frontend/src/engine/solve/origins/inventory/transfer.rs", "../crates/perry-frontend/src/engine/solve/origins/inventory/transfer/inspection.rs", "boundary.rs", "ratchet.rs", "drain.rs", "discharge.rs", "notifications.rs", "complexity.rs", "publication.rs", "seeds.rs", "connections.rs", "link_cost.rs", "source_updates.rs", "inspection.rs");

checked!(walk, "../crates/perry-frontend/src/engine/types/idx/sets.rs", "intern.rs", "../crates/perry-frontend/src/engine/solve/origins/walk.rs", "walk.rs", "radix.rs", "changes.rs", "partition.rs");
checked!(slots, "../crates/perry-frontend/src/engine/solve/origins/slots.rs", "slots.rs");
checked!(pub protocol, "protocol.rs", "../crates/perry-frontend/src/engine/solve/protocol.rs");
use protocol::Runtime;
checked!(sites,"../crates/perry-frontend/src/engine/solve/sites.rs");
