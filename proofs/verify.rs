#![crate_name = "perry"]
#![feature(proc_macro_hygiene)]

macro_rules! checked {
    ($name:ident, $($file:expr),+) => {
        #[vstd::prelude::verus_verify]
        #[verifier::loop_isolation(false)]
        mod $name { use vstd::{prelude::*, std_specs::iter::IteratorSpec as _}; $(include!($file);)+ }
    };
}


macro_rules! focus {
    ($name:ident, $($file:expr),+) => {
        #[verifier::loop_isolation(false)]
        mod $name { use vstd::{prelude::*, std_specs::iter::IteratorSpec as _}; $(include!($file);)+ }
    };
}

macro_rules! sources {
    ($root:literal; $($kind:ident $name:ident $(+ $proof:literal)*;)+) => {
        $($kind!($name, concat!($root, stringify!($name), ".rs") $(, $proof)*);)+
    };
}

extern crate self as perry_mir;
extern crate self as perry_hir;
extern crate self as perry_input;
extern crate self as perry_contract;
extern crate self as pliron;
use crate as engine;
use crate as solve;
mod adapters;
use adapters::*;

#[path = "hir.rs"] mod ir;
checked!(operation, "../crates/perry-input/src/operation.rs");
checked!(reference, "../crates/perry-input/src/hir_compat/reference/terms.rs");
focus!(names, "../crates/perry-contract/src/names/case.rs");
checked!(kind, "../crates/perry-frontend/src/engine/types/idx/observe.rs");

sources!("../crates/perry-frontend/src/engine/";
    checked relation + "relations.rs";
    checked postings + "postings.rs";
    focus construction;
);
sources!("../crates/perry-frontend/src/engine/types/";
    checked values + "notation.rs";
    checked unions + "unions.rs";
    focus representation;
    focus choice;
    focus records + "fields.rs";
);
sources!("../crates/perry-frontend/src/engine/solve/";
    checked arithmetic;
    checked body;
    checked property + "property.rs";
    checked member + "member.rs";
    checked fact + "fact.rs";
    checked agenda + "agenda.rs" + "call_input.rs";
    checked packet + "packet.rs";
    focus dependencies;
    focus index + "index.rs";
    focus transfer + "transfer.rs";
    focus instances + "instances.rs";
    focus kernel + "kernel.rs";
    focus contexts;
    checked bindings + "generations.rs";
    focus projection + "projection.rs";
    focus root + "root.rs";
);
sources!("../crates/perry-mir/src/";
    checked worklist + "worklist.rs";
    checked domain + "precision.rs";
    checked capture;
    checked movement + "transport.rs";
    checked site;
    focus absence;
);
focus!(carrier, "../crates/perry-mir/src/types/carrier.rs");
sources!("../runtime/abi/src/";
    checked conversion + "conversion.rs";
    focus join + "order.rs";
);
focus!(numeric, "../runtime/abi/src/layout/numeric.rs", "envelope.rs");
focus!(json, "../runtime/abi/src/json/tags.rs");
focus!(native, "../runtime/abi/src/layout/native.rs");

pub use operation::{Math, Routine, Stream};
use relation::{Slot, OriginId, InstanceId};
use reference::{Access, MemberKey, Reference};
use property::{Part, Property, Provenance, Value};
use transfer::Reader;
use records::{Cell, Record};
use carrier::Carrier;
use json::{Absent, ValueClass};
use absence::Absence;
mod types {
    pub(crate) use crate::{numeric::Integer, adapters::*, carrier::Carrier, TyKind,
        records::{Cell, Child, Columns, Fields, Filter, Record}, representation::{Label, same},
        choice::{Body, Checked, Need, Decision, Recipes, Storage, Access, Site},
        unions::extend as extend_types};
}
