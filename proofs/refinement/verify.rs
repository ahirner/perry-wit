#![allow(dead_code, reason = "the specification has no callers at run time")]
#![crate_name = "perry_refinement"]

use vstd::prelude::verus;

macro_rules! scalars {
    ($($item:item)*) => {
        vstd::prelude::verus! { $(#[derive(vstd::prelude::Structural, PartialEq, Eq, Hash)] $item)* }
    };
}

pub(crate) use scalars;

#[path = "../model/structure.rs"]
mod structure;
mod data;
mod semantics;
mod facts;
mod terms;
mod operations;
mod state;
mod bindings;
mod source;
mod target;
mod confinement;
mod validator;
mod module;
mod replay;
mod composition;
mod wire;

const BUDGET: usize = 1_000_000;

fn main() {
    use data::{SourceModule, TargetModule};
    use wire::Wire;

    for line in std::io::stdin().lines() {
        let line = line.expect("validator input");
        let mut words = line.split_whitespace().map(|n| n.parse::<usize>().expect("integer"));
        let h = SourceModule::read(&mut words);
        let mut m = TargetModule::read(&mut words);
        assert!(words.next().is_none(), "trailing data");
        let mut reply = Vec::new();
        module::validate_module(&h, &mut m, BUDGET).write(&mut reply);
        println!("{}", wire::line(&reply));
    }
}
