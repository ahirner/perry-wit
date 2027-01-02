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
mod contracts;
mod cuts;
mod machine;
mod source;
mod target;
mod validator;
mod module;
mod replay;
mod composition;
mod wire;
mod plans;

const BUDGET: usize = 1_000_000;

fn main() {
    use data::{SourceModule, TargetModule};
    use wire::Wire;

    for line in std::io::stdin().lines() {
        let line = line.expect("validator input");
        let mut words = line.split_whitespace().map(|n| n.parse::<usize>().expect("integer"));
        let mut h = SourceModule::read(&mut words);
        let mut m = TargetModule::read(&mut words);
        assert!(words.next().is_none(), "trailing data");
        for f in &mut h.functions { plans::keep_private(f, BUDGET); }
        for f in &mut m.functions { plans::keep_private_cells(f, BUDGET); }
        let plans = m.functions.iter().map(|f| plans::plan(&h.functions, f, BUDGET)).collect();
        let mut reply = Vec::new();
        module::validate_module(&h, &m, &plans, BUDGET).write(&mut reply);
        println!("{}", wire::line(&reply));
    }
}
