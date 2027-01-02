#![allow(dead_code)]
#![crate_name = "perry_refinement"]

use vstd::prelude::verus;

#[path = "../model/structure.rs"]
mod structure;
mod data;
mod records;
mod known;
mod decision;
mod normal;
mod trace;
mod env;
mod types;
mod source;
mod layout;
mod target;
mod correspondence;
mod validator;
mod examples;

mod wire;

fn main() {
    use data::{Hir, Mir};
    use wire::{Query, Wire};

    for line in std::io::stdin().lines() {
        let line = line.expect("validator input");
        let mut words = line.split_whitespace().map(|n| n.parse::<usize>().expect("integer"));
        let query = Query::read(&mut words);
        let h = Hir::read(&mut words);
        let mut reply = Vec::new();
        match query {
            Query::Admit => source::admit(&h).write(&mut reply),
            Query::Validate => validator::validate(&h, &Mir::read(&mut words)).write(&mut reply),
        }
        assert!(words.next().is_none(), "trailing data");
        println!("{}", wire::line(&reply));
    }
}
