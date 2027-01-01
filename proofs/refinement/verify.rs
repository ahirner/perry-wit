#![allow(dead_code)]
#![crate_name = "perry_refinement"]

use vstd::prelude::verus;

#[path = "../model/structure.rs"]
mod structure;
mod data;
mod records;
mod trace;
mod env;
mod source;
mod layout;
mod target;
mod correspondence;
mod validator;
mod examples;

mod wire;

fn main() {
    use data::{Hir, Mir};
    use wire::Wire;

    for line in std::io::stdin().lines() {
        let line = line.expect("validator input");
        let mut words = line.split_whitespace().map(|n| n.parse::<usize>().expect("integer"));
        let kind = words.next().expect("query");
        let h = Hir::read(&mut words);
        let accepted = match kind {
            wire::ADMIT => source::admit(&h),
            wire::VALIDATE => validator::validate(&h, &Mir::read(&mut words)),
            _ => panic!("unknown query"),
        };
        assert!(words.next().is_none(), "trailing data");
        println!("{accepted}");
    }
}
