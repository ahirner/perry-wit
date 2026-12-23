use vstd::prelude::*;

verus! {
proof fn smoke(n: nat)
    ensures n < n + 1,
{}
}
