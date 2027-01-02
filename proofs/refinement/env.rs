use vstd::prelude::*;

verus! {

pub type Bindings = Vec<(usize, usize)>;

pub open spec fn resolve(scope: Seq<(usize, usize)>, id: usize) -> Option<usize>
    decreases scope.len()
{
    if scope.len() == 0 { None }
    else if scope.last().0 == id { Some(scope.last().1) }
    else { resolve(scope.drop_last(), id) }
}

pub fn lookup(scope: &Bindings, id: usize) -> (v: Option<usize>)
    ensures v == resolve(scope@, id)
{
    let mut i = scope.len();
    assert(scope@.take(i as int) =~= scope@);
    while i != 0
        invariant
            i <= scope.len(),
            resolve(scope@.take(i as int), id) == resolve(scope@, id),
        decreases i
    {
        assert(scope@.take(i as int).drop_last() =~= scope@.take(i - 1));
        assert(scope@.take(i as int).last() == scope@[i - 1]);
        i -= 1;
        if scope[i].0 == id { return Some(scope[i].1); }
    }
    None
}

}
