verus! {
impl View for Offsets {
    type V=Seq<usize>;
    closed spec fn view(&self)->Seq<usize> {
        match self {Offsets::Empty=>seq![], Offsets::One(i)=>seq![*i], Offsets::Two(p)=>p@, Offsets::Many(v)=>v@}
    }
}
}
