verus! {
impl<T> View for Postings<T> {
    type V=Seq<T>;
    closed spec fn view(&self)->Seq<T> {
        match self {Postings::Empty=>seq![], Postings::One(i)=>seq![*i], Postings::Two(p)=>p@, Postings::Many(v)=>v@}
    }
}
}
