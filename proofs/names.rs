use vstd::std_specs::char::{to_ascii_lowercase,to_ascii_uppercase,is_ascii_alphanumeric};
verus! {
pub open spec fn spelling(s:Seq<char>,pascal:bool)->(Seq<char>,bool)
    decreases s.len()
{
    if s.len()==0 { (seq![],pascal) } else {
        let c=s.last();
        let (prefix,cap)=spelling(s.drop_last(),pascal);
        if is_ascii_alphanumeric(c) {
            (prefix.push(if cap { to_ascii_uppercase(c) } else if s.len()==1 { to_ascii_lowercase(c) } else { c }), false)
        } else { (prefix,true) }
    }
}
}
