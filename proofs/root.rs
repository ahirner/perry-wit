use crate::{movement::{Operand,Machine},site::Access};
verus! {
impl FramePlan {
    pub(super) open spec fn port(self,port:Wire)->Option<Crossing<Ty,Slot>> {
        let into=port is Parameter || port is Reply;
        let paired=|contract,value,wire,guest| Some(Crossing{contract,value,port,
            source:if into{wire}else{guest},target:if into{guest}else{wire}});
        match (self.boundary,port) {
            (Some((s,_)),Wire::Parameter(i) | Wire::Argument(i))=>if i<s.params@.len() && i<self.registers@.len(){
                let site=self.registers@[i as int].site;
                match site.access {
                    Access::Validate(t)=>paired(t,self.owner.at(i as u32),s.params@[i as int],site.storage),
                    _=>None,
                }
            } else {None},
            (Some((s,_)),Wire::Result | Wire::Reply)=>match self.result.route {
                Route::Validate(t)=>paired(t,self.result.value,s.result,self.result.storage),
                _=>None,
            },
            _=>None,
        }
    }
}

pub(super) closed spec fn getter(t:&TypeTable,h:pliron::r#type::TypeHandle,n:crate::NameId)->Option<Getter>{
    let s=t.spelling(n);
    if t.form(t.buffer)==crate::TyKind::Native(h) {
        if s==b"byteLength"@ {Some(Getter::BufferLength)} else {None}
    } else if exists |i:int| 0<=i<t.members(t.views).len() && t.form(#[trigger] t.members(t.views)[i])==crate::TyKind::Native(h) {
        if s==b"length"@ {Some(Getter::Count)}
        else if s==b"byteLength"@ {Some(Getter::Bytes)}
        else if s==b"byteOffset"@ {Some(Getter::Offset)}
        else if s==b"buffer"@ {Some(Getter::Buffer)}
        else if s==b"BYTES_PER_ELEMENT"@ {Some(Getter::Width)}
        else {None}
    }else{None}
}
}
