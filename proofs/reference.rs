use vstd::string::*;
verus! {
pub(crate) open spec fn computed(e:&Expr,i:u32,k:MemberKey) -> bool {
    match e {
        Expr::String(n) if crate::array_position(vstd::utf8::encode_utf8(n@)) is None =>
            k matches MemberKey::Named(s,j) && i==j && s@==n@,
        _ => k==MemberKey::Computed(e,i),
    }
}
pub(crate) open spec fn read(e:&Expr,out:Option<(&Expr,MemberKey)>) -> bool {
    match e {
        Expr::PropertyGet{object,property,byte_offset,..} => out matches Some((o,MemberKey::Named(n,i))) && o==&**object && n@==property@ && i==*byte_offset,
        Expr::IndexGet{object,index,byte_offset,..} | Expr::Uint8ArrayGet{array:object,index,element_offset:byte_offset} =>
            out matches Some((o,k)) && o==&**object && computed(index,*byte_offset,k),
        Expr::TextDecoderEncoding(v) => out==Some((&**v,MemberKey::Named("encoding",0))),
        Expr::UrlGetSearchParams(v) => out==Some((&**v,MemberKey::Named("searchParams",0))),
        Expr::TextDecoderFatal(v) => out==Some((&**v,MemberKey::Named("fatal",0))),
        Expr::TextDecoderIgnoreBom(v) => out==Some((&**v,MemberKey::Named("ignoreBOM",0))),
        _ => out is None,
    }
}
pub closed spec fn extracts(e:&Expr,out:Option<Reference>) -> bool {
    match e {
        Expr::ReflectGet{target,key,receiver} => out matches Some(r) && r.object==&**target && r.key==MemberKey::Computed(key,0) && r.access==Access::ReflectGet(match receiver { Some(r)=>Some(&**r),None=>None }),
        Expr::ReflectSet{target,key,value,receiver} => out matches Some(r) && r.object==&**target && r.key==MemberKey::Computed(key,0) && r.access==Access::ReflectSet(value,match receiver { Some(r)=>Some(&**r),None=>None }),
        Expr::PropertySet{object,property,value,byte_offset,..} =>
            out matches Some(r) && r.object==&**object && r.access==Access::Assign(value) && (r.key matches MemberKey::Named(n,i) && n@==property@ && i==*byte_offset),
        Expr::IndexSet{object,index,value,byte_offset,..} |
        Expr::PutValueSet{target:object,key:index,value,byte_offset,..} |
        Expr::Uint8ArraySet{array:object,index,value,element_offset:byte_offset} =>
            out matches Some(r) && r.object==&**object && r.access==Access::Assign(value) && computed(index,*byte_offset,r.key),
        Expr::PropertyUpdate{object,property,op,prefix,strict,byte_offset,..} =>
            out matches Some(r) && r.object==&**object && r.access==(Access::Update{op,prefix:*prefix,strict:*strict}) && (r.key matches MemberKey::Named(n,i) && n@==property@ && i==*byte_offset),
        Expr::IndexUpdate{object,index,op,prefix,strict,byte_offset,..} =>
            out matches Some(r) && r.object==&**object && r.access==(Access::Update{op,prefix:*prefix,strict:*strict}) && computed(index,*byte_offset,r.key),
        Expr::UrlSetPathname{url,value} =>
            out matches Some(r) && r.object==&**url && r.key==MemberKey::Named("pathname",0) && r.access==Access::Assign(value),
        Expr::Delete(target) => match out { Some(r) => read(target,Some((r.object,r.key))) && r.access is Delete, None => read(target,None) },
        _ => match out { Some(r) => read(e,Some((r.object,r.key))) && r.access is Read, None => read(e,None) },
    }
}
}
