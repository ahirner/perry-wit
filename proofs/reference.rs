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
#[verifier::prophetic]
pub closed spec fn binds<'h,T,E,F:FnMut(&'h Expr)->Result<T,E>>(
    e:&'h Expr,f:F,out:Result<Option<(Reference<'h,T>,Option<&'h Expr>)>,E>
)->bool {
    let at=|e:&'h Expr,i:T| f.ensures((e,),Ok(i));
    let recv=|a:Option<Box<Expr>>,b:Option<T>| match a {Some(x)=>b matches Some(i) && at(&*x,i),None=>b is None};
    let source=(out->Ok_0->Some_0).1;
    let address=|o:&'h Expr,k:MemberKey<'h>,r:Reference<'h,T>| at(o,r.object) && match k {
        MemberKey::Named(n,i)=>r.key==MemberKey::Named(n,i) && source is None,
        MemberKey::Computed(t,i)=>r.key matches MemberKey::Computed(x,j) && i==j && at(t,x) && source==Some(t),
    };
    let v=out->Ok_0;
    let r=(v->Some_0).0;
    let named=|o:&'h Expr,n:&String,i:u32| source is None && at(o,r.object) && (r.key matches MemberKey::Named(s,j) && i==j && s@==n@);
    let indexed=|o:&'h Expr,x:&'h Expr,i:u32| exists |k:MemberKey<'h>| #[trigger] computed(x,i,k) && address(o,k,r);
    let sets=|x:&'h Expr| r.access matches Access::Assign(y) && at(x,y);
    let load=|o:&'h Expr| if v is None {read(o,None)} else {
        exists |b:&'h Expr,k:MemberKey<'h>| #[trigger] read(o,Some((b,k))) && address(b,k,r)
    };
    match out {
        Err(err)=>exists |x:&'h Expr| f.ensures((x,),Err(err)),
        Ok(_)=>match e {
            Expr::In{property,object}=>v is Some && r.access is Has && indexed(object,property,0),
            Expr::ReflectGet{target,key,receiver} => v is Some && address(target,MemberKey::Computed(&**key,0),r)
                && (r.access matches Access::ReflectGet(b) && recv(*receiver,b)),
            Expr::ReflectSet{target,key,value,receiver} => v is Some && address(target,MemberKey::Computed(&**key,0),r)
                && (r.access matches Access::ReflectSet(y,b) && at(value,y) && recv(*receiver,b)),
            Expr::PropertySet{object,property,value,byte_offset,..} => v is Some && sets(value)
                && named(object,property,*byte_offset),
            Expr::IndexSet{object,index,value,byte_offset,..} |
            Expr::PutValueSet{target:object,key:index,value,byte_offset,..} |
            Expr::Uint8ArraySet{array:object,index,value,element_offset:byte_offset} =>
                v is Some && sets(value) && indexed(object,index,*byte_offset),
            Expr::PropertyUpdate{object,property,op,prefix,strict,byte_offset,..} => v is Some
                && named(object,property,*byte_offset)
                && r.access==(Access::Update{op,prefix:*prefix,strict:*strict}),
            Expr::IndexUpdate{object,index,op,prefix,strict,byte_offset,..} => v is Some
                && indexed(object,index,*byte_offset) && r.access==(Access::Update{op,prefix:*prefix,strict:*strict}),
            Expr::UrlSetPathname{url,value} => v is Some && sets(value) && address(url,MemberKey::Named("pathname",0),r),
            Expr::Delete(target) => load(target) && (v is Some ==> r.access is Delete),
            _ => load(e) && (v is Some ==> r.access is Read),
        }
    }
}
}
