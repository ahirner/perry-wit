use perry_hir::ir::Expr;

pub enum MemberKey<'h, T = &'h Expr> {
    Named(&'h str, u32),
    Computed(T, u32),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'h> MemberKey<'h> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures computed(expr,offset,out)))]
    pub(crate) fn computed(expr: &'h Expr, offset: u32) -> Self {
        match expr {
            Expr::String(name) if perry_mir::array_index(name.as_str().as_bytes()).is_none() => {
                Self::Named(name, offset)
            }
            _ => Self::Computed(expr, offset),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures read(callee,out)))]
pub(crate) fn member(callee: &Expr) -> Option<(&Expr, MemberKey<'_>)> {
    match callee {
        Expr::TextDecoderEncoding(value) => Some((value, MemberKey::Named("encoding", 0))),
        Expr::UrlGetSearchParams(value) => Some((value, MemberKey::Named("searchParams", 0))),
        Expr::TextDecoderFatal(value) => Some((value, MemberKey::Named("fatal", 0))),
        Expr::TextDecoderIgnoreBom(value) => Some((value, MemberKey::Named("ignoreBOM", 0))),
        Expr::PropertyGet {
            object,
            property,
            byte_offset,
            ..
        } => Some((object, MemberKey::Named(property, *byte_offset))),
        Expr::IndexGet {
            object,
            index,
            byte_offset,
            ..
        } => Some((object, MemberKey::computed(index, *byte_offset))),
        Expr::Uint8ArrayGet {
            array,
            index,
            element_offset,
        } => Some((array, MemberKey::computed(index, *element_offset))),
        _ => None,
    }
}

pub enum Access<'h, T = &'h Expr> {
    Read,
    Assign(T),
    ReflectGet(Option<T>),
    ReflectSet(T, Option<T>),
    Update {
        op: &'h perry_hir::ir::BinaryOp,
        prefix: bool,
        strict: bool,
    },
    Delete,
    Has,
}

pub struct Reference<'h, T> {
    pub object: T,
    pub key: MemberKey<'h, T>,
    pub access: Access<'h, T>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'h, T> Reference<'h, T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires forall |e:&Expr| visit.requires((e,)),
        ensures binds(expr,visit,out)))]
    pub fn bind<E, F: FnMut(&'h Expr) -> Result<T, E>>(
        expr: &'h Expr,
        mut visit: F,
    ) -> Result<Option<(Self, Option<&'h Expr>)>, E> {
        use Access::*;
        use MemberKey::*;
        let (object, key, access): (&Expr, MemberKey<'h>, Access<'h>) = match expr {
            Expr::In { property, object } => {
                let (key, source) = match MemberKey::computed(property, 0) {
                    Named(s, at) => (Named(s, at), None),
                    Computed(x, at) => (Computed(visit(x)?, at), Some(x)),
                };
                return Ok(Some((
                    Reference {
                        key,
                        object: visit(object)?,
                        access: Has,
                    },
                    source,
                )));
            }
            Expr::ReflectGet {
                target,
                key,
                receiver,
            } => (
                target,
                Computed(key, 0),
                ReflectGet(match receiver {
                    Some(r) => Some(&**r),
                    None => None,
                }),
            ),
            Expr::ReflectSet {
                target,
                key,
                value,
                receiver,
            } => (
                target,
                Computed(key, 0),
                ReflectSet(
                    value,
                    match receiver {
                        Some(r) => Some(&**r),
                        None => None,
                    },
                ),
            ),
            Expr::UrlSetPathname { url, value } => (url, Named("pathname", 0), Assign(value)),
            Expr::PropertySet {
                object,
                property,
                value,
                byte_offset,
                ..
            } => (object, Named(property, *byte_offset), Assign(value)),
            Expr::IndexSet {
                object,
                index,
                value,
                byte_offset,
                ..
            }
            | Expr::PutValueSet {
                target: object,
                key: index,
                value,
                byte_offset,
                ..
            }
            | Expr::Uint8ArraySet {
                array: object,
                index,
                value,
                element_offset: byte_offset,
            } => (
                object,
                MemberKey::computed(index, *byte_offset),
                Assign(value),
            ),
            Expr::PropertyUpdate {
                object,
                property,
                byte_offset,
                op,
                prefix,
                strict,
                ..
            } => (
                object,
                Named(property, *byte_offset),
                Update {
                    op,
                    prefix: *prefix,
                    strict: *strict,
                },
            ),
            Expr::IndexUpdate {
                object,
                index,
                byte_offset,
                op,
                prefix,
                strict,
                ..
            } => (
                object,
                MemberKey::computed(index, *byte_offset),
                Update {
                    op,
                    prefix: *prefix,
                    strict: *strict,
                },
            ),
            Expr::Delete(target) => {
                let Some((object, key)) = member(target) else {
                    return Ok(None);
                };
                (object, key, Delete)
            }
            _ => {
                let Some((object, key)) = member(expr) else {
                    return Ok(None);
                };
                (object, key, Read)
            }
        };
        let object = visit(object)?;
        let (key, source) = match key {
            Named(n, at) => (Named(n, at), None),
            Computed(expr, at) => (Computed(visit(expr)?, at), Some(expr)),
        };
        let access = match access {
            Read => Read,
            Assign(e) => Assign(visit(e)?),
            ReflectSet(e, receiver) => ReflectSet(
                visit(e)?,
                match receiver {
                    Some(r) => Some(visit(r)?),
                    None => None,
                },
            ),
            ReflectGet(receiver) => ReflectGet(match receiver {
                Some(r) => Some(visit(r)?),
                None => None,
            }),
            Update { op, prefix, strict } => Update { op, prefix, strict },
            Delete => Delete,
            Has => Has,
        };
        Ok(Some((
            Reference {
                object,
                key,
                access,
            },
            source,
        )))
    }
}
