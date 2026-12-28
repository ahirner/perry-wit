use perry_hir::ir::Expr;

#[derive(Clone, Copy)]
pub(crate) enum MemberKey<'h> {
    Named(&'h str, u32),
    Computed(&'h Expr, u32),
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

    pub(crate) fn offset(self) -> u32 {
        match self {
            Self::Named(_, offset) | Self::Computed(_, offset) => offset,
        }
    }
    pub(crate) fn expression(self) -> Option<&'h Expr> {
        match self {
            Self::Computed(index, _) => Some(index),
            Self::Named(..) => None,
        }
    }

    pub(crate) fn name(self) -> Option<&'h str> {
        match self {
            Self::Named(name, _) => Some(name),
            Self::Computed(..) => None,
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

#[derive(Clone, Copy)]
pub(crate) enum Access<'h> {
    Read,
    Assign(&'h Expr),
    Update {
        op: &'h perry_hir::ir::BinaryOp,
        prefix: bool,
        strict: bool,
    },
    Delete,
}

#[derive(Clone, Copy)]
pub(crate) struct Reference<'h> {
    pub(crate) object: &'h Expr,
    pub(crate) key: MemberKey<'h>,
    pub(crate) access: Access<'h>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'h> Reference<'h> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures extracts(expr,out)))]
    pub(crate) fn of(expr: &'h Expr) -> Option<Self> {
        use Access::*;
        use MemberKey::*;
        let (object, key, access): (&Expr, _, _) = match expr {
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
            } => (
                object,
                MemberKey::computed(index, *byte_offset),
                Assign(value),
            ),
            Expr::PutValueSet {
                target,
                key,
                value,
                byte_offset,
                ..
            } => (
                target,
                MemberKey::computed(key, *byte_offset),
                Assign(value),
            ),
            Expr::Uint8ArraySet {
                array,
                index,
                value,
                element_offset,
            } => (
                array,
                MemberKey::computed(index, *element_offset),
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
                let (object, key) = member(target)?;
                (object, key, Delete)
            }
            _ => {
                let (object, key) = member(expr)?;
                (object, key, Read)
            }
        };
        Some(Self {
            object,
            key,
            access,
        })
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == !(self.access is Read)))]
    pub(crate) fn writes(self) -> bool {
        !matches!(self.access, Access::Read)
    }
}
