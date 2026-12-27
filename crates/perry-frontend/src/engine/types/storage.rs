use super::{Collection, Layout, Ty, TyKind, TypeTable};
use perry_mir::BuiltinHome;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum UnionFamily {
    Aggregate,
    Scalar,
    Boxed,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Storage {
    Record,
    Dictionary,
    Dynamic,
    Array,
    Tuple(Ty),
    Collection(Collection),
    Iterator(Ty),
    Promise,
    Function,
    Instance(Ty),
    Native(BuiltinHome),
    Regex,
    Timer,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TyKind {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.storage(ty)))]
    pub(super) fn storage(self, ty: Ty) -> Option<Storage> {
        match self {
            Self::Layout(Layout::Record(_)) => Some(Storage::Record),
            Self::Layout(Layout::Dictionary(Ty::DYNAMIC)) => Some(Storage::Dynamic),
            Self::Layout(Layout::Dictionary(_)) => Some(Storage::Dictionary),
            Self::Layout(Layout::Array(_)) => Some(Storage::Array),
            Self::Layout(Layout::Tuple(_)) => Some(Storage::Tuple(ty)),
            Self::Layout(Layout::Collection {
                class: Collection::Iterator(_),
                ..
            }) => Some(Storage::Iterator(ty)),
            Self::Layout(Layout::Collection { class, .. }) => Some(Storage::Collection(class)),
            Self::Layout(Layout::Promise(..)) => Some(Storage::Promise),
            Self::Layout(Layout::Function(_)) => Some(Storage::Function),
            Self::Layout(Layout::Instance { .. }) => Some(Storage::Instance(ty)),
            Self::Native(home) => Some(Storage::Native(home)),
            Self::Regex(_) => Some(Storage::Regex),
            Self::Timer => Some(Storage::Timer),
            _ => None,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures native(self, members@, out)))]
    pub(super) fn shared_storage(&self, members: &[Ty]) -> UnionFamily {
        let (mut storage, mut scalar) = (None, false);
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant stored(self, members@, it.index@ as int, storage, scalar)))]
        for &member in members {
            let kind = self.kind(member);
            scalar |= kind.scalar().is_some()
                || matches!(kind, TyKind::Integer(domain) if domain.bits() <= 32);
            if let Some(next) = kind.storage(member) {
                if matches!(storage, Some(held) if held != next) {
                    return UnionFamily::Boxed;
                }
                storage = Some(next);
            }
        }
        match storage {
            _ if !scalar => UnionFamily::Aggregate,
            None | Some(Storage::Record | Storage::Native(BuiltinHome::Uint8ArrayPrototype)) => {
                UnionFamily::Scalar
            }
            Some(_) => UnionFamily::Boxed,
        }
    }
}
