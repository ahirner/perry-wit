use super::{
    HashMap, Idx, InstanceId, Slot, TypeTable,
    member::{Edit, Key, Member, Port},
    property::Property,
};
use crate::engine::types::{Aggregate, Body, PropertiesId, Site, Storage, Ty, TypeListId};
use perry_hir::ir::{CompareOp, UpdateOp};
use perry_mir::site::{Extent, Sequence};
use perry_mir::{
    Carrier,
    movement::Projection,
    site::{Crossing, Instruction, Wire},
};
use std::rc::Rc;

pub(super) type Directories = HashMap<u32, Rc<HashMap<u32, bool>>>;

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures forall |t:&TypeTable| #[trigger] current(&out,t)))]
pub(super) fn directories() -> Directories {
    HashMap::default()
}

pub(super) enum Addressing {
    Fields(Rc<HashMap<u32, bool>>),
    Tuple(usize),
    Array,
    Text,
    Native(pliron::r#type::TypeHandle),
    Undefined,
    General,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Addressing {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns *self))]
    pub(super) fn share(&self) -> Self {
        match self {
            Self::Fields(names) => Self::Fields(names.clone()),
            Self::Tuple(n) => Self::Tuple(*n),
            Self::Array => Self::Array,
            Self::Text => Self::Text,
            Self::Native(h) => Self::Native(*h),
            Self::Undefined => Self::Undefined,
            Self::General => Self::General,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires current(old(dirs),t),ensures current(final(dirs),t),
        table(&*out,t.data.props(id))))]
    pub(super) fn declared(
        t: &TypeTable,
        id: PropertiesId,
        dirs: &mut Directories,
    ) -> Rc<HashMap<u32, bool>> {
        let mut names = HashMap::default();
        let key = id.0;
        if let Some(keys) = dirs.get(&key) {
            return keys.clone();
        }
        let props = t.object_slice(id);
        names.reserve(props.len());
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            table(&names,props@.take(i as int))
        ))]
        for i in 0..props.len() {
            let k = props[i].name.index() as u32;
            let required = !props[i].optional;
            if required || !names.contains_key(&k) {
                names.insert(k, required);
            }
        }
        let set = Rc::new(names);
        dirs.insert(key, set.clone());
        set
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires current(old(dirs),t),ensures current(final(dirs),t),out.exact(t,*s)))]
    pub(super) fn for_storage(t: &TypeTable, s: &Carrier<Storage>, dirs: &mut Directories) -> Self {
        let mut names = HashMap::default();
        match &s.present {
            Storage::Typed(h)
                if *h == t.registers().never
                    && matches!(s.absent, Some(perry_mir::Absence::Undefined)) =>
            {
                return Self::Undefined;
            }
            Storage::Typed(h) if *h == t.registers().string => return Self::Text,
            Storage::Typed(h) => return Self::Native(*h),
            Storage::Fixed(Aggregate::Record(id)) => {
                return Self::Fields(Self::declared(t, *id, dirs));
            }
            Storage::Fixed(Aggregate::Tuple(id)) => return Self::Tuple(t.ty_slice(*id).len()),
            Storage::Fixed(Aggregate::Array(_)) => return Self::Array,
            Storage::Projected(k) => {
                return match t.kind(k.ty) {
                    crate::engine::types::TyKind::ListLiteral => Self::Array,
                    crate::engine::types::TyKind::RecordLiteral(p) => {
                        Self::Fields(Self::declared(t, p, dirs))
                    }
                    _ => Self::General,
                };
            }
            Storage::Composite(b) => match &**b {
                Body::List(_) => return Self::Array,
                Body::Values(tags, row) if tags.is_empty() => {
                    let cols = &row.fields;
                    names.reserve(cols.len());
                    #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                        hash_map_inv(&names),forall |n:crate::NameId| #[trigger] names@.contains_key(n.at() as u32)==
                            cols@.take(i as int).any(|f:crate::records::Column|f.key()==n)
                    ))]
                    for i in 0..cols.len() {
                        names.insert(cols[i].name().index() as u32, true);
                    }
                }
                _ => return Self::General,
            },
            _ => return Self::General,
        }
        Self::Fields(Rc::new(names))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(requires self.valid(),returns self.permits(key)))]
    fn accepts(&self, key: Property) -> bool {
        match (self, key) {
            (Self::Fields(names), Property::Field(n)) => names.contains_key(&(n.index() as u32)),
            (Self::Tuple(length), Property::Item(i)) => (i as usize) < *length,
            (Self::Array, Property::Item(_)) => true,
            _ => false,
        }
    }
}

pub(super) struct RegisterPlan {
    pub(super) source: Slot,
    pub(super) kept: bool,
    pub(super) site: Site,
    pub(super) optional: bool,
    pub(super) addressing: Addressing,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Address {
    Key,
    Index,
    Length,
    Get(Getter),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Getter {
    BufferLength,
    Buffer,
    Offset,
    Count,
    Bytes,
    Width,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Getter {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==getter(t,h,n)))]
    pub(super) fn select(
        t: &TypeTable,
        h: pliron::r#type::TypeHandle,
        n: crate::engine::types::NameId,
    ) -> Option<Self> {
        use crate::engine::types::TyKind::Native;
        use crate::engine::types::same;
        let name = t.bytes(n);
        if matches!(t.kind(t.buffer),Native(k) if k==h) {
            return if same(name, b"byteLength") {
                Some(Self::BufferLength)
            } else {
                None
            };
        }
        let getter = if same(name, b"length") {
            Self::Count
        } else if same(name, b"byteLength") {
            Self::Bytes
        } else if same(name, b"byteOffset") {
            Self::Offset
        } else if same(name, b"buffer") {
            Self::Buffer
        } else if same(name, b"BYTES_PER_ELEMENT") {
            Self::Width
        } else {
            return None;
        };
        let views = t.ty_slice(t.views);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            forall |j:int| 0<=j<i ==> t.form(#[trigger] views[j])!=Native(h)
        ))]
        for i in 0..views.len() {
            if matches!(t.kind(views[i]),Native(k) if k==h) {
                return Some(getter);
            }
        }
        None
    }
}

pub(super) struct MemberInstruction {
    pub(super) address: Address,
    pub(super) require_present: bool,
    pub(super) command: Instruction<Ty, super::member::Reference>,
}

#[derive(Clone, Copy)]
pub(super) enum Iterand<'a> {
    Member(&'a MemberInstruction),
    Arguments(Slot),
}

impl Iterand<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.storage()))]
    pub(super) fn storage(self) -> Slot {
        match self {
            Self::Member(m) => m.command.value.storage(),
            Self::Arguments(slot) => slot,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.indexed()))]
    pub(super) fn indexed(self) -> bool {
        matches!(self, Self::Member(m) if !matches!(m.command.route,perry_mir::site::Route::General))
    }
}

pub(super) struct Traversal<'a> {
    pub source: Iterand<'a>,
    pub destination: Slot,
    pub extent: Extent,
    pub first: usize,
    pub guard: CompareOp,
    pub step: UpdateOp,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Traversal<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=> ensures out.scans(source,destination,extent,first)))]
    pub(super) fn new(
        source: Iterand<'a>,
        destination: Slot,
        extent: Extent,
        first: usize,
    ) -> Self {
        let cursor = Self {
            source,
            destination,
            extent,
            first,
            guard: CompareOp::Lt,
            step: UpdateOp::Increment,
        };
        proof_decl! {cursor.spread(source.storage(),destination,first);}
        cursor
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl MemberInstruction {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=> ensures self.iterates(out)))]
    pub(super) fn traversal(&self) -> Option<Traversal<'_>> {
        let Edit::Sequence(Sequence::Each(extent), destination) = self.command.value.edit else {
            return None;
        };
        Some(Traversal::new(
            Iterand::Member(self),
            destination,
            extent,
            0,
        ))
    }
}

#[derive(Clone, Copy)]
pub(super) struct Contract {
    pub(super) params: TypeListId,
    pub(super) result: Ty,
}

pub(super) enum Conversion {
    Identity,
    Adapt,
}

pub(super) struct FramePlan {
    pub(super) template: super::TemplateId,
    pub(super) calls: Vec<usize>,
    pub(super) receiver: Option<crate::engine::relation::OriginId>,
    pub(super) owner: InstanceId,
    pub(super) registers: Rc<Vec<RegisterPlan>>,
    pub(super) captures: Vec<perry_mir::capture::Capture>,
    pub(super) result: Instruction<Ty, Slot>,
    pub(super) boundary: Option<(crate::engine::construction::Signature, Conversion)>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FramePlan {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.source==self.result.storage,
        out.target==if self.result.storage==t.registers.integer {t.registers.number} else {self.result.storage}))]
    pub(super) fn source_result(&self, t: &TypeTable) -> perry_mir::movement::Movement {
        let source = self.result.storage;
        let types = t.registers();
        perry_mir::movement::Movement {
            source,
            target: if source == types.integer {
                types.number
            } else {
                source
            },
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires
        actual==v.image().ty,
        self.at_wire(port) matches Some(c) ==> (actual==c.source ==> c.inhabits(w.table(),*types,v.image())),
        ensures match self.at_wire(port) {
            Some(c) if c.source==actual=>out matches Some((t,y)) && t==c.target && c.observed::<W>(w,*types,v,y),
            _=>out.is_none(),
        }))]
    pub(super) fn transmit<W: Projection>(
        &self,
        port: Wire,
        actual: pliron::r#type::TypeHandle,
        w: W,
        v: W::Value,
        types: &perry_mir::RegisterTypes,
    ) -> Option<(pliron::r#type::TypeHandle, W::Value)> {
        let c = self.crossing(port)?;
        if c.source != actual {
            return None;
        }
        Some((c.target, c.send(w, v, types)?))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(returns self.at_wire(port)))]
    pub(super) fn crossing(&self, port: Wire) -> Option<Crossing<Ty, Slot>> {
        match &self.boundary {
            Some((s, _)) => match port {
                Wire::Parameter(i) | Wire::Argument(i) => {
                    if i >= s.params.len() || i >= self.registers.len() {
                        return None;
                    }
                    let slot = self.owner.local(i as u32);
                    self.registers[i]
                        .site
                        .command(slot, true)
                        .cross(port, s.params[i])
                }
                Wire::Result | Wire::Reply => self.result.cross(port, s.result),
            },
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires m.base<self.registers@.len(),m.receiver<self.registers@.len(),
        m.key matches Key::Computed(k) ==> k<self.registers@.len(),
        self.registers@[m.base as int].addressing.valid(),self.registers@[m.receiver as int].addressing.valid(),
        ensures self.addresses(t,m,out)))]
    pub(super) fn member(&self, t: &TypeTable, m: Member) -> MemberInstruction {
        let r = m.bind(self.owner);
        let at = r.storage();
        let receiver = &self.registers[at.0.1 as usize];
        let list = matches!(receiver.addressing, Addressing::Array);
        let types = t.registers();
        let address = match m.key {
            Key::Fixed(Property::Field(name))
                if (list || matches!(receiver.addressing, Addressing::Text))
                    && t.is_length(name)
                    && matches!(m.edit, Edit::Data(Port::Read(_)) | Edit::ReflectGet(_)) =>
            {
                Address::Length
            }
            Key::Fixed(Property::Field(name))
                if matches!(m.edit, Edit::Data(_) | Edit::ReflectGet(_))
                    && matches!(m.edit.port(),Port::Read(r) if matches!(self.registers.get(r as usize),Some(k) if k.site.storage!=types.dynamic)) =>
            {
                match receiver.addressing {
                    Addressing::Native(h) => match Getter::select(t, h, name) {
                        Some(g) => Address::Get(g),
                        None => Address::Key,
                    },
                    _ => Address::Key,
                }
            }
            Key::Fixed(Property::Item(_)) if list => Address::Index,
            Key::Computed(key) if list => {
                let key_type = self.registers[key as usize].site.storage;
                if key_type == types.number || key_type == types.integer {
                    Address::Index
                } else {
                    Address::Key
                }
            }
            _ => Address::Key,
        };
        let direct = m.base == m.receiver
            && matches!(
                m.edit,
                Edit::Data(_) | Edit::Has(_) | Edit::ReflectGet(_) | Edit::ReflectSet(..)
            )
            && (!matches!(address, Address::Key)
                || matches!(m.key, Key::Fixed(k) if receiver.addressing.accepts(k)));
        // The boundary checks the record once. Its individual fields have their own types.
        let access = match receiver.site.access {
            perry_mir::site::Access::Validate(_) => perry_mir::site::Access::Direct,
            access => access,
        };
        let local = Site::at(receiver.site.storage, access);
        let native = if r.edit.sequence().is_some() {
            list
        } else {
            direct
        };
        MemberInstruction {
            require_present: receiver.optional,
            address,
            command: local.command(r, native),
        }
    }
}
