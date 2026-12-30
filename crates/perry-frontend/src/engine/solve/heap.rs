//! Which objects a write changes, and what stays known about an object after it.
//!
//! A type names the objects that it describes, so a write through it changes those objects. A
//! write through a value of unknown type changes what the caller supplied, or any object that
//! dynamic code can hold.
use super::effects::{Actual, Added, Call, Place, Stored};
use super::property::{Change, Edit, Needs, Probe, Reach};
use super::*;
use crate::engine::types::ExprIdx;

#[derive(Default)]
struct History {
    edits: Vec<Edit>,
    /// Dynamic code can hold the object and write to it.
    exposed: bool,
}

#[derive(Default)]
pub(super) struct Heap<'h> {
    objects: HashMap<Ty, History>,
    /// What code stores in objects of unknown type.
    stores: Vec<(Edit, Ty)>,
    initializers: HashMap<LocalIdx, &'h Expr>,
}

/// The arguments of a call, with the expression of each that has one of its own.
pub(super) struct Inputs<'e> {
    pub(super) receiver: Option<(&'e Expr, Ty)>,
    pub(super) args: Vec<(Option<&'e Expr>, Ty)>,
    /// Where arguments of unknown number begin.
    pub(super) spread: Option<usize>,
}

impl<'e> Inputs<'e> {
    pub(super) fn of(receiver: Option<(&'e Expr, Ty)>) -> Self {
        Self {
            receiver,
            args: Vec::new(),
            spread: None,
        }
    }

    pub(super) fn plain(args: &[(&'e Expr, Ty)]) -> Self {
        Self {
            args: args.iter().map(|&(expr, ty)| (Some(expr), ty)).collect(),
            ..Self::of(None)
        }
    }

    pub(super) fn unknown() -> Self {
        Self {
            spread: Some(0),
            ..Self::of(None)
        }
    }
}

impl Property {
    pub(in crate::engine) fn symbol(types: &mut TypeTable, expr: &Expr) -> Self {
        match expr.known_symbol() {
            Some(name) => Self::Symbol(types.intern_name(&name)),
            None => Self::AnySymbol,
        }
    }

    /// The property that a computed key of type `ty` names.
    pub(super) fn computed(types: &mut TypeTable, ctx: &Context, ty: Ty) -> Option<Self> {
        match types.kind(ty) {
            TyKind::Bottom => None,
            TyKind::Literal(name) => Some(Self::Field(types.intern_symbol(ctx, name))),
            TyKind::Symbol => Some(Self::AnySymbol),
            TyKind::Number | TyKind::Int32 | TyKind::NumberLiteral(_) => Some(Self::Element),
            _ if types.converts_to_text(ty) => Some(Self::Text),
            _ => Some(Self::Any),
        }
    }
}

impl Heap<'_> {
    /// Whether dynamic code holds no reference to the object yet.
    pub(super) fn hides(&self, object: Ty) -> bool {
        (self.objects.get(&object)).is_none_or(|history| !history.exposed)
    }

    /// Whether a definition can change the attributes of a property of the object.
    pub(super) fn may_redefine(&self, object: Ty) -> bool {
        self.objects.get(&object).is_some_and(|history| {
            history.exposed
                || (history.edits.iter())
                    .any(|(change, _)| matches!(change, Change::Descriptor | Change::Accessor))
        })
    }
}

impl<'h> Solver<'h, '_> {
    pub(super) fn note_initializer(&mut self, local: LocalIdx, value: &'h Expr) {
        self.heap.initializers.insert(local, value);
    }

    /// The object that a value of unknown type is, where `expr` evaluates to that value.
    fn place_of(&self, owner: InstanceId, expr: &Expr) -> Place {
        if self.types.receivers(self.operand(expr)).is_some() {
            return Place::Dynamic;
        }
        match expr {
            Expr::This => Place::Receiver,
            Expr::LocalGet(id) => self.place_of_local(owner, *id),
            Expr::Object(_)
            | Expr::ObjectSpread { .. }
            | Expr::ObjectRest { .. }
            | Expr::Array(..)
            | Expr::ArraySpread(_)
            | Expr::New { .. }
            | Expr::JsonParse(_) => Place::Fresh,
            Expr::LocalSet(_, value)
            | Expr::ScopedTemp { body: value, .. }
            | Expr::PrivateGuard { object: value, .. }
            | Expr::ObjectFreeze(value)
            | Expr::ObjectSeal(value)
            | Expr::ObjectPreventExtensions(value)
            | Expr::ObjectAssign { target: value, .. } => self.place_of(owner, value),
            Expr::Sequence(parts) => match parts.last() {
                Some(last) => self.place_of(owner, last),
                None => Place::Fresh,
            },
            Expr::Conditional {
                then_expr: left,
                else_expr: right,
                ..
            }
            | Expr::Logical { left, right, .. } => {
                let place = self.place_of(owner, left);
                if place == self.place_of(owner, right) {
                    place
                } else {
                    Place::Dynamic
                }
            }
            Expr::Call { callee, args, .. } => {
                use perry_mir::Intrinsic::*;
                match hir_compat::runtime_call(callee, args) {
                    Some(hir_compat::RuntimeCall::Intrinsic(
                        JsonCreate | JsonCreateWith | JsonDescriptors | JsonNewError
                        | JsonDescriptor,
                        _,
                    )) => Place::Fresh,
                    Some(hir_compat::RuntimeCall::Intrinsic(
                        JsonSetPrototype | JsonDefineProperty | JsonDefineProperties,
                        [target, ..],
                    )) => self.place_of(owner, target),
                    _ => Place::Dynamic,
                }
            }
            _ => Place::Dynamic,
        }
    }

    fn place_of_local(&self, owner: InstanceId, id: LocalId) -> Place {
        let template = self.instances[owner].template;
        let Some(local) = self.index.local_idx(id) else {
            return Place::Dynamic;
        };
        let row = &self.index.locals.rows[local];
        if row.reassigned() || row.owner != template {
            return Place::Dynamic;
        }
        let view = self.index.view(template);
        let mut params = (u32::from(view.next_only())..).zip(view.source_params());
        if let Some((position, param)) = params.find(|(_, param)| param.id == id) {
            return if param.is_rest {
                Place::Fresh
            } else {
                Place::Parameter(position)
            };
        }
        match self.heap.initializers.get(&local) {
            Some(value) => self.place_of(owner, value),
            None => Place::Dynamic,
        }
    }

    /// The objects that a value of type `ty` can be, one place for each.
    fn places(&self, owner: InstanceId, expr: Option<&Expr>, ty: Ty) -> Vec<Place> {
        let mut places = Vec::new();
        for &arm in self.types.alternatives(ty) {
            if !self.may_be_object(arm) {
                continue;
            }
            match self.types.receivers(arm) {
                Some(named) => places.extend(
                    (self.types.alternatives(named).iter())
                        .filter(|&&object| self.types.may_reference(object))
                        .map(|&object| Place::Object(self.types.canonical(object))),
                ),
                None => places.push(expr.map_or(Place::Dynamic, |expr| self.place_of(owner, expr))),
            }
        }
        places
    }

    fn supplied_parameter(&self, owner: InstanceId, expr: Option<&Expr>) -> Option<u32> {
        match self.place_of(owner, expr?) {
            Place::Parameter(position) => Some(position),
            _ => None,
        }
    }

    /// One argument as the callee can name it, for each object that it can be.
    fn actuals(&mut self, owner: InstanceId, expr: Option<&Expr>, ty: Ty) -> Vec<Actual> {
        let parameter = self.supplied_parameter(owner, expr);
        let key = match (self.types.kind(ty), parameter) {
            (TyKind::String | TyKind::Dynamic, Some(position)) => Property::Argument(position),
            _ => Property::computed(self.types, self.ctx, ty).unwrap_or(Property::Any),
        };
        let stored = match parameter {
            Some(position) if ty == Ty::DYNAMIC => Stored::Parameter(position),
            _ => Stored::Type(ty),
        };
        let mut places = self.places(owner, expr, ty);
        if places.is_empty() {
            places.push(Place::Fresh);
        }
        (places.into_iter())
            .map(|place| Actual { place, key, stored })
            .collect()
    }

    pub(super) fn inputs(&mut self, receiver: Option<&'h Expr>, args: Arguments<'h>) -> Inputs<'h> {
        let mut inputs = Inputs::of(receiver.map(|expr| (expr, self.operand(expr))));
        for (expr, mode) in args.inputs() {
            let ty = self.operand(expr);
            if mode == ArgumentMode::Single {
                inputs.args.push((Some(expr), ty));
            } else if let Some(Layout::Tuple(items)) = self.types.layout(ty) {
                let items = self.types.ty_slice(items).iter();
                inputs.args.extend(items.map(|&item| (None, item)));
            } else {
                inputs.spread.get_or_insert(inputs.args.len());
                let stored = self.settled(ty);
                let item = self.types.listed(stored).unwrap_or(Ty::DYNAMIC);
                inputs.args.push((None, item));
            }
        }
        inputs
    }

    /// `owner` runs `target`, which writes what it writes on the given objects.
    pub(super) fn link_call(
        &mut self,
        owner: InstanceId,
        site: Option<ExprIdx>,
        target: InstanceId,
        inputs: &Inputs<'_>,
    ) {
        let view = self.index.view(self.instances[target].template);
        if matches!(view.property_call, Some(PropertyCall::Get)) {
            let key = property::supplied(&inputs.args, inputs.spread)
                .0
                .get(1)
                .map(|&(_, ty)| ty);
            self.record_typed_key(
                owner,
                Homes::ALL,
                key.unwrap_or(Ty::DYNAMIC),
                MemberRead::Exact,
            );
        }
        let receivers = match inputs.receiver {
            Some((expr, ty)) => self.places(owner, Some(expr), ty),
            None => vec![Place::Fresh],
        };
        let fixed = inputs.spread.unwrap_or(inputs.args.len());
        let mut arguments = Vec::new();
        for &(expr, ty) in &inputs.args[..fixed] {
            arguments.push(self.actuals(owner, expr, ty));
        }
        if inputs.spread.is_none() {
            let missing = Actual {
                place: Place::Fresh,
                key: Property::Any,
                stored: Stored::Type(Ty::VOID),
            };
            let count = view.source_params().count() + usize::from(view.next_only());
            arguments.resize(count.max(fixed), vec![missing]);
        }
        let arms = (arguments.iter().map(Vec::len))
            .chain([receivers.len()])
            .max()
            .unwrap_or(1);
        for arm in 0..arms {
            let call = Call {
                caller: owner,
                site,
                when: self.job_of(site),
                callee: target,
                receiver: receivers
                    .get(arm)
                    .or(receivers.last())
                    .copied()
                    .unwrap_or(Place::Fresh),
                args: (arguments.iter())
                    .filter_map(|arms| arms.get(arm).or(arms.last()).copied())
                    .collect(),
            };
            let mut added = Added::default();
            let calls = &mut self.writes.entry((owner, site)).or_default().calls;
            if !calls.iter().any(|&id| *self.effects.call(id) == call) {
                calls.push(self.effects.link(call, &mut added));
                self.facts.mark(Fact::Writes(owner));
            }
            self.publish_writes(added);
        }
    }

    pub(super) fn link_target(
        &mut self,
        owner: InstanceId,
        site: Option<ExprIdx>,
        target: CallTarget,
        inputs: &Inputs<'_>,
    ) {
        self.resolve_call(
            target,
            (),
            |solver, id| solver.link_call(owner, site, id, inputs),
            |_, (), ()| (),
            |solver| solver.record_write(owner, site, Write::Reentry),
        );
    }

    pub(super) fn publish_writes(&mut self, added: Added) {
        for function in added.grown {
            self.facts.mark(Fact::Effects(function));
        }
        for (function, write) in added.writes {
            let Write::Edit(place, edit, stored) = write else {
                continue;
            };
            match place {
                Place::Object(object) => self.edit_object(object, edit, stored),
                Place::Fresh => self.facts.publish(Reach::Named, edit),
                Place::Dynamic => self.edit_any(edit, stored),
                Place::Parameter(_) | Place::Receiver if self.instances[function].detached => {
                    self.edit_any(edit, stored);
                }
                _ => {}
            }
        }
    }

    /// The function can run from now on without a call that supplies its parameters.
    pub(super) fn detach(&mut self, function: InstanceId) {
        if self.runs_natively(function)
            || std::mem::replace(&mut self.instances[function].detached, true)
        {
            return;
        }
        let writes = self
            .effects
            .all(function)
            .map(|write| (function, write))
            .collect();
        self.publish_writes(Added {
            writes,
            ..Added::default()
        });
    }

    fn edit_any(&mut self, (change, key): Edit, stored: Stored) {
        let edit = property::filed((change, key));
        self.facts.publish(Reach::Dynamic, edit);
        self.reshape_dynamic(Needs::of_dynamic(edit, self.types));
        let store = (edit, stored.ty());
        if self.heap.stores.contains(&store) {
            return;
        }
        self.heap.stores.push(store);
        let exposed: Vec<_> = (self.heap.objects.iter())
            .filter(|(_, history)| history.exposed)
            .map(|(&object, _)| object)
            .collect();
        for object in exposed {
            self.constrain_layout(object, edit, store.1);
        }
    }

    /// Dynamic code stores in the object what it stores in any.
    fn receive_stores(&mut self, object: Ty) {
        if !self.private_rows.contains(object.index()) {
            for (edit, value) in self.heap.stores.clone() {
                self.constrain_layout(object, edit, value);
            }
        }
    }

    pub(super) fn edit_object(&mut self, object: Ty, edit: Edit, stored: Stored) {
        let object = self.types.canonical(object);
        let history = self.heap.objects.entry(object).or_default();
        let (change, key) = edit;
        let edit = property::filed((change, key));
        if !history.edits.contains(&edit) {
            history.edits.push(edit);
            self.facts.mark(Fact::Edits(object));
            self.facts.publish(Reach::Named, edit);
            if change != Change::Undeclared {
                self.types.keep_records(object);
            }
            if !key.names_element() {
                self.facts.reach(self.direct_homes(self.types.kind(object)));
            }
        }
        if stored != Stored::Placed {
            self.reshape(object, Needs::of_dynamic(edit, self.types));
            self.constrain_layout(object, edit, stored.ty());
        }
    }

    /// A write through any reference to an object changes the layout of the object.
    fn constrain_layout(&mut self, object: Ty, (change, key): Edit, value: Ty) {
        let value = match change {
            Change::Value => value,
            Change::Absent => {
                if self.type_may_be_array(object) && key.overlaps(Property::Element, self.types) {
                    self.facts.add_source(DynamicSource::SparseArrays);
                }
                Ty::VOID
            }
            _ => return,
        };
        if self.types.is_open(value) {
            return;
        }
        if change == Change::Value {
            if let (Property::Entry(slot), Some(Layout::Collection { .. })) =
                (key, self.types.layout(object))
            {
                self.write_slot(object, slot as usize, value);
            }
            if key.overlaps(Property::Element, self.types) {
                self.push_element(object, value);
            }
            if let Some(Layout::Dictionary(_)) = self.types.layout(object) {
                self.write_field(object, None, value);
            }
        }
        for field in self.own_fields(object) {
            if key.overlaps(Property::Field(field.name), self.types) {
                let name = self.types.name_str(field.name).to_owned();
                self.write_field(object, Some(&name), value);
            }
        }
    }

    /// `expr` of type `receiver` in `owner` changes under a key.
    pub(super) fn edit(
        &mut self,
        owner: InstanceId,
        site: Option<ExprIdx>,
        (expr, receiver): (&Expr, Ty),
        edit: Edit,
        value: Option<(&Expr, Ty)>,
    ) {
        let boxed = self.is_boxed(receiver);
        for arm in self.types.alternatives(receiver).to_vec() {
            if let Some(named) = self.types.receivers(arm) {
                let needs = if named == arm && !boxed {
                    Needs::of(edit, self.types)
                } else {
                    Needs::of_dynamic(edit, self.types)
                };
                self.reshape(named, needs);
            }
            if !boxed && let Some((_, ty)) = value {
                self.constrain_layout(arm, edit, ty);
            }
        }
        let stored = match value {
            Some((value, ty)) => match self.supplied_parameter(owner, Some(value)) {
                Some(position) if ty == Ty::DYNAMIC => Stored::Parameter(position),
                _ => Stored::Type(ty),
            },
            None => Stored::Type(Ty::VOID),
        };
        for place in self.places(owner, Some(expr), receiver) {
            let stored = match place {
                Place::Object(_) if !boxed && edit.0 == Change::Value => Stored::Placed,
                _ => stored,
            };
            self.record_write(owner, site, Write::Edit(place, edit, stored));
        }
    }

    /// Dynamic code can hold the object from now on.
    pub(super) fn expose(&mut self, object: Ty) {
        let object = self.types.canonical(object);
        let history = self.heap.objects.entry(object).or_default();
        if !std::mem::replace(&mut history.exposed, true) {
            self.facts.mark(Fact::Edits(object));
            self.settle_dynamic(object);
            self.receive_stores(object);
        }
    }

    /// Whether dynamic code can hold the object that `object` has become.
    pub(super) fn follow_object(&mut self, object: Ty) -> bool {
        let current = self.types.canonical(object);
        if current != object
            && let Some(history) = self.heap.objects.remove(&object)
        {
            let row = self.heap.objects.entry(current).or_default();
            for edit in history.edits {
                if !row.edits.contains(&edit) {
                    row.edits.push(edit);
                }
            }
            row.exposed |= history.exposed;
            self.facts.mark(Fact::Edits(object));
            self.facts.mark(Fact::Edits(current));
        }
        let exposed = (self.heap.objects.get(&current)).is_some_and(|history| history.exposed);
        if exposed {
            self.receive_stores(current);
        }
        exposed
    }

    pub(super) fn is_exposed(&mut self, reader: InstanceId, object: Ty) -> bool {
        self.facts.subscriptions.read(reader, Fact::Edits(object));
        (self.heap.objects.get(&object)).is_some_and(|history| history.exposed)
    }

    /// Whether an edit can answer `probe` for a value of type `ty`.
    pub(super) fn changed(&mut self, reader: InstanceId, ty: Ty, probe: Probe) -> bool {
        for arm in self.types.alternatives(ty).to_vec() {
            if !self.may_be_object(arm) {
                continue;
            }
            if self.is_boxed(arm) {
                if self
                    .facts
                    .published(self.types, reader, Reach::Named, probe)
                {
                    return true;
                }
                continue;
            }
            let exposed = self.is_exposed(reader, arm);
            let edits = self
                .heap
                .objects
                .get(&arm)
                .map(|history| &history.edits[..]);
            if (edits.unwrap_or_default().iter()).any(|&edit| probe.answered_by(edit, self.types))
                || exposed
                    && self
                        .facts
                        .published(self.types, reader, Reach::Dynamic, probe)
            {
                return true;
            }
        }
        false
    }

    pub(super) fn gains_member(&mut self, reader: InstanceId, ty: Ty, name: &str) -> bool {
        let key = Property::Field(self.types.intern_name(name));
        self.changed(reader, ty, Probe::Member(key))
    }

    /// The fields of a record, if its layout shows every property that it can have.
    pub(super) fn copy_shape(&mut self, reader: InstanceId, ty: Ty) -> Option<Vec<ObjectProp>> {
        self.shape(reader, ty, Change::Integrity)
    }

    /// Whether the layout of an object shows every property that can have code.
    pub(super) fn shows_code(&mut self, reader: InstanceId, ty: Ty) -> bool {
        let layout = self.types.layout(ty);
        if let Some(Layout::Record(_)) = layout {
            return self.shape(reader, ty, Change::Undeclared).is_some();
        }
        let holds_values = matches!(layout, Some(Layout::Dictionary(_)));
        let length = Property::Field(self.types.intern_name("length"));
        let object = self.types.canonical(ty);
        self.every_edit(reader, object, |(change, key)| match change {
            Change::Value => holds_values || key.is_of_list(length),
            Change::Descriptor | Change::Accessor | Change::Prototype => false,
            Change::Absent | Change::Integrity | Change::Undeclared => true,
        })
    }

    /// The fields of a record that only edits of its declared fields and `ignored` can change.
    fn shape(&mut self, reader: InstanceId, ty: Ty, ignored: Change) -> Option<Vec<ObjectProp>> {
        let fields = self.object_props_of(ty)?;
        let object = self.types.canonical(ty);
        let shown = |(change, key): Edit| match (change, key) {
            (Change::Value, Property::Field(name)) => fields.iter().any(|field| field.name == name),
            (Change::Absent | Change::Integrity, _) => true,
            _ => change == ignored,
        };
        self.every_edit(reader, object, shown).then_some(fields)
    }

    /// Records that a value of type `ty` was made from data.
    pub(super) fn note_parsed(&mut self, ty: Ty) {
        let mut parts = Vec::new();
        self.types.holds(ty, &mut |types, ty| {
            parts.extend(matches!(types.kind(ty), TyKind::Layout(Layout::Record(_))).then_some(ty));
            false
        });
        for part in parts {
            self.edit_object(part, (Change::Undeclared, Property::Any), Stored::Placed);
        }
    }

    fn every_edit(&mut self, reader: InstanceId, object: Ty, test: impl Fn(Edit) -> bool) -> bool {
        let exposed = self.is_exposed(reader, object);
        let edits = self
            .heap
            .objects
            .get(&object)
            .map(|history| &history.edits[..]);
        edits.unwrap_or_default().iter().all(|&edit| test(edit))
            && (!exposed || self.facts.all_published(reader, test))
    }

    /// Whether a value of type `ty` holds no object but itself.
    pub(super) fn holds_itself_only(&mut self, reader: InstanceId, ty: Ty) -> bool {
        let length = Property::Field(self.types.intern_name("length"));
        for arm in self.types.alternatives(ty).to_vec() {
            let parts = match self.types.layout(arm) {
                Some(Layout::Array(item)) => {
                    let object = self.types.canonical(arm);
                    let listed =
                        |(change, key): Edit| change == Change::Absent || key.is_of_list(length);
                    self.every_edit(reader, object, listed).then(|| vec![item])
                }
                Some(Layout::Record(_)) => self
                    .copy_shape(reader, arm)
                    .map(|fields| fields.into_iter().map(|field| field.ty).collect()),
                Some(_) => None,
                None if self.is_boxed(arm) => None,
                None => Some(Vec::new()),
            };
            if parts.is_none_or(|parts| parts.into_iter().any(|part| self.may_be_object(part))) {
                return false;
            }
        }
        true
    }

    /// Whether a write in the given place can replace the property `name` of `object`.
    fn replaces(&mut self, reader: InstanceId, object: Ty, name: &str, write: Write) -> bool {
        let field = Property::Field(self.types.intern_name(name));
        let length = name == "length";
        match write {
            Write::Local(_) => false,
            Write::Reentry => {
                self.changed(reader, object, Probe::Overwritten(field))
                    || length && self.changed(reader, object, Probe::Overwritten(Property::Item(0)))
            }
            Write::Edit(place, edit, _) => {
                let boxed = self.is_boxed(object);
                let reaches = match place {
                    Place::Object(edited) => boxed || self.types.canonical(edited) == object,
                    Place::Fresh => boxed,
                    Place::Parameter(_) | Place::Receiver | Place::Dynamic => {
                        boxed || self.is_exposed(reader, object)
                    }
                };
                reaches
                    && (Probe::Overwritten(field).answered_by(edit, self.types)
                        || length
                            && Probe::Overwritten(Property::Element).answered_by(edit, self.types))
            }
        }
    }

    /// Whether a write can change what the path read when a guard tested it.
    pub(super) fn overwrites_path<'s>(
        &mut self,
        reader: InstanceId,
        root: Option<LocalId>,
        fields: impl Iterator<Item = &'s str>,
        write: Write,
    ) -> bool {
        let mut ty = match root {
            Some(root) => {
                let slot = (self.index.local_idx(root))
                    .and_then(|local| self.local_location(reader, local));
                let Some(slot) = slot else { return true };
                self.read_slot(reader, slot)
            }
            None => match self.instances[reader].receiver {
                Some(Receiver::Class(class)) => self.class_insts[class].ty,
                Some(Receiver::Object(ty)) => ty,
                None => Ty::DYNAMIC,
            },
        };
        for name in fields {
            let mut held = Ty::BOTTOM;
            for arm in self.types.alternatives(ty).to_vec() {
                if !self.may_be_object(arm) {
                    continue;
                }
                if self.replaces(reader, arm, name, write) {
                    return true;
                }
                let slot = builtins::property_type(self.types, arm, name);
                if slot.is_none() && self.types.class_of(arm).is_some() && write == Write::Reentry {
                    return true;
                }
                held = self.types.join(held, slot.unwrap_or(Ty::DYNAMIC));
            }
            ty = held;
        }
        false
    }

    /// Whether an accessor that the program defines can run when code reads `key` of `ty`.
    fn runs_accessor(&mut self, reader: InstanceId, ty: Ty, key: Property) -> bool {
        self.changed(reader, ty, Probe::Accessor(key))
            || self.is_boxed(ty)
                && self.index.classes.values().any(|class| {
                    (class.members.iter()).any(|(member, _)| {
                        member.kind != MemberKind::Method
                            && key.overlaps(
                                Property::Field(self.types.intern_name(member.name)),
                                self.types,
                            )
                    })
                })
    }

    /// Boxes a receiver for a read of the property `name`, which only an accessor keeps.
    pub(super) fn box_receiver(&mut self, reader: InstanceId, receiver: Ty, name: &str) {
        let key = Property::Field(self.types.intern_name(name));
        if self.runs_accessor(reader, receiver, key) {
            self.make_dynamic(receiver);
        } else {
            self.view_dynamic(receiver);
        }
    }

    pub(super) fn property_key(
        &mut self,
        receiver: Ty,
        key: hir_compat::MemberKey<'_>,
    ) -> Option<Property> {
        use hir_compat::MemberKey::*;
        let receiver = self.types.strip_nullish(receiver).0;
        let kind = self.types.kind(receiver);
        let named = matches!(
            kind,
            TyKind::Layout(Layout::Record(_) | Layout::Dictionary(_) | Layout::Instance { .. })
        );
        let sequence = matches!(kind, TyKind::Layout(Layout::Array(_)));
        let position = match key {
            Named(name, _) => match perry_mir::array_index(name.as_bytes()) {
                Some(i) => i as usize,
                None => return Some(Property::Field(self.types.intern_name(name))),
            },
            Computed(expr, _) => {
                if matches!(expr, Expr::WellKnownSymbol(_) | Expr::SymbolFor(_)) {
                    return Some(Property::symbol(self.types, expr));
                }
                let ty = self.operand(expr);
                let position = match self.types.kind(ty) {
                    TyKind::Literal(name) => {
                        perry_mir::array_index(name.get(self.ctx).as_bytes()).map(|i| i as usize)
                    }
                    _ => hir_compat::tuple_position(expr),
                };
                match position {
                    Some(position) => position,
                    None => return Property::computed(self.types, self.ctx, ty),
                }
            }
        };
        Some(if sequence {
            Property::Element
        } else if named {
            Property::Field(self.types.intern_name(&position.to_string()))
        } else {
            Property::item(position)
        })
    }

    /// The keys that a member access of `owner` can name, one for each literal alternative.
    fn property_keys(
        &mut self,
        owner: InstanceId,
        receiver: Ty,
        key: hir_compat::MemberKey<'_>,
    ) -> Vec<Property> {
        if let hir_compat::MemberKey::Computed(expr, _) = key {
            let ty = self.operand(expr);
            if ty == Ty::STRING
                && let Some(position) = self.supplied_parameter(owner, Some(expr))
            {
                return vec![Property::Argument(position)];
            }
            if let TyKind::Union(_) = self.types.kind(ty) {
                return (self.types.alternatives(ty).to_vec().into_iter())
                    .filter_map(|ty| Property::computed(self.types, self.ctx, ty))
                    .collect();
            }
        }
        self.property_key(receiver, key).into_iter().collect()
    }

    /// Records what evaluating `expr`, whose operands have run, writes.
    pub(super) fn record_effects(
        &mut self,
        owner: InstanceId,
        site: ExprIdx,
        expr: &'h Expr,
        ty: Ty,
    ) {
        let resolution = (self.inst_sites[owner].get(site)).and_then(|entry| entry.resolution);
        self.link_site(owner, site, expr, resolution);
        let site = Some(site);
        if let Some(reference) = hir_compat::Reference::of(expr) {
            self.record_access(owner, site, expr, reference, ty, resolution);
            return;
        }
        if let Expr::Call { callee, args, .. } = expr
            && let Some(call) = hir_compat::runtime_call(callee, args)
        {
            use hir_compat::{LiteralOp, RuntimeCall::*};
            match call {
                Literal(LiteralOp::Accessor, [object, key, ..]) => {
                    self.edit_member(owner, site, object, key, Change::Accessor, None);
                }
                CopyArraySlots(first, rest) => {
                    let sources = std::iter::once(first).chain(rest);
                    let holes: Vec<_> = sources.map(|item| self.operand(item)).collect();
                    if (holes.into_iter()).any(|source| self.changed(owner, source, Probe::Holes)) {
                        self.leave_holes(owner, site, expr, ty);
                    }
                }
                Intrinsic(op, operands) => {
                    self.record_intrinsic(owner, site, op, operands.iter());
                }
                _ => {}
            }
            return;
        }
        if let Some((op, inputs)) = builtins::hir_intrinsic(expr, false) {
            let args = inputs.map_while(|input| match input {
                builtins::IntrinsicInput::Dynamic(operand) => operand,
                _ => None,
            });
            self.record_intrinsic(owner, site, op.kind(), args);
        }
        match expr {
            Expr::JsonParse(_) | Expr::JsonParseTyped { .. } | Expr::JsonParseWithReviver(..) => {
                self.note_parsed(ty);
            }
            Expr::ObjectAssign { target, sources } => {
                for source in sources {
                    self.copy_properties(owner, site, target, source, Change::Value);
                }
            }
            Expr::ObjectFreeze(object)
            | Expr::ObjectSeal(object)
            | Expr::ObjectPreventExtensions(object) => {
                let target = (object.as_ref(), self.operand(object));
                self.edit(
                    owner,
                    site,
                    target,
                    (Change::Integrity, Property::Any),
                    None,
                );
            }
            Expr::ArraySpread(items)
                if (items.iter()).any(|item| matches!(item, perry_hir::ir::ArrayElement::Hole)) =>
            {
                self.leave_holes(owner, site, expr, ty);
            }
            Expr::New { args, .. }
                if matches!(self.types.layout(ty), Some(Layout::Array(_)))
                    && matches!(args.as_slice(), [length]
                        if matches!(self.types.widened(self.operand(length)), Ty::NUMBER | Ty::INT32)) =>
            {
                self.leave_holes(owner, site, expr, ty);
            }
            _ => {}
        }
    }

    fn leave_holes(&mut self, owner: InstanceId, site: Option<ExprIdx>, array: &Expr, ty: Ty) {
        self.edit(
            owner,
            site,
            (array, ty),
            (Change::Absent, Property::Element),
            None,
        );
    }

    /// The property of `target` that a key names changes. A list that gets a value past its end
    /// or a longer length also gets holes.
    fn edit_property(
        &mut self,
        owner: InstanceId,
        site: Option<ExprIdx>,
        target: (&Expr, Ty),
        (change, key): Edit,
        value: Option<(&Expr, Ty)>,
    ) {
        self.edit(owner, site, target, (change, key), value);
        let length = Property::Field(self.types.intern_name("length"));
        if matches!(
            change,
            Change::Value | Change::Descriptor | Change::Accessor
        ) && (key.overlaps(length, self.types) || key.overlaps(Property::Element, self.types))
            && (self.type_may_be_array(target.1) || self.is_boxed(target.1))
        {
            let holes = (Change::Absent, Property::Element);
            self.edit(owner, site, target, holes, None);
        }
    }

    fn edit_member(
        &mut self,
        owner: InstanceId,
        site: Option<ExprIdx>,
        object: &Expr,
        key: &Expr,
        change: Change,
        value: Option<&Expr>,
    ) {
        let receiver = self.operand(object);
        let value = value.map(|value| (value, self.operand(value)));
        let key = hir_compat::MemberKey::computed(key, 0);
        for key in self.property_keys(owner, receiver, key) {
            self.edit_property(owner, site, (object, receiver), (change, key), value);
        }
    }

    /// How a definition changes a property. In the runtime, one that grants every attribute stores
    /// its value as an assignment does.
    fn definition<'e>(&self, owner: InstanceId, descriptor: &'e Expr) -> (Change, Option<&'e Expr>)
    where
        'h: 'e,
    {
        let Some(fields) = self.index.expressions.object_fields(descriptor) else {
            return (Change::Accessor, None);
        };
        let mut granted = 0;
        let mut stored = None;
        for (name, value) in fields {
            match (name, value) {
                ("value", value) => stored = Some(value),
                ("writable" | "enumerable" | "configurable", Expr::Bool(true)) => granted += 1,
                ("writable" | "enumerable" | "configurable", _) => {}
                _ => return (Change::Accessor, None),
            }
        }
        if granted == 3 && stored.is_some() && self.runs_natively(owner) {
            (Change::Value, stored)
        } else {
            (Change::Descriptor, None)
        }
    }

    /// `target` takes the own properties of `source`, or the ones that its descriptors define.
    fn copy_properties(
        &mut self,
        owner: InstanceId,
        site: Option<ExprIdx>,
        target: &Expr,
        source: &Expr,
        change: Change,
    ) {
        let to = (target, self.operand(target));
        let from = self.operand(source);
        let from = self.types.strip_nullish(from).0;
        if !self.may_be_object(from) {
            return;
        }
        match self.copy_shape(owner, from) {
            Some(fields) => {
                for field in fields {
                    let value = (change == Change::Value).then_some((source, field.ty));
                    let edit = (change, Property::Field(field.name));
                    self.edit_property(owner, site, to, edit, value);
                }
            }
            None => {
                let value = Some((source, Ty::DYNAMIC));
                self.edit_property(owner, site, to, (change, Property::Any), value);
            }
        }
    }

    fn record_intrinsic<'e>(
        &mut self,
        owner: InstanceId,
        site: Option<ExprIdx>,
        op: perry_mir::Intrinsic,
        mut args: impl Iterator<Item = &'e Expr>,
    ) {
        use perry_mir::Intrinsic::*;
        let Some(object) = args.next() else { return };
        let target = (object, self.operand(object));
        match op {
            JsonArrayPush => {
                let value = args.next().map(|value| {
                    let ty = self.operand(value);
                    let ty = self.settled(ty);
                    (value, self.types.listed(ty).unwrap_or(Ty::DYNAMIC))
                });
                self.edit(
                    owner,
                    site,
                    target,
                    (Change::Value, Property::Element),
                    value,
                );
                let length = Property::Field(self.types.intern_name("length"));
                let count = Some((object, Ty::NUMBER));
                self.edit(owner, site, target, (Change::Value, length), count);
            }
            JsonSetPrototype | JsonReflectSetPrototype => {
                self.edit(
                    owner,
                    site,
                    target,
                    (Change::Prototype, Property::Any),
                    None,
                );
            }
            NewCollectionEntry => {
                for (slot, value) in (0..).zip(args.take(2)) {
                    let stored = Some((value, self.operand(value)));
                    self.edit(
                        owner,
                        site,
                        target,
                        (Change::Value, Property::Entry(slot)),
                        stored,
                    );
                }
            }
            JsonPropertyWrite => {
                if let (Some(key), value) = (args.next(), args.next()) {
                    self.edit_member(owner, site, object, key, Change::Value, value);
                }
            }
            JsonReflectDelete => {
                if let Some(key) = args.next() {
                    self.edit_member(owner, site, object, key, Change::Absent, None);
                }
            }
            JsonDefineProperty | JsonReflectDefineProperty => {
                if let Some(key) = args.next() {
                    let (change, stored) = args.next().map_or((Change::Accessor, None), |fields| {
                        self.definition(owner, fields)
                    });
                    self.edit_member(owner, site, object, key, change, stored);
                }
            }
            JsonDefineProperties => {
                if let Some(source) = args.next() {
                    self.copy_properties(owner, site, object, source, Change::Accessor);
                }
            }
            JsonSpreadProperties => {
                if let Some(source) = args.next() {
                    self.copy_properties(owner, site, object, source, Change::Value);
                }
            }
            _ => {}
        }
    }

    fn record_access(
        &mut self,
        owner: InstanceId,
        site: Option<ExprIdx>,
        expr: &'h Expr,
        reference: hir_compat::Reference<'h>,
        ty: Ty,
        resolution: Option<SiteResolution>,
    ) {
        let hir_compat::Reference {
            object,
            key,
            access,
        } = reference;
        let receiver = self.operand(object);
        let prototype = key.name() == Some("__proto__") && !self.runs_natively(owner);
        if prototype {
            self.facts.flags.reads_prototype = true;
            self.facts.add_source(DynamicSource::BoxedCall);
        }
        let value = match access {
            hir_compat::Access::Read => None,
            hir_compat::Access::Assign(value) => Some((value, self.operand(value))),
            hir_compat::Access::Update { .. } => Some((expr, ty)),
            hir_compat::Access::Delete => {
                for key in self.property_keys(owner, receiver, key) {
                    self.edit(owner, site, (object, receiver), (Change::Absent, key), None);
                }
                return;
            }
        };
        let keys = self.property_keys(owner, receiver, key);
        if matches!(resolution, Some(SiteResolution::DynamicMember))
            && (keys.iter()).any(|&key| self.runs_accessor(owner, receiver, key))
        {
            self.record_write(owner, site, Write::Reentry);
        }
        let Some(value) = value else { return };
        if matches!(resolution, Some(SiteResolution::Accessor(_))) {
            return;
        }
        if prototype {
            let edit = (Change::Prototype, Property::Any);
            self.edit(owner, site, (object, receiver), edit, None);
            return;
        }
        for key in keys {
            let edit = (Change::Value, key);
            self.edit_property(owner, site, (object, receiver), edit, Some(value));
        }
    }

    /// Links the calls that the expression resolved to.
    fn link_site(
        &mut self,
        owner: InstanceId,
        index: ExprIdx,
        expr: &'h Expr,
        resolution: Option<SiteResolution>,
    ) {
        use crate::source::Callee;
        use SiteResolution::*;
        let site = Some(index);
        if let Some(args) = hir_compat::super_arguments(expr)
            && let Some(class) = self.instances[owner].receiver.and_then(Receiver::class)
        {
            let inputs = self.inputs(None, args);
            if let Some(parent) = self.class_insts[class].parent {
                self.link_constructor(owner, site, parent, &inputs);
            }
            if let Some(init) = self.class_insts[class].initializer {
                self.link_call(owner, site, init, &Inputs::of(None));
            }
        }
        let Some(resolution) = resolution else { return };
        match resolution {
            ClassNew(class) => {
                if let Ok((args, ..)) = crate::source::constructors::arguments(expr) {
                    let inputs = self.inputs(None, Arguments::Plain(args));
                    self.link_constructor(owner, site, class, &inputs);
                }
            }
            Call(target) | Forward { target, .. } => {
                let inputs = match resolution.source_call(expr) {
                    Some(call) => {
                        let receiver = match call.callee {
                            Callee::Value(callee) => {
                                hir_compat::member(callee).map(|(object, _)| object)
                            }
                            Callee::Apply { receiver, .. } => receiver,
                            _ => None,
                        };
                        self.inputs(receiver, call.args)
                    }
                    None => {
                        let receiver = hir_compat::member(expr).map(|(object, _)| object);
                        self.inputs(receiver, Arguments::Plain(&[]))
                    }
                };
                self.link_target(owner, site, target, &inputs);
            }
            Accessor(call) => {
                let (object, value) = match hir_compat::Reference::of(expr) {
                    Some(reference) => (
                        Some(reference.object),
                        match reference.access {
                            hir_compat::Access::Assign(value) => Some(value),
                            _ => None,
                        },
                    ),
                    None => match expr {
                        Expr::StringCoerce(inner) | Expr::TemplateStringCoerce(inner) => {
                            (Some(inner.as_ref()), None)
                        }
                        _ => (None, None),
                    },
                };
                let receiver = object.map(|object| (object, self.operand(object)));
                if let Some(get) = call.getter() {
                    self.link_call(owner, site, get, &Inputs::of(receiver));
                }
                if let Some(set) = call.setter() {
                    let ty = value.map_or(Ty::NUMBER, |value| self.operand(value));
                    let inputs = Inputs {
                        args: vec![(value, ty)],
                        ..Inputs::of(receiver)
                    };
                    self.link_call(owner, site, set, &inputs);
                }
            }
            Primitive { conversions, .. } => {
                let operands: [Option<&Expr>; 2] = match expr {
                    Expr::Binary { left, right, .. } | Expr::Compare { left, right, .. } => {
                        [Some(left), Some(right)]
                    }
                    Expr::Unary { operand, .. } => [Some(operand), None],
                    _ => [None, None],
                };
                for (target, operand) in conversions.into_iter().zip(operands) {
                    if let Some(target) = target {
                        let receiver = operand.map(|operand| (operand, self.operand(operand)));
                        self.link_call(owner, site, target, &Inputs::of(receiver));
                    }
                }
            }
            CollectionNew(_, CollectionInit::Populate(target)) => {
                let args = hir_compat::call_arguments(expr).unwrap_or_default();
                let inputs = self.inputs(None, Arguments::Plain(args));
                self.link_call(owner, site, target, &inputs);
            }
            Promise { executor, .. } => {
                self.link_target(owner, site, executor.call, &Inputs::unknown());
            }
            TimerStart { helper } => {
                let call = self.helpers.timers[helper].cb_call;
                self.link_target(owner, None, call, &Inputs::unknown());
            }
            DisplayException { cases, .. } => {
                let cases = self.exception_displays[cases].iter();
                for target in cases.filter_map(|case| case.method).collect::<Vec<_>>() {
                    self.link_target(owner, site, target, &Inputs::of(None));
                }
            }
            Generator { driver } => {
                let home = if driver.is_some() {
                    Home::AsyncGeneratorPrototype
                } else {
                    Home::GeneratorPrototype
                };
                self.read_home(owner, home);
            }
            Super(_) => self.record_write(owner, site, Write::Reentry),
            _ => {
                for call in resolution.immediate_calls() {
                    self.link_target(owner, site, call, &Inputs::unknown());
                }
            }
        }
    }

    fn link_constructor(
        &mut self,
        owner: InstanceId,
        site: Option<ExprIdx>,
        class: ClassInstId,
        inputs: &Inputs<'_>,
    ) {
        let mut next = Some(class);
        while let Some(class) = next {
            let instance = &self.class_insts[class];
            next = instance.parent.filter(|_| instance.ctor_inst.is_none());
            for target in instance.constructor_calls().collect::<Vec<_>>() {
                self.link_target(owner, site, target.call(true), inputs);
            }
        }
    }
}
