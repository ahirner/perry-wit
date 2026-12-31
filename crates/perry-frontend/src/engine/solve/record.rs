use super::effects::{Actual, Added, Call, Place, Stored};
use super::property::{Change, Edit, Needs, Probe};
use super::writes::At;
use super::*;
use crate::engine::types::ExprIdx;
use std::rc::Rc;

pub(super) struct Inputs<'e> {
    pub(super) receiver: Option<(&'e Expr, Ty)>,
    pub(super) args: Vec<(Option<&'e Expr>, Ty)>,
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

impl<'h> Solver<'h, '_> {
    pub(super) fn note_initializer(&mut self, local: LocalIdx, value: &'h Expr) {
        self.heap.initializers.insert(local, value);
    }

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

    pub(super) fn link_call(
        &mut self,
        at @ (owner, site): At,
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
            let call = Rc::new(Call {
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
            });
            let mut added = Added::default();
            let calls = &mut self.writes.entry(at).or_default().calls;
            if !calls.contains(&call) {
                calls.push(Rc::clone(&call));
                self.effects.link(call, &mut added);
                self.facts.mark(Fact::Writes(owner));
            }
            self.publish_writes(added);
        }
    }

    pub(super) fn link_target(&mut self, at: At, target: CallTarget, inputs: &Inputs<'_>) {
        self.resolve_call(
            target,
            (),
            |solver, id| solver.link_call(at, id, inputs),
            |_, (), ()| (),
            |solver| solver.record_write(at, Write::Reentry),
        );
    }

    pub(super) fn edit(
        &mut self,
        at @ (owner, _): At,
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
            self.record_write(at, Write::Edit(place, edit, stored));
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

    pub(super) fn record_effects(
        &mut self,
        owner: InstanceId,
        site: ExprIdx,
        expr: &'h Expr,
        ty: Ty,
    ) {
        let resolution = (self.inst_sites[owner].get(&site)).and_then(|entry| entry.resolution);
        let at = (owner, Some(site));
        self.link_site(at, expr, resolution);
        if let Some(reference) = hir_compat::Reference::of(expr) {
            self.record_access(at, expr, reference, ty, resolution);
            return;
        }
        if let Expr::Call { callee, args, .. } = expr
            && let Some(call) = hir_compat::runtime_call(callee, args)
        {
            use hir_compat::{LiteralOp, RuntimeCall::*};
            match call {
                Literal(LiteralOp::Accessor, [object, key, ..]) => {
                    self.edit_member(at, object, key, Change::Accessor, None);
                }
                CopyArraySlots(first, rest) => {
                    let sources = std::iter::once(first).chain(rest);
                    let holes: Vec<_> = sources.map(|item| self.operand(item)).collect();
                    if (holes.into_iter()).any(|source| self.changed(owner, source, Probe::Holes)) {
                        self.leave_holes(at, expr, ty);
                    }
                }
                Intrinsic(op, operands) => {
                    self.record_intrinsic(at, op, operands.iter());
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
            self.record_intrinsic(at, op.kind(), args);
        }
        match expr {
            Expr::JsonParse(_) | Expr::JsonParseTyped { .. } | Expr::JsonParseWithReviver(..) => {
                self.note_parsed(ty);
            }
            Expr::ObjectAssign { target, sources } => {
                for source in sources {
                    self.copy_properties(at, target, source, Change::Value);
                }
            }
            Expr::ObjectFreeze(object)
            | Expr::ObjectSeal(object)
            | Expr::ObjectPreventExtensions(object) => {
                let target = (object.as_ref(), self.operand(object));
                self.edit(at, target, (Change::Integrity, Property::Any), None);
            }
            Expr::ArraySpread(items)
                if (items.iter()).any(|item| matches!(item, perry_hir::ir::ArrayElement::Hole)) =>
            {
                self.leave_holes(at, expr, ty);
            }
            Expr::New { args, .. }
                if matches!(self.types.layout(ty), Some(Layout::Array(_)))
                    && matches!(args.as_slice(), [length]
                        if matches!(self.types.widened(self.operand(length)), Ty::NUMBER | Ty::INT32)) =>
            {
                self.leave_holes(at, expr, ty);
                self.outgrow_elements(at, (expr, ty), self.spelled_number(&args[0]));
            }
            _ => {}
        }
    }

    fn spelled_number(&self, expr: &'h Expr) -> Option<f64> {
        let initializer = match expr {
            Expr::LocalGet(id) => (self.index.local_idx(*id))
                .filter(|&local| !self.index.locals.rows[local].reassigned())
                .and_then(|local| self.heap.initializers.get(&local).copied()),
            _ => None,
        };
        hir_compat::spelled_number(initializer.unwrap_or(expr))
    }

    /// Compiled arrays end at the longest dense length. An array that is certain to get a longer
    /// one is created as a dynamic array, which keeps its far elements as properties.
    fn outgrow_elements(&mut self, at: At, array: (&Expr, Ty), length: Option<f64>) {
        let dense = perry_mir::dense_lengths().upper as f64;
        if length.is_some_and(|length| dense < length && length <= f64::from(u32::MAX))
            && (self.type_may_be_array(array.1) || self.is_boxed(array.1))
        {
            self.edit(at, array, (Change::Descriptor, Property::Element), None);
        }
    }

    fn leave_holes(&mut self, at: At, array: &Expr, ty: Ty) {
        self.edit(at, (array, ty), (Change::Absent, Property::Element), None);
    }

    fn edit_property(
        &mut self,
        at: At,
        target: (&Expr, Ty),
        (change, key): Edit,
        value: Option<(&Expr, Ty)>,
    ) {
        self.edit(at, target, (change, key), value);
        let length = Property::Field(self.types.intern_name("length"));
        if matches!(
            change,
            Change::Value | Change::Descriptor | Change::Accessor
        ) && (key.overlaps(length, self.types) || key.overlaps(Property::Element, self.types))
            && (self.type_may_be_array(target.1) || self.is_boxed(target.1))
        {
            let holes = (Change::Absent, Property::Element);
            self.edit(at, target, holes, None);
        }
    }

    fn edit_member(
        &mut self,
        at @ (owner, _): At,
        object: &Expr,
        key: &Expr,
        change: Change,
        value: Option<&Expr>,
    ) {
        let receiver = self.operand(object);
        let value = value.map(|value| (value, self.operand(value)));
        let key = hir_compat::MemberKey::computed(key, 0);
        for key in self.property_keys(owner, receiver, key) {
            self.edit_property(at, (object, receiver), (change, key), value);
        }
    }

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

    fn copy_properties(
        &mut self,
        at @ (owner, _): At,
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
                    self.edit_property(at, to, edit, value);
                }
            }
            None => {
                let value = Some((source, Ty::DYNAMIC));
                self.edit_property(at, to, (change, Property::Any), value);
            }
        }
    }

    fn record_intrinsic<'e>(
        &mut self,
        at @ (owner, _): At,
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
                self.edit(at, target, (Change::Value, Property::Element), value);
                let length = Property::Field(self.types.intern_name("length"));
                let count = Some((object, Ty::NUMBER));
                self.edit(at, target, (Change::Value, length), count);
            }
            JsonSetPrototype | JsonReflectSetPrototype => {
                self.edit(at, target, (Change::Prototype, Property::Any), None);
            }
            NewCollectionEntry => {
                for (slot, value) in (0..).zip(args.take(2)) {
                    let stored = Some((value, self.operand(value)));
                    self.edit(at, target, (Change::Value, Property::Entry(slot)), stored);
                }
            }
            JsonPropertyWrite => {
                if let (Some(key), value) = (args.next(), args.next()) {
                    self.edit_member(at, object, key, Change::Value, value);
                }
            }
            JsonReflectDelete => {
                if let Some(key) = args.next() {
                    self.edit_member(at, object, key, Change::Absent, None);
                }
            }
            JsonDefineProperty | JsonReflectDefineProperty => {
                if let Some(key) = args.next() {
                    let (change, stored) = args.next().map_or((Change::Accessor, None), |fields| {
                        self.definition(owner, fields)
                    });
                    self.edit_member(at, object, key, change, stored);
                }
            }
            JsonDefineProperties => {
                if let Some(source) = args.next() {
                    self.copy_properties(at, object, source, Change::Accessor);
                }
            }
            JsonSpreadProperties => {
                if let Some(source) = args.next() {
                    self.copy_properties(at, object, source, Change::Value);
                }
            }
            _ => {}
        }
    }

    fn record_access(
        &mut self,
        at @ (owner, _): At,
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
                    self.edit(at, (object, receiver), (Change::Absent, key), None);
                }
                return;
            }
        };
        let keys = self.property_keys(owner, receiver, key);
        if matches!(resolution, Some(SiteResolution::DynamicMember))
            && (keys.iter()).any(|&key| self.runs_accessor(owner, receiver, key))
        {
            self.record_write(at, Write::Reentry);
        }
        let Some(value) = value else { return };
        let length = match key {
            hir_compat::MemberKey::Computed(index, _) => {
                self.spelled_number(index).map(|i| i + 1.0)
            }
            hir_compat::MemberKey::Named("length", _) => self.spelled_number(value.0),
            hir_compat::MemberKey::Named(..) => None,
        };
        self.outgrow_elements(at, (object, receiver), length);
        if matches!(resolution, Some(SiteResolution::Accessor(_))) {
            return;
        }
        if prototype {
            let edit = (Change::Prototype, Property::Any);
            self.edit(at, (object, receiver), edit, None);
            return;
        }
        for key in keys {
            let edit = (Change::Value, key);
            self.edit_property(at, (object, receiver), edit, Some(value));
        }
    }

    fn link_site(
        &mut self,
        at @ (owner, _): At,
        expr: &'h Expr,
        resolution: Option<SiteResolution>,
    ) {
        use crate::source::Callee;
        use SiteResolution::*;
        if let Some(args) = hir_compat::super_arguments(expr)
            && let Some(class) = self.instances[owner].receiver.and_then(Receiver::class)
        {
            let inputs = self.inputs(None, args);
            if let Some(parent) = self.class_insts[class].parent {
                self.link_constructor(at, parent, &inputs);
            }
            if let Some(init) = self.class_insts[class].initializer {
                self.link_call(at, init, &Inputs::of(None));
            }
        }
        let Some(resolution) = resolution else { return };
        match resolution {
            ClassNew(class) => {
                if let Ok((args, ..)) = crate::source::constructors::arguments(expr) {
                    let inputs = self.inputs(None, Arguments::Plain(args));
                    self.link_constructor(at, class, &inputs);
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
                self.link_target(at, target, &inputs);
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
                    self.link_call(at, get, &Inputs::of(receiver));
                }
                if let Some(set) = call.setter() {
                    let ty = value.map_or(Ty::NUMBER, |value| self.operand(value));
                    let inputs = Inputs {
                        args: vec![(value, ty)],
                        ..Inputs::of(receiver)
                    };
                    self.link_call(at, set, &inputs);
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
                        self.link_call(at, target, &Inputs::of(receiver));
                    }
                }
            }
            CollectionNew(_, CollectionInit::Populate(target)) => {
                let args = hir_compat::call_arguments(expr).unwrap_or_default();
                let inputs = self.inputs(None, Arguments::Plain(args));
                self.link_call(at, target, &inputs);
            }
            Promise { executor, .. } => {
                self.link_target(at, executor.call, &Inputs::unknown());
            }
            TimerStart { helper } => {
                let call = self.helpers.timers[helper].cb_call;
                self.link_target((owner, None), call, &Inputs::unknown());
            }
            DisplayException { cases, .. } => {
                let cases = self.exception_displays[cases].iter();
                for target in cases.filter_map(|case| case.method).collect::<Vec<_>>() {
                    self.link_target(at, target, &Inputs::of(None));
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
            Super(_) => self.record_write(at, Write::Reentry),
            _ => {
                for call in resolution.immediate_calls() {
                    self.link_target(at, call, &Inputs::unknown());
                }
            }
        }
    }

    fn link_constructor(&mut self, at: At, class: ClassInstId, inputs: &Inputs<'_>) {
        let mut next = Some(class);
        while let Some(class) = next {
            let instance = &self.class_insts[class];
            next = instance.parent.filter(|_| instance.ctor_inst.is_none());
            for target in instance.constructor_calls().collect::<Vec<_>>() {
                self.link_target(at, target.call(true), inputs);
            }
        }
    }
}
