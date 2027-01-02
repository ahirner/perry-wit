//! Input, result and operation contracts from MIR types.
use super::*;

impl Capture<'_> {
    fn payload(&self, ty: TypeHandle) -> Option<TypeHandle> {
        record(self.ctx, ty, |r| {
            let fields = r.fields().ok()?;
            let [(_, environment)] = fields else {
                return None;
            };
            (r.kind() == RecordKind::Callable).then_some(*environment)
        })?
    }

    pub(super) fn closure(&self, ty: TypeHandle) -> Option<u32> {
        record(self.ctx, self.payload(ty)?, |r| {
            r.closure().map(|closure| closure.id)
        })?
    }

    pub(super) fn capture_types(&self, ty: TypeHandle) -> Option<Vec<TypeHandle>> {
        let environment = self.environment(ty)?;
        let mut types = vec![None; environment.slots.iter().flatten().count()];
        for (position, (_, slot)) in pair(environment.slots, properties(self.ctx, ty)?)? {
            if let Some(position) = position {
                *types.get_mut(position)? = Some(slot);
            }
        }
        types.into_iter().collect()
    }

    pub(super) fn contract(&mut self, ty: TypeHandle) -> Contract {
        let kind = self.kind(ty);
        let captures = self
            .payload(ty)
            .and_then(|env| self.capture_types(env))
            .into_iter()
            .flatten()
            .map(|slot| self.kind(slot))
            .collect();
        Contract { kind, captures }
    }

    pub(super) fn kind(&mut self, ty: TypeHandle) -> Option<Kind> {
        use SignatureType::{BigInt, Number, String};
        let ctx = self.ctx;
        if bit(ctx, ty) {
            return Some(Kind::Boolean);
        }
        if let Some(absence) = absence(ctx, ty) {
            return match absence {
                _ if !present_type(ctx, ty).deref(ctx).is::<NeverType>() => None,
                Absence::Null => Some(Kind::Null),
                Absence::Undefined => Some(Kind::Undefined),
                Absence::Both => None,
            };
        }
        if let Some(ty) = perry_mir::typed::<StaticFunctionType>(ctx, ty) {
            return self.bare(ty.deref(ctx).function());
        }
        if let Some(code) = self.closure(ty) {
            return if self.interfaces.get(&code)?.captures.is_empty() {
                self.bare(code)
            } else {
                Some(Kind::Function(self.function(code)))
            };
        }
        if record(ctx, ty, |r| r.kind() == RecordKind::Object) == Some(true) {
            self.layouts.insert(ty);
            return Some(Kind::Record(self.name(Name::Layout(ty))));
        }
        [
            (Number, Kind::Number),
            (String, Kind::Text),
            (BigInt, Kind::BigInt),
        ]
        .into_iter()
        .find_map(|(signature, kind)| signature.matches(ctx, ty).then_some(kind))
    }

    /// The type of a record tells what reading a property results in.
    pub(super) fn reads(&mut self) -> Vec<Answer> {
        let answer = |layout, operator, kind, captures| Answer {
            operator,
            operands: vec![Operand {
                name: 0,
                kind: Kind::Record(layout),
            }],
            captures,
            kind,
        };
        let absent = self.absent.iter();
        let mut answers: Vec<_> = absent
            .map(|&(layout, property)| {
                let get = Operator::Get(property);
                answer(layout, get, Kind::Undefined, Vec::new())
            })
            .collect();
        let mut layout = 0;
        while let Some(&ty) = self.layouts.get_index(layout) {
            let record = self.name(Name::Layout(ty));
            for (key, slot) in properties(self.ctx, ty).into_iter().flatten() {
                let Contract {
                    kind: Some(kind),
                    captures,
                } = self.contract(slot)
                else {
                    continue;
                };
                // The type does not tell a cell from an object.
                let cell = key == CELL;
                let property = self.names.get_index_of(&Name::Property(key));
                if cell && property.is_some() {
                    answers.push(answer(record, Operator::Read, kind, captures.clone()));
                }
                if let Some(key) = property {
                    answers.push(answer(record, Operator::Get(key), kind, captures));
                } else if cell {
                    answers.push(answer(record, Operator::Read, kind, captures));
                }
            }
            layout += 1;
        }
        answers
    }

    pub(super) fn environment(&self, ty: TypeHandle) -> Option<Environment> {
        let record = perry_mir::typed::<RecordType>(self.ctx, ty)?;
        let record = record.deref(self.ctx);
        let closure = record.closure()?;
        let source = &self.interfaces.get(&closure.id)?.captures;
        // A static function is no cell that contains it.
        for (binding, (_, ty)) in closure.captures.iter().zip(record.properties().ok()?) {
            if binding.is_some_and(|id| self.interfaces.cell(id))
                && StaticFunctionType::is(self.ctx, *ty)
            {
                return None;
            }
        }
        let position = |id: &u32| source.iter().position(|other| other == id);
        let slots: Vec<_> = (closure.captures.iter())
            .map(|captured| match captured {
                Some(id) => position(id).map(Some),
                None => Some(None),
            })
            .collect::<Option<_>>()?;
        let held: HashSet<_> = slots.iter().flatten().collect();
        let complete = held.len() == source.len() && slots.iter().flatten().count() == held.len();
        let cells = source.iter().enumerate();
        let cells = cells.filter(|(_, id)| self.interfaces.cell(**id));
        complete.then(|| Environment {
            cells: cells.map(|(position, _)| position).collect(),
            slots,
        })
    }
    /// The kind of a function that captures nothing.
    fn bare(&mut self, id: u32) -> Option<Kind> {
        let code = self.function(id);
        let identity = match self.interfaces.get(&id)?.origin {
            Origin::Closure => Leaf::Anonymous,
            Origin::Declared | Origin::Operation(_) => Leaf::Function(code),
        };
        Some(Kind::Bare(code, identity))
    }
}

/// What the result types of an operation agree on. If they differ, the operands tell which one
/// applies. All answers then name the same operands, whose kinds differ.
pub(super) fn answers(operator: Operator, performed: Vec<Performed>) -> Vec<Answer> {
    let mut kinds = performed.iter().map(|p| p.kind);
    let first = kinds.next();
    let differ = kinds.any(|kind| Some(kind) != first);
    let common: HashSet<_> = (performed.first().into_iter())
        .flat_map(|p| p.operands.iter().map(|operand| operand.name))
        .filter(|name| {
            let names = |p: &Performed| p.operands.iter().any(|operand| operand.name == *name);
            differ && performed.iter().all(names)
        })
        .collect();
    let mut answers = IndexMap::new();
    for Performed {
        mut operands,
        kind,
        captures,
    } in performed
    {
        operands.retain(|operand| common.contains(&operand.name));
        let (agreed, held) = match answers.entry(operands) {
            indexmap::map::Entry::Vacant(entry) => {
                entry.insert((kind, captures));
                continue;
            }
            indexmap::map::Entry::Occupied(entry) => entry.into_mut(),
        };
        if *held != captures {
            held.clear();
        }
        *agreed = match (*agreed, kind) {
            (a, b) if a == b => a,
            (Some(Kind::Record(_) | Kind::AnyRecord), Some(Kind::Record(_))) => {
                Some(Kind::AnyRecord)
            }
            _ => None,
        };
    }
    let answer = |(operands, (kind, captures)): (_, (Option<_>, _))| {
        Some(Answer {
            operator,
            operands,
            kind: kind?,
            captures,
        })
    };
    answers.into_iter().filter_map(answer).collect()
}
