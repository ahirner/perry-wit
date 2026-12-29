use super::{scalar::Code, value::put};
use crate::engine::{
    relation::Slot,
    solve::{member::Key, property::Property},
    types::TypeTable,
};
use perry_mir::{
    self as mir, Intrinsic as I,
    movement::Movement,
    site::{Operation, Sequence},
};
use perry_wit_diagnostics::Result;
use pliron::{
    context::Context,
    op::Op,
    r#type::{TypeHandle, Typed},
    value::Value,
};

impl Code<'_> {
    pub(super) fn project(self, ctx: &mut Context, v: Value, t: TypeHandle) -> Result<Value> {
        let edge = Movement {
            source: v.get_type(ctx),
            target: t,
        };
        if let Some(h) = edge.scalar_transport(ctx, self.types) {
            let x = put(self.block, mir::JsonDecodeOp::new(ctx, v, h), ctx);
            Ok(self.cast(ctx, x, t))
        } else {
            self.adapt(ctx, v, t)
        }
    }

    pub(super) fn effect(self, ctx: &mut Context, kind: I, args: Vec<Value>) {
        mir::IntrinsicOp::new(ctx, kind, args)
            .get_operation()
            .insert_at_back(self.block, ctx);
    }

    pub(super) fn property(
        self,
        ctx: &mut Context,
        types: &TypeTable,
        base: Value,
        op: Operation<Slot, Key<Slot>>,
        read: impl Fn(&mut Context, Slot) -> Result<Value>,
    ) -> Result<Option<Value>> {
        let obj = self.json(ctx, base);
        let spec = match op {
            Operation::Sequence(_, Sequence::Append, slot) => {
                let v = read(ctx, slot)?;
                let item = self.json(ctx, v);
                let items = put(
                    self.block,
                    mir::ArrayNewOp::new(ctx, self.types.dynamic, vec![item]),
                    ctx,
                );
                self.service(ctx, I::JsonArrayPush, vec![obj, items]);
                return Ok(None);
            }
            Operation::FieldGet(_, k)
            | Operation::FieldSet(_, k, _)
            | Operation::FieldPresent(_, k)
            | Operation::FieldDelete(_, k)
            | Operation::ReflectGet(_, _, k) => k,
            _ => unimplemented!("dynamic operation {op:?}"),
        };
        let key = match spec {
            Key::Fixed(Property::Field(name)) => {
                let text = self.text(ctx, types.name_str(name));
                self.json(ctx, text)
            }
            Key::Fixed(Property::Item(i)) => {
                let text = self.text(ctx, &i.to_string());
                self.json(ctx, text)
            }
            Key::Computed(input) => {
                let v = read(ctx, input)?;
                let k = self.json(ctx, v);
                self.service(ctx, I::JsonPropertyKey, vec![k])
            }
            _ => unimplemented!("non-data key {spec:?}"),
        };
        Ok(Some(match op {
            Operation::FieldGet(..) | Operation::ReflectGet(..) => {
                self.effect(ctx, I::JsonRequireCoercible, vec![obj]);
                let resolve = self.flag(ctx, false);
                self.service(ctx, I::JsonPropertyRead, vec![obj, key, resolve])
            }
            Operation::FieldSet(_, _, v) => {
                let x = read(ctx, v)?;
                let x = self.json(ctx, x);
                let resolve = self.flag(ctx, false);
                self.service(ctx, I::JsonPropertyWrite, vec![obj, key, x, resolve]);
                return Ok(None);
            }
            Operation::FieldPresent(..) => {
                let inherited = self.flag(ctx, true);
                self.service(ctx, I::JsonHasProperty, vec![obj, key, inherited])
            }
            Operation::FieldDelete(..) => self.service(ctx, I::JsonDelete, vec![obj, key]),
            _ => unreachable!(),
        }))
    }
}
