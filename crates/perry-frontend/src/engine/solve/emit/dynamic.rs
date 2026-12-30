use super::scalar::Code;
use crate::engine::{
    relation::Slot,
    solve::{
        member::{Edit, Key, Port, Reference},
        property::Property,
    },
    types::TypeTable,
};
use perry_mir::{self as mir, Intrinsic as I};
use perry_wit_diagnostics::Result;
use pliron::{context::Context, op::Op, value::Value};

impl Code<'_> {
    pub(super) fn effect(self, ctx: &mut Context, kind: I, args: Vec<Value>) {
        mir::IntrinsicOp::new(ctx, kind, args)
            .get_operation()
            .insert_at_back(self.block, ctx);
    }

    pub(super) fn lookup(self, ctx: &mut Context, obj: Value, key: Value) -> Value {
        self.effect(ctx, I::JsonRequireCoercible, vec![obj]);
        let resolve = self.flag(ctx, false);
        self.service(ctx, I::JsonPropertyRead, vec![obj, key, resolve])
    }

    pub(super) fn property(
        self,
        ctx: &mut Context,
        types: &TypeTable,
        base: Value,
        member: Reference,
        read: impl Fn(&mut Context, Slot) -> Result<Value>,
    ) -> Result<Option<Value>> {
        let obj = self.json(ctx, base);
        let spec = member.key;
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
        Ok(Some(match member.edit {
            Edit::Data(Port::Read(_)) | Edit::ReflectGet(_) => self.lookup(ctx, obj, key),
            Edit::ReflectSet(v, _) => {
                let target = if member.base == member.receiver {
                    obj
                } else {
                    let target = read(ctx, member.base)?;
                    self.json(ctx, target)
                };
                let value = read(ctx, v)?;
                let value = self.json(ctx, value);
                let result = self.service(ctx, I::JsonReflectWrite, vec![target, key, value, obj]);
                self.truth(ctx, result)
            }
            Edit::Data(Port::Write(v)) => {
                let x = read(ctx, v)?;
                let x = self.json(ctx, x);
                let resolve = self.flag(ctx, false);
                self.service(ctx, I::JsonPropertyWrite, vec![obj, key, x, resolve]);
                return Ok(None);
            }
            Edit::Has(_) => {
                let inherited = self.flag(ctx, true);
                self.service(ctx, I::JsonHasProperty, vec![obj, key, inherited])
            }
            Edit::Delete(..) => self.service(ctx, I::JsonDelete, vec![obj, key]),
            _ => unimplemented!("dynamic operation {:?}", member.edit),
        }))
    }
}
