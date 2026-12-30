use super::value::{Block, checked, pack, put};
use crate::engine::{
    relation::Register,
    solve::{
        arithmetic::Expression,
        issue::{Action, ArithmeticWriter, Calculation, Domain, advance},
    },
};
use perry_hir::ir::{BinaryOp, CompareOp, UnaryOp, UpdateOp};
use perry_mir::{
    self as mir, BinaryKind as B, CompareKind as C, Intrinsic as I, RegisterTypes,
    movement::{Movement, Use},
};
use perry_wit_diagnostics::Result;
use pliron::{
    builtin::{attributes::FPDoubleAttr, ops::ConstantOp},
    context::Context,
    op::Op,
    r#type::{TypeHandle, Typed},
    value::Value,
};

#[derive(Clone, Copy)]
pub(super) struct Code<'t> {
    pub(super) block: Block,
    pub(super) types: &'t RegisterTypes,
}

impl Code<'_> {
    pub(super) fn service(self, ctx: &mut Context, kind: I, values: Vec<Value>) -> Value {
        let op = mir::IntrinsicOp::new(ctx, kind, values).get_operation();
        op.insert_at_back(self.block, ctx);
        op.deref(ctx).get_result(0)
    }
    pub(super) fn literal(self, ctx: &mut Context, n: f64) -> Value {
        put(
            self.block,
            ConstantOp::new(ctx, Box::new(FPDoubleAttr::from(n))),
            ctx,
        )
    }
    pub(super) fn flag(self, ctx: &mut Context, b: bool) -> Value {
        put(self.block, mir::integer_constant(ctx, 1, u64::from(b)), ctx)
    }
    pub(super) fn text(self, ctx: &mut Context, s: &str) -> Value {
        put(self.block, mir::StringConstOp::new(ctx, s), ctx)
    }
    pub(super) fn cast(self, ctx: &mut Context, v: Value, t: TypeHandle) -> Value {
        if v.get_type(ctx) == t {
            v
        } else {
            super::value::cast(self.block, ctx, v, t)
        }
    }
    pub(super) fn json(self, ctx: &mut Context, v: Value) -> Value {
        if v.get_type(ctx) == self.types.dynamic {
            v
        } else {
            put(self.block, mir::JsonBoxOp::new(ctx, v), ctx)
        }
    }
    pub(super) fn number(self, ctx: &mut Context, v: Value) -> Value {
        let t = v.get_type(ctx);
        if t == self.types.number {
            return v;
        }
        if mir::integer_domain(ctx, t).is_some() {
            return self.cast(ctx, v, self.types.number);
        }
        if t == self.types.string {
            return self.service(ctx, I::StringToNumber, vec![v]);
        }
        if mir::present_type(ctx, t) == self.types.number
            && mir::absence(ctx, t) == Some(mir::Absence::Undefined)
        {
            return put(self.block, mir::ToNumberOp::new(ctx, v), ctx);
        }
        let v = self.json(ctx, v);
        self.service(ctx, I::JsonToNumber, vec![v])
    }
    pub(super) fn display(self, ctx: &mut Context, v: Value) -> Value {
        let t = v.get_type(ctx);
        if t == self.types.string {
            return v;
        }
        if t == self.types.number || t == self.types.integer {
            let n = self.number(ctx, v);
            return self.service(ctx, I::NumberToString, vec![n]);
        }
        let v = self.json(ctx, v);
        self.service(ctx, I::JsonDisplay, vec![v])
    }
    pub(super) fn nullish(self, ctx: &mut Context, v: Value) -> Value {
        let t = v.get_type(ctx);
        if t == self.types.dynamic {
            let n = self.service(ctx, I::JsonIsNull, vec![v]);
            let u = self.service(ctx, I::JsonIsUndefined, vec![v]);
            put(self.block, mir::CompareOp::new(ctx, C::Ne, n, u), ctx)
        } else if let Some(states) = mir::absence(ctx, t) {
            put(self.block, mir::IsAbsentOp::new(ctx, states, v), ctx)
        } else {
            self.flag(ctx, false)
        }
    }
    pub(super) fn truth(self, ctx: &mut Context, v: Value) -> Value {
        let t = v.get_type(ctx);
        if t == self.types.boolean {
            return v;
        }
        if t == self.types.number {
            let n = self.service(ctx, I::MathAbs, vec![v]);
            let zero = self.literal(ctx, 0.);
            return put(self.block, mir::CompareOp::new(ctx, C::Gt, n, zero), ctx);
        }
        if t == self.types.integer {
            let zero = self.literal(ctx, 0.);
            let zero = self.cast(ctx, zero, t);
            return put(self.block, mir::CompareOp::new(ctx, C::Ne, v, zero), ctx);
        }
        if t == self.types.string {
            let empty = self.text(ctx, "");
            return put(self.block, mir::CompareOp::new(ctx, C::Ne, v, empty), ctx);
        }
        let v = self.json(ctx, v);
        self.service(ctx, I::JsonTruthy, vec![v])
    }
    pub(super) fn invert(self, ctx: &mut Context, v: Value) -> Value {
        let no = self.flag(ctx, false);
        put(self.block, mir::CompareOp::new(ctx, C::Eq, v, no), ctx)
    }
    pub(super) fn adapt(self, ctx: &mut Context, v: Value, result: TypeHandle) -> Result<Value> {
        let edge = Movement {
            source: v.get_type(ctx),
            target: result,
        };
        pack(self.block, ctx, v, edge, self.types, Use::Store)
    }
    pub(super) fn read_as(self, ctx: &mut Context, v: Value, target: TypeHandle) -> Result<Value> {
        let movement = Movement {
            source: v.get_type(ctx),
            target,
        };
        pack(
            self.block,
            ctx,
            v,
            movement,
            self.types,
            Use::Read { direct: true },
        )
    }
    fn operand(self, ctx: &mut Context, x: Value, d: Domain) -> Value {
        match d {
            Domain::Direct | Domain::BigInt => x,
            Domain::Number => self.number(ctx, x),
            Domain::String => self.display(ctx, x),
            Domain::Int32 => {
                let n = self.number(ctx, x);
                self.cast(ctx, n, self.types.integer)
            }
            Domain::Dynamic => self.json(ctx, x),
        }
    }
    pub(super) fn compare(
        self,
        ctx: &mut Context,
        op: CompareOp,
        domain: Domain,
        x: Value,
        y: Value,
    ) -> Value {
        use CompareOp::*;
        let kind = match op {
            Eq | LooseEq => C::Eq,
            Ne | LooseNe => C::Ne,
            Lt => C::Lt,
            Le => C::Le,
            Gt => C::Gt,
            Ge => C::Ge,
        };
        if matches!(domain, Domain::Dynamic) {
            if matches!(op, Eq | Ne | LooseEq | LooseNe) {
                let equal = if matches!(op, Eq | Ne) {
                    I::JsonStrictEqual
                } else {
                    I::JsonLooseEqual
                };
                let result = self.service(ctx, equal, vec![x, y]);
                return if matches!(op, Ne | LooseNe) {
                    self.invert(ctx, result)
                } else {
                    result
                };
            }
            let x = self.number(ctx, x);
            let y = self.number(ctx, y);
            return put(self.block, mir::CompareOp::new(ctx, kind, x, y), ctx);
        }
        put(self.block, mir::CompareOp::new(ctx, kind, x, y), ctx)
    }
    fn binary(self, ctx: &mut Context, op: BinaryOp, d: Domain, x: Value, y: Value) -> Value {
        use BinaryOp::*;
        if matches!(d, Domain::Dynamic) {
            let service = match op {
                Add => I::JsonAdd,
                Sub => I::JsonSub,
                Mul => I::JsonMul,
                Div => I::JsonDiv,
                Mod => I::JsonRem,
                Pow => I::JsonPow,
                BitAnd | BitOr | BitXor | Shl | Shr | UShr => {
                    let x = self.operand(ctx, x, Domain::Int32);
                    let y = self.operand(ctx, y, Domain::Int32);
                    let word = self.binary(ctx, op, Domain::Int32, x, y);
                    return self.json(ctx, word);
                }
            };
            return self.service(ctx, service, vec![x, y]);
        }
        let kind = match op {
            Add if matches!(d, Domain::String) => {
                return put(self.block, mir::ConcatOp::new(ctx, x, y), ctx);
            }
            Add => B::Add,
            Sub => B::Sub,
            Mul => B::Mul,
            Div => B::Div,
            Mod => B::Rem,
            _ => {
                let f = match op {
                    Pow if matches!(d, Domain::BigInt) => I::BigIntPow,
                    Pow => I::MathPow,
                    BitAnd => I::BitAnd,
                    BitOr => I::BitOr,
                    BitXor => I::BitXor,
                    Shl => I::ShiftLeft,
                    Shr => I::ShiftRight,
                    UShr => I::ShiftRightUnsigned,
                    _ => unreachable!(),
                };
                return self.service(ctx, f, vec![x, y]);
            }
        };
        put(self.block, mir::BinaryOp::new(ctx, kind, x, y), ctx)
    }
    pub(super) fn compute(
        self,
        ctx: &mut Context,
        types: &crate::engine::types::TypeTable,
        calc: Calculation,
        position: Option<Value>,
        mut read: impl FnMut(&mut Context, Register) -> Result<Value>,
    ) -> Result<(Value, Option<(Register, Value)>)> {
        use Expression::*;
        use UnaryOp::*;
        let mut previous = None;
        let d = calc.domain;
        let v = match calc.expression {
            Constant(v) => super::value::literal(self.block, ctx, types, v, calc.result),
            Counter(r, _) => {
                let x = read(ctx, r)?;
                self.adapt(ctx, x, calc.result)?
            }
            Magnitude(key) => {
                let magnitude = {
                    use pliron::{
                        builtin::{
                            attributes::IntegerAttr,
                            types::{IntegerType, Signedness},
                        },
                        utils::apint::{APInt, bw},
                    };
                    let text = key.get(ctx);
                    let digits = text.trim_end_matches('n').replace('_', "");
                    let (radix, body) = match digits.as_bytes() {
                        [b'0', b'x' | b'X', ..] => (16, &digits[2..]),
                        [b'0', b'b' | b'B', ..] => (2, &digits[2..]),
                        [b'0', b'o' | b'O', ..] => (8, &digits[2..]),
                        _ => (10, digits.as_str()),
                    };
                    let too_large = || {
                        perry_wit_diagnostics::Diagnostic::unsupported("bigint literal too large")
                    };
                    let bits = match u64::from_str_radix(body, radix) {
                        Ok(n) => APInt::from_u64(n, bw(64)),
                        Err(_) => APInt::from_str(
                            body,
                            body.len().checked_mul(4).ok_or_else(too_large)?,
                            radix as u8,
                        )
                        .map_err(|_| {
                            perry_wit_diagnostics::Diagnostic::internal("invalid bigint magnitude")
                        })?,
                    };
                    let width = u32::try_from(bits.bw()).map_err(|_| too_large())?;
                    IntegerAttr::new(IntegerType::get(ctx, width, Signedness::Unsigned), bits)
                };
                put(self.block, mir::BigIntConstOp::new(ctx, magnitude), ctx)
            }
            Narrow(w, r) => {
                let x = read(ctx, r)?;
                let width = mir::integer_type(ctx, w).into();
                let wrapped = self.cast(ctx, x, width);
                self.cast(ctx, wrapped, calc.result)
            }
            FunctionCase(src, mask) => {
                let function = read(ctx, src)?;
                let callable = self.json(ctx, function);
                let construct = self.flag(ctx, false);
                let id = self.service(ctx, I::JsonFunctionIndex, vec![callable, construct]);
                let bit = self.literal(ctx, f64::from(mask));
                let bits = self.service(ctx, I::BitAnd, vec![id, bit]);
                self.truth(ctx, bits)
            }
            Property(p) => {
                use crate::engine::solve::arithmetic::Resolution::*;
                let mut json = |ctx: &mut Context, r| -> Result<Value> {
                    let item = read(ctx, r)?;
                    Ok(self.json(ctx, item))
                };
                let result = match p {
                    Define(base, key, descriptor, _) => {
                        let target = json(ctx, base)?;
                        let name = json(ctx, key)?;
                        let desc = json(ctx, descriptor)?;
                        self.effect(ctx, I::JsonDefineProperty, vec![target, name, desc]);
                        target
                    }
                    Method(base, key) => {
                        let target = json(ctx, base)?;
                        let name = json(ctx, key)?;
                        self.lookup(ctx, target, name)
                    }
                    Read(base, key) => {
                        let target = json(ctx, base)?;
                        let name = json(ctx, key)?;
                        self.effect(ctx, I::JsonRequireCoercible, vec![target]);
                        let resolve = self.flag(ctx, true);
                        self.service(ctx, I::JsonPropertyRead, vec![target, name, resolve])
                    }
                    Write(base, key, value, receiver) => {
                        let target = json(ctx, base)?;
                        let name = json(ctx, key)?;
                        let item = json(ctx, value)?;
                        if let Some(r) = receiver {
                            let owner = json(ctx, r)?;
                            self.service(ctx, I::JsonReflectWrite, vec![target, name, item, owner])
                        } else {
                            let resolve = self.flag(ctx, true);
                            self.service(
                                ctx,
                                I::JsonPropertyWrite,
                                vec![target, name, item, resolve],
                            )
                        }
                    }
                    Extract(raw, _, write) => {
                        let pair = json(ctx, raw)?;
                        let write = self.flag(ctx, write);
                        self.service(ctx, I::JsonAccessor, vec![pair, write])
                    }
                    Data(raw, ..) => json(ctx, raw)?,
                };
                self.adapt(ctx, result, calc.result)?
            }
            Service(kind, args, _) => {
                let mut values = Vec::with_capacity(kind.arity());
                for (i, &r) in args.registers().iter().enumerate() {
                    let v = read(ctx, r)?;
                    let source = v.get_type(ctx);
                    let val = if kind.accepts_operand(ctx, i, source) {
                        v
                    } else if kind.takes_json(i) {
                        self.json(ctx, v)
                    } else if let Some(target) = kind.operand_type(ctx, i) {
                        self.read_as(ctx, v, target)?
                    } else {
                        return Err(perry_wit_diagnostics::Diagnostic::internal(format!(
                            "missing arg {}",
                            kind.name()
                        )));
                    };
                    values.push(val);
                }
                if kind.result_kinds().is_empty() {
                    self.effect(ctx, kind, values);
                    super::value::absent(self.block, ctx, mir::Absent::Undefined, calc.result)
                } else {
                    let result = self.service(ctx, kind, values);
                    self.read_as(ctx, result, calc.result)?
                }
            }
            Run(op, r, a, b) => {
                let x = read(ctx, r)?;
                let y = a.map(|i| read(ctx, i)).transpose()?;
                let z = b.map(|i| read(ctx, i)).transpose()?;
                match self.run(ctx, op, x, y, z)? {
                    Some(value) => self.adapt(ctx, value, calc.result)?,
                    None => {
                        super::value::absent(self.block, ctx, mir::Absent::Undefined, calc.result)
                    }
                }
            }
            Position => position.ok_or_else(|| {
                perry_wit_diagnostics::Diagnostic::internal("index outside traversal")
            })?,
            WellKnown(registry, name) => {
                let storage = read(ctx, registry)?;
                let text = self.text(ctx, types.name_str(name));
                let key = self.json(ctx, text);
                let brand = self.flag(ctx, false);
                self.service(ctx, I::SymbolIntern, vec![storage, key, brand])
            }
            Realm(registry, _) => {
                let storage = read(ctx, registry)?;
                self.service(ctx, I::JsonInstallPrototypes, vec![storage])
            }
            Registry => self.service(ctx, I::JsonObject, vec![]),
            DateNow => self.service(ctx, I::DateNow, vec![]),
            Inspect(r) => {
                let v = read(ctx, r)?;
                let t = v.get_type(ctx);
                if t == self.types.number {
                    self.service(ctx, I::NumberInspect, vec![v])
                } else {
                    self.display(ctx, v)
                }
            }
            Print(stream, r) => {
                let x = read(ctx, r)?;
                let service = match stream {
                    perry_input::Stream::Stdout => I::PrintOut,
                    perry_input::Stream::Stderr => I::PrintErr,
                };
                mir::IntrinsicOp::new(ctx, service, vec![x])
                    .get_operation()
                    .insert_at_back(self.block, ctx);
                super::value::absent(self.block, ctx, mir::Absent::Undefined, calc.result)
            }
            Math(op, x, y) => {
                let mut args = Vec::with_capacity(op.intrinsic().arity());
                for r in [x, y].into_iter().flatten() {
                    let v = read(ctx, r)?;
                    args.push(self.operand(ctx, v, d));
                }
                self.service(ctx, op.intrinsic(), args)
            }
            Unary(Not, r) => {
                let x = read(ctx, r)?;
                let yes = self.truth(ctx, x);
                self.invert(ctx, yes)
            }
            Update(op, r, prior) => {
                let x = read(ctx, r)?;
                let (before, after) = advance(&mut (self, &mut *ctx), op, d, x);
                previous = Some((prior, before));
                after
            }
            Unary(_, r) => {
                let x = read(ctx, r)?;
                let x = self.operand(ctx, x, d);
                match calc.expression {
                    Unary(Neg, _) if matches!(d, Domain::BigInt) => {
                        self.service(ctx, I::BigIntNegate, vec![x])
                    }
                    Unary(Neg, _) => {
                        let zero = self.literal(ctx, -0.);
                        put(self.block, mir::BinaryOp::new(ctx, B::Sub, zero, x), ctx)
                    }
                    Unary(BitNot, _) => self.service(ctx, I::BitNot, vec![x]),
                    _ => x,
                }
            }
            Binary(_, a, b) | Imul(a, b) | Compare(_, a, b) => {
                let x = read(ctx, a)?;
                let y = read(ctx, b)?;
                let x = self.operand(ctx, x, d);
                let y = self.operand(ctx, y, d);
                match calc.expression {
                    Compare(op, ..) => self.compare(ctx, op, d, x, y),
                    Imul(..) => put(self.block, mir::BinaryOp::new(ctx, B::Mul, x, y), ctx),
                    Binary(op, ..) => self.binary(ctx, op, d, x, y),
                    _ => unreachable!(),
                }
            }
        };
        let v = if matches!(d, Domain::Int32) {
            self.cast(ctx, v, self.types.integer)
        } else {
            v
        };
        Ok((checked(ctx, v, calc.result)?, previous))
    }
    pub(super) fn advance(self, ctx: &mut Context, op: UpdateOp, x: Value) -> Value {
        advance(&mut (self, ctx), op, Domain::Number, x).1
    }
}

impl ArithmeticWriter for (Code<'_>, &mut Context) {
    type Value = Value;
    fn write(&mut self, op: Action<Value>) -> Value {
        let (code, ctx) = self;
        match op {
            Action::Operand(d, x) => code.operand(ctx, x, d),
            Action::Unit(d) => {
                let one = code.literal(ctx, 1.);
                if matches!(d, Domain::BigInt) {
                    code.service(ctx, I::BigIntFromNumber, vec![one])
                } else {
                    one
                }
            }
            Action::Native(kind, x, y) => put(code.block, mir::BinaryOp::new(ctx, kind, x, y), ctx),
            Action::Numeric(x) => {
                let value = code.json(ctx, x);
                code.service(ctx, I::JsonToNumeric, vec![value])
            }
            Action::Change(add, x) => {
                let plus = code.flag(ctx, add);
                code.service(ctx, I::JsonNumericStep, vec![x, plus])
            }
        }
    }
}
