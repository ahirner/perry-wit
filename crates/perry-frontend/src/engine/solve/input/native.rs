use super::super::arithmetic::{Operands, Yield};
use super::*;
use perry_input::Routine;
use perry_mir::Intrinsic as I;

impl<'h> Input<'_, 'h> {
    pub(super) fn service(&mut self, kind: I, args: Operands) -> Result<Register> {
        if args.registers().len() != kind.arity() {
            return Err(Diagnostic::internal(format!(
                "wrong operand count for {}",
                kind.name()
            )));
        }
        let result = if kind == I::JsonTypedArrayRange {
            Yield::View
        } else {
            Yield::Fixed(self.types.service(self.ctx, kind).ok_or_else(|| {
                Diagnostic::internal(format!("multiple results for {}", kind.name()))
            })?)
        };
        Ok(self.body.compute(Expression::Service(kind, args, result)))
    }

    fn rest(
        &mut self,
        object: &'h Expr,
        names: &[String],
        computed: &'h [Expr],
    ) -> Result<Register> {
        use Routine::*;
        let src = self.expr(object)?;
        let mut exclude = Vec::with_capacity(names.len() + computed.len());
        for key in names {
            exclude.push(self.body.scalar(self.types.literal(key)));
        }
        for key in computed {
            exclude.push(self.expr(key)?);
        }
        let result = self.body.compute(Expression::Registry);
        let keys = self
            .body
            .compute(Expression::Run(CopyKeys, src, None, None));
        let key = self.body.iterate(keys, perry_mir::site::Extent::Snapshot);
        for &name in &exclude {
            let skip = self
                .body
                .compute(Expression::Run(SameValue, key, Some(name), None));
            self.body.boundary(Branch::If(skip));
            self.body.boundary(Branch::Else);
        }
        let visible = self
            .body
            .compute(Expression::Run(Enumerable, src, Some(key), None));
        self.body.boundary(Branch::If(visible));
        let value = self.body.register();
        self.body.member(src, Key::Computed(key), Port::Read(value));
        self.body
            .compute(Expression::Run(Define, result, Some(key), Some(value)));
        for _ in 0..exclude.len() + 2 {
            self.body.boundary(Branch::End);
        }
        Ok(result)
    }

    pub(super) fn regexp(&mut self, re: perry_input::RegExpArguments<'h>) -> Result<Register> {
        let pattern = re.pattern.map(|x| self.expr(x)).transpose()?;
        let flags = re.flags.map(|x| self.expr(x)).transpose()?;
        for expr in re.extra {
            self.expr(expr)?;
        }
        if let Some(r) = pattern
            && matches!(re.pattern, Some(Expr::RegExp { .. }))
            && flags.is_none()
        {
            if !re.construct {
                return Ok(r);
            }
            return self.service(I::RegexClone, Operands::One([r]));
        }
        let text = match pattern {
            Some(r) if matches!(re.pattern, Some(Expr::RegExp { .. })) => {
                self.service(I::RegexSource, Operands::One([r]))?
            }
            Some(r) if !matches!(re.pattern, Some(Expr::Undefined)) => self
                .body
                .compute(Expression::Run(Routine::String, r, None, None)),
            _ => self.body.scalar(self.types.literal("")),
        };
        let flags = match flags {
            Some(r) => self
                .body
                .compute(Expression::Run(Routine::String, r, None, None)),
            None => self.body.scalar(self.types.literal("")),
        };
        self.service(I::RegexCompile, Operands::Two([text, flags]))
    }

    fn utc_time(&mut self, args: &'h [Expr]) -> Result<Register> {
        let mut inputs = [None; 7];
        for (i, arg) in args.iter().enumerate() {
            let at = self.expr(arg)?;
            if let Some(field) = inputs.get_mut(i) {
                *field = Some(at);
            }
        }
        let mut parts = [0; 7];
        for (i, value) in inputs.into_iter().enumerate() {
            parts[i] = match value {
                Some(x) => self
                    .body
                    .compute(Expression::Unary(perry_hir::ir::UnaryOp::Pos, x)),
                None => self.body.scalar(self.types.number_literal(match i {
                    0 => f64::NAN,
                    2 => 1.0,
                    _ => 0.0,
                })),
            };
        }
        self.service(I::DateUtc, Operands::Seven(parts))
    }

    pub(super) fn native(&mut self, e: &'h Expr) -> Result<Option<Register>> {
        use Operands::*;
        let (kind, args) = match e {
            Expr::NumberIsNaN(x) => (I::JsonIsNaN, One([self.expr(x)?])),
            Expr::NumberIsFinite(x) => (I::JsonIsFinite, One([self.expr(x)?])),
            Expr::DateUtc(args) => return self.utc_time(args).map(Some),
            Expr::DateNew(args) => {
                let ms = match args.as_slice() {
                    [] => self.body.compute(Expression::DateNow),
                    [_, _, ..] => self.utc_time(args)?,
                    [x @ (Expr::Integer(_) | Expr::Number(_) | Expr::DateNow)] => self.expr(x)?,
                    [x @ Expr::String(_)] => {
                        let s = self.expr(x)?;
                        self.service(I::DateParse, One([s]))?
                    }
                    _ => {
                        let target = self.index.script("dateNew")?;
                        let args = args.iter().map(|x| self.expr(x)).collect::<Result<_>>()?;
                        return Ok(Some(self.body.call(
                            Callee::Direct(target),
                            args,
                            None,
                            self.handler,
                        )));
                    }
                };
                (I::DateFromTime, One([ms]))
            }
            Expr::DateParse(text) => (I::DateParse, One([self.expr(text)?])),
            Expr::DateGetTime(x) | Expr::DateValueOf(x) => (I::DateTime, One([self.expr(x)?])),
            Expr::DateToISOString(x) => (I::DateIso, One([self.expr(x)?])),
            Expr::DateToJSON(x) => (I::DateJson, One([self.expr(x)?])),
            Expr::RegExp { pattern, flags } => {
                let pattern = self.body.scalar(self.types.literal(pattern));
                let flags = self.body.scalar(self.types.literal(flags));
                (I::RegexCompile, Two([pattern, flags]))
            }
            Expr::StringMatch { string, regex } if matches!(&**regex, Expr::RegExp { .. }) => {
                let global = matches!(&**regex,Expr::RegExp{flags,..} if flags.contains('g'));
                (
                    if global {
                        I::RegexMatchGlobal
                    } else {
                        I::RegexMatch
                    },
                    Two([self.expr(string)?, self.expr(regex)?]),
                )
            }
            Expr::StringSplit(text, delimiter) if matches!(&**delimiter, Expr::RegExp { .. }) => (
                I::RegexSplit,
                Two([self.expr(text)?, self.expr(delimiter)?]),
            ),
            Expr::StringReplace {
                string,
                pattern,
                replacement,
            } if matches!(&**pattern, Expr::RegExp { .. })
                && matches!(&**replacement, Expr::String(_)) =>
            {
                (
                    I::RegexReplace,
                    Three([
                        self.expr(string)?,
                        self.expr(pattern)?,
                        self.expr(replacement)?,
                    ]),
                )
            }
            Expr::UrlSearchParamsNew(init) => {
                let text = match init.as_deref() {
                    Some(x) if !matches!(x, Expr::Undefined) => self.expr(x)?,
                    _ => self.body.scalar(self.types.literal("")),
                };
                (I::ParamsNew, One([text]))
            }
            Expr::UrlSearchParamsGet { params, name } => {
                (I::ParamsGet, Two([self.expr(params)?, self.expr(name)?]))
            }
            Expr::UrlSearchParamsGetAll { params, name } => {
                (I::ParamsGetAll, Two([self.expr(params)?, self.expr(name)?]))
            }
            Expr::UrlSearchParamsAppend {
                params,
                name,
                value,
            } => (
                I::UrlAppend,
                Three([self.expr(params)?, self.expr(name)?, self.expr(value)?]),
            ),
            Expr::TextEncoderEncode(x) => (I::TextEncode, One([self.expr(x)?])),
            Expr::ObjectHasOwn(x, k) => {
                let object = self.expr(x)?;
                let key = self.expr(k)?;
                let inherited = self.literal(&Expr::Bool(false))?;
                (I::JsonHasProperty, Three([object, key, inherited]))
            }
            Expr::ReflectDelete { target, key } => {
                (I::JsonDelete, Two([self.expr(target)?, self.expr(key)?]))
            }
            Expr::ObjectRest {
                object,
                exclude_keys,
                computed_keys,
            } => return self.rest(object, exclude_keys, computed_keys).map(Some),
            Expr::JsonParseWithReviver(text, reviver) => {
                let target = self.index.script("jsonParse")?;
                let args = vec![self.expr(text)?, self.expr(reviver)?];
                return Ok(Some(self.body.call(
                    Callee::Direct(target),
                    args,
                    None,
                    self.handler,
                )));
            }
            Expr::ArrayToSpliced {
                array,
                start,
                delete_count,
                items,
            } => {
                let target = self.index.builtin("arrayToSpliced")?;
                let mut args = vec![
                    self.expr(array)?,
                    self.expr(start)?,
                    self.expr(delete_count)?,
                ];
                for item in items {
                    args.push(self.expr(item)?);
                }
                return Ok(Some(self.body.call(
                    Callee::Direct(target),
                    args,
                    None,
                    self.handler,
                )));
            }
            Expr::MathMinSpread(x) | Expr::MathMaxSpread(x) => {
                let source = self.expr(x)?;
                let min = matches!(e, Expr::MathMinSpread(_));
                let op = if min {
                    perry_input::Math::MathMin
                } else {
                    perry_input::Math::MathMax
                };
                return Ok(Some(self.extremum(op, source)));
            }
            _ => return Ok(None),
        };
        self.service(kind, args).map(Some)
    }

    pub(super) fn extremum(&mut self, op: perry_input::Math, source: Register) -> Register {
        let initial = if op == perry_input::Math::MathMin {
            f64::INFINITY
        } else {
            f64::NEG_INFINITY
        };
        let start = self.body.scalar(self.types.number_literal(initial));
        let acc = self.body.register();
        self.body
            .effects
            .push(Effect::Copy(start, Place::Local(acc)));
        let x = self.body.iterate(source, perry_mir::site::Extent::Snapshot);
        let next = self.body.compute(Expression::Math(op, Some(acc), Some(x)));
        self.body
            .effects
            .push(Effect::Copy(next, Place::Local(acc)));
        self.body.boundary(Branch::End);
        acc
    }
}
