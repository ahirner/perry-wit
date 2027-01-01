//! Host timers, web streams, HTTP classes and `node:fs/promises`.
use super::*;

impl<'s> FunctionBuilder<'s, '_> {
    /// `setTimeout(delay?, value?)` from `node:timers/promises`.
    pub(super) fn timer(&mut self, args: &'s [Expr]) -> Result<Value> {
        ensure_diag!(
            args.len() <= 3,
            codes::TYPE_MISMATCH,
            "setTimeout takes a delay, a value and options"
        );
        let delay = match args.first() {
            Some(delay) => {
                let value = self.expression(delay)?;
                self.checked_number(value, "setTimeout delay must be a number")?
            }
            None => self.mir.number(self.ctx, 1.0),
        };
        let value = match args.get(1) {
            Some(value) => self.defined_operand(value)?,
            None => {
                let number = FP64Type::get(self.ctx).into();
                self.mir
                    .emit_value(UndefinedOp::new(self.ctx, number), self.ctx)
            }
        };
        // `{ signal }`: the only option (`ref` has no meaning in a component).
        let signal = match args.get(2) {
            None => None,
            Some(options) => {
                let signal = hir_compat::literal_option(
                    options,
                    self.definitions
                        .plan
                        .instances
                        .expressions()
                        .literal(options),
                    "signal",
                )
                .ok_or_else(|| unsupported!("setTimeout options must be a literal {{ signal }}"))?;
                let target = perry_mir::AbortSignalType::get(self.ctx).into();
                Some(self.coerced_operand(signal, target)?)
            }
        };
        Ok(self
            .mir
            .emit_value(TimerOp::new(self.ctx, delay, value, signal), self.ctx))
    }

    pub(super) fn object_literal_pairs(
        &self,
        expr: &'s Expr,
    ) -> Option<impl Iterator<Item = (&'s str, &'s Expr)> + Clone + use<'s>> {
        self.definitions
            .plan
            .instances
            .expressions()
            .object_fields(expr)
    }

    /// `Writable.toWeb(process.stdout)` or of `process.stderr`.
    pub(super) fn writable_to_web(&mut self, args: &'s [Expr]) -> Result<Value> {
        let intrinsic = match args {
            [Expr::ProcessStdout] => Intrinsic::WritableStdout,
            [Expr::ProcessStderr] => Intrinsic::WritableStderr,
            _ => bail_unsupported!("Writable.toWeb supports process.stdout and process.stderr"),
        };
        Ok(self.intrinsic(intrinsic, vec![]))
    }

    pub(super) fn fs_path(&mut self, args: &'s [Expr]) -> Result<Value> {
        let path = args
            .first()
            .ok_or_else(|| Diagnostic::new(codes::TYPE_MISMATCH, "a path is required"))?;
        self.typed_operand(path, Kind::String, "a path string")
    }

    pub(super) fn read_file(&mut self, args: &'s [Expr], text: bool) -> Result<Value> {
        let path = self.fs_path(args)?;
        let intrinsic = if text {
            Intrinsic::FsReadText
        } else {
            Intrinsic::FsReadBytes
        };
        Ok(self.intrinsic(intrinsic, vec![path]))
    }

    pub(super) fn write_file(&mut self, args: &'s [Expr]) -> Result<Value> {
        let path = self.fs_path(args)?;
        let [_, data] = args else {
            bail_unsupported!("writeFile options are not supported yet");
        };
        let data = self.defined_operand(data)?;
        let (intrinsic, data) = match kind(self.ctx, data)? {
            Kind::String => (Intrinsic::FsWriteText, data),
            Kind::Bytes => (Intrinsic::FsWriteBytes, data),
            _ => (Intrinsic::FsWriteBytes, self.text_or_bytes(data)?),
        };
        Ok(self.intrinsic(intrinsic, vec![path, data]))
    }

    fn text_or_bytes(&mut self, value: Value) -> Result<Value> {
        let value = self.box_json(value)?;
        let is_bytes = self.intrinsic(Intrinsic::JsonIsBytes, vec![value]);
        let bytes = BytesType::get(self.ctx).into();
        self.choose(
            bytes,
            is_bytes,
            |b| b.fit(value, bytes),
            |b| {
                let text = b.fit(value, StringType::get(b.ctx).into())?;
                Ok(b.intrinsic(Intrinsic::TextEncode, vec![text]))
            },
        )
    }
}
