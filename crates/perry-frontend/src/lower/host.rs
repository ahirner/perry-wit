//! Host capabilities: timers, `fetch` and the web stream/HTTP classes, and `node:fs/promises`.
use super::*;

enum ResponseBody {
    Body { bytes: Value, text: bool },
    Stream(Value),
    Json(Value),
}

impl<'s> FunctionBuilder<'s, '_> {
    /// `setTimeout(delay?, value?)` from `node:timers/promises`.
    pub(super) fn timer(&mut self, ctx: &mut Context, args: &'s [Expr]) -> Result<Value> {
        ensure_diag!(
            args.len() <= 3,
            codes::TYPE_MISMATCH,
            "setTimeout takes a delay, a value and options"
        );
        let delay = match args.first() {
            Some(delay) => {
                let value = self.expression(ctx, delay)?;
                let value = self.arithmetic(ctx, value)?;
                ensure_diag!(
                    kind(ctx, value)? == Kind::Number,
                    codes::TYPE_MISMATCH,
                    "setTimeout delay must be a number"
                );
                value
            }
            None => self.number(ctx, 1.0),
        };
        let value = match args.get(1) {
            Some(value) => self.defined_operand(ctx, value)?,
            None => {
                let number = FP64Type::get(ctx).into();
                self.emit_value(UndefinedOp::new(ctx, number), ctx)
            }
        };
        // `{ signal }`: the only option (`ref` has no meaning in a component).
        let signal = match args.get(2) {
            None => None,
            Some(options) => {
                let signal = hir_compat::literal_option(
                    options,
                    self.shapes
                        .specialization
                        .instances
                        .expressions()
                        .literal(options),
                    "signal",
                )
                .ok_or_else(|| unsupported!("setTimeout options must be a literal {{ signal }}"))?;
                Some(self.typed_operand(ctx, signal, Kind::AbortSignal, "an AbortSignal")?)
            }
        };
        Ok(self.emit_value(TimerOp::new(ctx, delay, value, signal), ctx))
    }

    /// `new Headers(init?)`, `new Response(body?, init?)`, `new Request(url, init?)`.
    pub(super) fn web_new(
        &mut self,
        ctx: &mut Context,
        class: &str,
        args: &'s [Expr],
    ) -> Result<Value> {
        if class == "Headers" {
            ensure_diag!(
                args.len() <= 1,
                codes::TYPE_MISMATCH,
                "new Headers takes one init"
            );
            return self.headers_init(ctx, args.first());
        }
        let (first, init) = (args.first(), args.get(1));
        ensure_diag!(
            args.len() <= 2,
            codes::TYPE_MISMATCH,
            "{class} takes two arguments"
        );
        let fields = self.init_fields(init)?;
        if class == "Response" {
            let body =
                if let Some(expr) = first.filter(|e| !matches!(e, Expr::Null | Expr::Undefined)) {
                    let value = self.defined_operand(ctx, expr)?;
                    if kind(ctx, value)? == Kind::Readable {
                        ResponseBody::Stream(value)
                    } else {
                        let (bytes, text) = self.byte_body(ctx, value)?;
                        ResponseBody::Body { bytes, text }
                    }
                } else {
                    let (bytes, text) = self.body_init(ctx, None)?;
                    ResponseBody::Body { bytes, text }
                };
            return self.response_init(ctx, body, &fields);
        }
        for (name, _) in &fields {
            ensure_unsupported!(
                matches!(*name, "method" | "headers" | "body"),
                "Request init field {name} is not supported yet"
            );
        }
        let field = |name: &str| fields.iter().find(|(n, _)| *n == name).map(|(_, e)| *e);
        let headers = self.headers_init(ctx, field("headers"))?;
        let (body, text) = self.body_init(ctx, field("body"))?;
        let text = self.boolean(ctx, text);
        let url = first
            .ok_or_else(|| Diagnostic::new(codes::TYPE_MISMATCH, "new Request needs a URL"))?;
        let url = self.typed_operand(ctx, url, Kind::String, "a URL string")?;
        let method = match field("method") {
            Some(expr) => self.typed_operand(ctx, expr, Kind::String, "a method string")?,
            None => self.string(ctx, "GET"),
        };
        let operands = vec![url, method, body, text, headers];
        Ok(self.intrinsic(ctx, Intrinsic::RequestNew, operands))
    }

    pub(super) fn response_json(&mut self, ctx: &mut Context, args: &'s [Expr]) -> Result<Value> {
        ensure_diag!(
            (1..=2).contains(&args.len()),
            codes::TYPE_MISMATCH,
            "Response.json needs data and optional response init"
        );
        let data = self.stringify_operand(ctx, &args[0])?;
        let fields = self.init_fields(args.get(1))?;
        self.response_init(ctx, ResponseBody::Json(data), &fields)
    }

    fn response_init(
        &mut self,
        ctx: &mut Context,
        body: ResponseBody,
        fields: &[(&str, &'s Expr)],
    ) -> Result<Value> {
        let mut status = None;
        let mut status_text = None;
        let mut headers = None;
        for &(name, expr) in fields {
            match name {
                "status" => status = Some(self.number_or(ctx, Some(expr), 200.0)?),
                "statusText" => {
                    status_text =
                        Some(self.typed_operand(ctx, expr, Kind::String, "a status text")?)
                }
                "headers" => headers = Some(self.headers_init(ctx, Some(expr))?),
                _ => bail_unsupported!("Response init field {name} is not supported yet"),
            }
        }
        let headers = headers.unwrap_or_else(|| self.intrinsic(ctx, Intrinsic::HeadersNew, vec![]));
        let status = status.unwrap_or_else(|| self.number(ctx, 200.0));
        let status_text = match status_text {
            Some(text) => self.intrinsic(ctx, Intrinsic::FetchStatusText, vec![text]),
            None => {
                let empty = self.string(ctx, "");
                self.optional(ctx, empty)
            }
        };
        let (body, text) = match body {
            ResponseBody::Body { bytes, text } => (bytes, text),
            ResponseBody::Stream(stream) => {
                return Ok(self.intrinsic(
                    ctx,
                    Intrinsic::ResponseNewStream,
                    vec![stream, status, status_text, headers],
                ));
            }
            ResponseBody::Json(data) => {
                let json = self.emit_value(JsonStringifyOp::new(ctx, data), ctx);
                let json = self.defined(ctx, json)?;
                let bytes = self.intrinsic(ctx, Intrinsic::TextEncode, vec![json]);
                let name = self.string(ctx, "content-type");
                let present = self.intrinsic(ctx, Intrinsic::HeadersHas, vec![headers, name]);
                let add = self.new_block(ctx, "json_content_type");
                let done = self.new_block(ctx, "response_headers");
                self.branch(ctx, present, done, add);
                self.switch_to(add);
                let value = self.string(ctx, "application/json");
                self.intrinsic_void(ctx, Intrinsic::HeadersAppend, vec![headers, name, value]);
                self.jump(ctx, done);
                self.switch_to(done);
                (self.optional(ctx, bytes), false)
            }
        };
        let text = self.boolean(ctx, text);
        Ok(self.intrinsic(
            ctx,
            Intrinsic::ResponseNew,
            vec![body, text, status, status_text, headers],
        ))
    }

    pub(super) fn object_literal_pairs(
        &self,
        expr: &'s Expr,
    ) -> Option<impl Iterator<Item = (&'s str, &'s Expr)> + use<'s>> {
        crate::hir_compat::object_literal_pairs(
            expr,
            self.shapes
                .specialization
                .instances
                .expressions()
                .literal(expr),
        )
    }

    /// The fields of an init object literal, by name.
    pub(super) fn init_fields(&self, init: Option<&'s Expr>) -> Result<Vec<(&'s str, &'s Expr)>> {
        match init {
            None | Some(Expr::Undefined) => Ok(Vec::new()),
            Some(expr @ Expr::New { .. }) if let Some(fields) = self.object_literal_pairs(expr) => {
                Ok(fields.collect())
            }
            Some(_) => bail_unsupported!("init objects must be object literals yet"),
        }
    }

    pub(super) fn fetch(&mut self, ctx: &mut Context, args: &'s [Expr]) -> Result<Value> {
        ensure_diag!(
            (1..=2).contains(&args.len()),
            codes::TYPE_MISMATCH,
            "fetch takes a URL and optional init"
        );
        let url = self.url_string(ctx, &args[0])?;
        let fields = self.init_fields(args.get(1))?;
        for (name, _) in &fields {
            ensure_unsupported!(
                matches!(*name, "method" | "headers" | "body"),
                "fetch init field {name} is not supported yet"
            );
        }
        let field = |name: &str| fields.iter().find(|(n, _)| *n == name).map(|(_, e)| *e);
        let method = match field("method") {
            Some(method) => self.typed_operand(ctx, method, Kind::String, "a method string")?,
            None => self.string(ctx, "GET"),
        };
        let headers = self.headers_init(ctx, field("headers"))?;
        let (body, text) = self.body_init(ctx, field("body"))?;
        let text = self.boolean(ctx, text);
        Ok(self.intrinsic(
            ctx,
            Intrinsic::Fetch,
            vec![url, method, headers, body, text],
        ))
    }

    /// A header list from an init: absent, an object literal of string values, or `Headers`.
    fn headers_init(&mut self, ctx: &mut Context, init: Option<&'s Expr>) -> Result<Value> {
        if let Some(expr) = init
            && !matches!(expr, Expr::Undefined | Expr::New { .. })
        {
            let value = self.expression(ctx, expr)?;
            ensure_unsupported!(
                kind(ctx, value)? == Kind::Headers,
                "headers init must be an object literal or Headers"
            );
            return Ok(self.intrinsic(ctx, Intrinsic::HeadersCopy, vec![value]));
        }
        let fields = self.init_fields(init)?;
        let headers = self.intrinsic(ctx, Intrinsic::HeadersNew, vec![]);
        for (name, expr) in fields {
            let name = self.string(ctx, name);
            let value = self.typed_operand(ctx, expr, Kind::String, "a header value")?;
            self.intrinsic_void(ctx, Intrinsic::HeadersAppend, vec![headers, name, value]);
        }
        Ok(headers)
    }

    /// A body init as `Uint8Array | undefined` and whether it was a string.
    pub(super) fn body_init(
        &mut self,
        ctx: &mut Context,
        body: Option<&'s Expr>,
    ) -> Result<(Value, bool)> {
        let bytes: TypeHandle = BytesType::get(ctx).into();
        let Some(body) = body.filter(|b| !matches!(b, Expr::Undefined | Expr::Null)) else {
            return Ok((self.emit_value(UndefinedOp::new(ctx, bytes), ctx), false));
        };
        let value = self.defined_operand(ctx, body)?;
        self.byte_body(ctx, value)
    }

    fn byte_body(&mut self, ctx: &mut Context, value: Value) -> Result<(Value, bool)> {
        let (value, text) = match kind(ctx, value)? {
            Kind::Bytes => (value, false),
            Kind::String => {
                let encoded = self.intrinsic(ctx, Intrinsic::TextEncode, vec![value]);
                (encoded, true)
            }
            _ => bail_unsupported!("bodies are strings and Uint8Arrays yet"),
        };
        Ok((self.optional(ctx, value), text))
    }

    /// `Writable.toWeb(process.stdout)` or of `process.stderr`.
    pub(super) fn writable_to_web(&mut self, ctx: &mut Context, args: &'s [Expr]) -> Result<Value> {
        let intrinsic = match args {
            [Expr::ProcessStdout] => Intrinsic::WritableStdout,
            [Expr::ProcessStderr] => Intrinsic::WritableStderr,
            _ => bail_unsupported!("Writable.toWeb supports process.stdout and process.stderr"),
        };
        Ok(self.intrinsic(ctx, intrinsic, vec![]))
    }

    pub(super) fn fs_path(&mut self, ctx: &mut Context, args: &'s [Expr]) -> Result<Value> {
        let path = args
            .first()
            .ok_or_else(|| Diagnostic::new(codes::TYPE_MISMATCH, "a path is required"))?;
        self.typed_operand(ctx, path, Kind::String, "a path string")
    }

    pub(super) fn read_file(
        &mut self,
        ctx: &mut Context,
        args: &'s [Expr],
        text: bool,
    ) -> Result<Value> {
        let path = self.fs_path(ctx, args)?;
        let intrinsic = if text {
            Intrinsic::FsReadText
        } else {
            Intrinsic::FsReadBytes
        };
        Ok(self.intrinsic(ctx, intrinsic, vec![path]))
    }

    pub(super) fn write_file(&mut self, ctx: &mut Context, args: &'s [Expr]) -> Result<Value> {
        let path = self.fs_path(ctx, args)?;
        let [_, data] = args else {
            bail_unsupported!("writeFile options are not supported yet");
        };
        let data = self.defined_operand(ctx, data)?;
        let intrinsic = match kind(ctx, data)? {
            Kind::String => Intrinsic::FsWriteText,
            Kind::Bytes => Intrinsic::FsWriteBytes,
            _ => bail_unsupported!("writeFile writes strings and Uint8Arrays"),
        };
        Ok(self.intrinsic(ctx, intrinsic, vec![path, data]))
    }
}
