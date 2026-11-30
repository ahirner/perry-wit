use super::*;
use crate::methods::Base64;

impl<'s> FunctionBuilder<'s, '_> {
    fn base64_options(&mut self, ctx: &mut Context, args: &'s [Expr]) -> Result<Option<Value>> {
        let options = match args.first() {
            None | Some(Expr::Undefined) => None,
            Some(expr) => Some(self.dynamic_operand(ctx, expr)?),
        };
        for extra in args.iter().skip(1) {
            self.instance_operand(ctx, extra, None, false)?;
        }
        Ok(options)
    }

    fn base64_option(
        &mut self,
        ctx: &mut Context,
        options: Option<Value>,
        field: &str,
        default: Value,
    ) -> Result<Value> {
        let Some(boxed) = options else {
            return Ok(default);
        };
        let name = field;
        let absent = self.intrinsic(ctx, Intrinsic::JsonIsUndefined, vec![boxed]);
        self.choose(
            ctx,
            default.get_type(ctx),
            absent,
            |_, _| Ok(default),
            |b, ctx| {
                b.intrinsic_void(ctx, Intrinsic::JsonCheckObject, vec![boxed]);
                let value = b.named_property(ctx, boxed, name)?;
                if name == "omitPadding" {
                    return b.truthy(ctx, value);
                }
                let value = b.box_json(ctx, value);
                let absent = b.intrinsic(ctx, Intrinsic::JsonIsUndefined, vec![value]);
                b.choose(
                    ctx,
                    default.get_type(ctx),
                    absent,
                    |_, _| Ok(default),
                    |b, ctx| b.require_string(ctx, value),
                )
            },
        )
    }

    fn base64_settings(
        &mut self,
        ctx: &mut Context,
        options: Option<Value>,
        method: Base64,
    ) -> Result<[Value; 2]> {
        let (_, [alphabet, other]) = method.options();
        let url = if options.is_some() {
            let standard = self.string(ctx, "base64");
            let alphabet = self.base64_option(ctx, options, alphabet, standard)?;
            self.intrinsic(ctx, Intrinsic::Base64Url, vec![alphabet])
        } else {
            self.boolean(ctx, false)
        };
        let default = match method {
            Base64::Encode => self.boolean(ctx, false),
            Base64::Decode => self.string(ctx, "loose"),
        };
        Ok([url, self.base64_option(ctx, options, other, default)?])
    }

    pub(super) fn encode_base64(
        &mut self,
        ctx: &mut Context,
        view: Value,
        args: &'s [Expr],
    ) -> Result<Value> {
        let options = self.base64_options(ctx, args)?;
        let [alphabet, omit_padding] = self.base64_settings(ctx, options, Base64::Encode)?;
        Ok(self.intrinsic(
            ctx,
            Intrinsic::BytesToBase64,
            vec![view, alphabet, omit_padding],
        ))
    }

    pub(super) fn decode_base64(
        &mut self,
        ctx: &mut Context,
        view: impl Into<Option<Value>>,
        args: &'s [Expr],
    ) -> Result<Value> {
        let input = args
            .first()
            .map(|expr| self.expression(ctx, expr))
            .transpose()?;
        let options = self.base64_options(ctx, args.get(1..).unwrap_or_default())?;
        let text = match input {
            Some(input) => self.require_string(ctx, input)?,
            None => {
                self.raise_error(ctx, ErrorKind::TypeError, "Expected a string");
                self.string(ctx, "")
            }
        };
        let [alphabet, tail] = self.base64_settings(ctx, options, Base64::Decode)?;
        if let Some(view) = view.into() {
            let ty = perry_mir::SignatureType::ReadWritten.canonical(ctx);
            let record = TypedHandle::<RecordType>::from_handle(ty, ctx).to_diag(ctx)?;
            let zero = self.number(ctx, 0.0);
            let counts = self.emit_value(AllocOp::new(ctx, record, vec![zero, zero]), ctx);
            self.intrinsic_void(
                ctx,
                Intrinsic::BytesSetFromBase64,
                vec![view, text, alphabet, tail, counts],
            );
            Ok(counts)
        } else {
            Ok(self.intrinsic(ctx, Intrinsic::BytesFromBase64, vec![text, alphabet, tail]))
        }
    }
}
