use super::super::arithmetic::Resolution;
use super::*;

impl<'h> Input<'_, 'h> {
    pub(super) fn well_known(&mut self, name: &str) -> Result<Register> {
        self.index.symbols[0] = true;
        let registry = self.module_value(ModuleBinding::Symbols(false))?;
        let key = self.types.intern_name(&format!("Symbol.{name}"));
        Ok(self.body.compute(Expression::WellKnown(registry, key)))
    }

    fn read_key(&mut self, obj: Register, key: Register) -> Register {
        self.body
            .compute(Expression::Property(Resolution::Method(obj, key)))
    }
    fn iterator(&mut self, obj: Register) -> Result<Register> {
        let key = self.well_known("iterator")?;
        Ok(self.read_key(obj, key))
    }
    pub(super) fn field(&mut self, obj: Register, name: &str) -> Register {
        let r = self.body.register();
        let k = self.types.intern_name(name);
        self.body
            .member(obj, Key::Fixed(Property::Field(k)), Port::Read(r));
        r
    }
    fn conditional(
        &mut self,
        args: Vec<Register>,
        native: TemplateId,
        custom: &str,
    ) -> Result<Register> {
        let target = Callee::Override {
            expected: None,
            inherited: native,
            shadowed: self.index.script(custom)?,
        };
        Ok(self.body.call(target, args, None, self.handler))
    }
    pub(super) fn spread(&mut self, source: Register) -> Result<Register> {
        if !self.index.accessors.iterators {
            return Ok(source);
        }
        let method = self.iterator(source)?;
        let native = self.index.script("nativeSpread")?;
        self.conditional(vec![method, source], native, "iteratorSpread")
    }
    pub(super) fn open(&mut self, source: Register) -> Result<Register> {
        let method = self.iterator(source)?;
        let native = self.index.script("nativeOpen")?;
        self.conditional(vec![method, source], native, "protocolOpen")
    }
    pub(super) fn delegate(
        &mut self,
        request: perry_input::GeneratorRequest,
        source: Register,
        operand: Register,
        sent: Option<Register>,
    ) -> Result<Register> {
        use perry_input::GeneratorRequest::*;
        let (property, fallback) = match request {
            Next => {
                let value =
                    sent.ok_or_else(|| Diagnostic::internal("generator next without input"))?;
                let script = self.index.script("delegateStep")?;
                return Ok(self.body.call(
                    Callee::Direct(script),
                    vec![operand, source, value],
                    None,
                    self.handler,
                ));
            }
            Return => ("return", "delegateReturn"),
            Throw => ("throw", "delegateThrow"),
        };
        let key = self.literal(&Expr::String(property.into()))?;
        let method = self.read_key(source, key);
        let native = self.index.script(fallback)?;
        self.conditional(vec![method, source, operand], native, "delegateStep")
    }
    pub(super) fn close(&mut self, source: Register, abrupt: Register) -> Result<Register> {
        let key = self.literal(&Expr::String("return".into()))?;
        let method = self.read_key(source, key);
        let native = self.index.script("nativeClose")?;
        self.conditional(vec![method, source, abrupt], native, "protocolClose")
    }
    pub(super) fn iterates_protocol(&self) -> bool {
        self.index.accessors.iterators && !matches!(self.scope, Scope::IteratorNext)
    }

    pub(super) fn next(
        &mut self,
        cursor: Register,
        method: Register,
    ) -> Result<(Register, Register)> {
        let target = self.index.script("nextSyncIterator")?;
        let step = self.body.call(
            Callee::Direct(target),
            vec![cursor, method],
            None,
            self.handler,
        );
        let done = self.field(step, "done");
        Ok((step, done))
    }

    pub(super) fn close_if_active(
        &mut self,
        cursor: Register,
        done: Register,
        abrupt: bool,
    ) -> Result<()> {
        let more = self
            .body
            .compute(Expression::Unary(perry_hir::ir::UnaryOp::Not, done));
        self.body.boundary(Branch::If(more));
        let flag = self.literal(&Expr::Bool(abrupt))?;
        self.close(cursor, flag)?;
        self.body.boundary(Branch::End);
        Ok(())
    }

    pub(super) fn close_on_return(&mut self) -> Result<()> {
        for i in (0..self.iterators.len()).rev() {
            let (cursor, closed) = self.iterators[i];
            // A throwing return method must not be called a second time by the catch.
            let yes = self.literal(&Expr::Bool(true))?;
            self.body
                .effects
                .push(Effect::Copy(yes, Place::Local(closed)));
            let no = self.literal(&Expr::Bool(false))?;
            self.close(cursor, no)?;
        }
        Ok(())
    }

    pub(super) fn protocol_loop(&mut self, id: LocalId, block: &'h [Stmt]) -> Result<()> {
        let receiver = self.local(id).binding.slot;
        let cursor = self.open(receiver)?;
        let method = self.field(cursor, "next");
        self.loops += 1;
        self.body.boundary(Branch::Loop(None));
        let (step, done) = self.next(cursor, method)?;
        let test = self
            .body
            .compute(Expression::Unary(perry_hir::ir::UnaryOp::Not, done));
        self.body.boundary(Branch::Test(test));
        let value = self.field(step, "value");
        self.local(id).binding.slot = value;
        self.local(id).version = None;
        let closed = self.body.register();
        let no = self.literal(&Expr::Bool(false))?;
        self.body
            .effects
            .push(Effect::Copy(no, Place::Local(closed)));
        let failure = self.body.register();
        self.body.boundary(Branch::Protect(failure));
        let outer = self.handler.replace(failure);
        self.iterators.push((cursor, closed));
        self.block(block)?;
        self.iterators.pop();
        self.handler = outer;
        self.body.boundary(Branch::Catch);
        self.close_if_active(cursor, closed, true)?;
        self.body
            .effects
            .push(Effect::Copy(failure, Place::Exception(outer)));
        self.body.boundary(Branch::End);
        self.body.boundary(Branch::Advance(None));
        self.body.boundary(Branch::End);
        self.loops -= 1;
        self.close_if_active(cursor, done, false)
    }

    pub(super) fn cursor(&mut self, source: Register, view: u32) -> Result<Register> {
        use perry_input::Routine;
        let cursor =
            self.body
                .compute(Expression::Run(Routine::Iterator(view), source, None, None));
        let id = self.index.script("nativeIteratorNext")?;
        self.index.bodies[id.index()].scope = Scope::IteratorNext;
        self.types
            .func(crate::engine::types::FuncIdentity::Static(id));
        let method = self.module_value(ModuleBinding::Function(id))?;
        let key = self.literal(&Expr::String("next".into()))?;
        self.body.compute(Expression::Run(
            Routine::DefineMethod,
            cursor,
            Some(key),
            Some(method),
        ));
        Ok(cursor)
    }
}
