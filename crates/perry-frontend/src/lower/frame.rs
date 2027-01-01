//! Function-local state and lexical jump destinations during MIR lowering.
use super::*;
use perry_mir::iteration::IterableRecord;

use crate::engine::decisions::IteratorTargets;

#[derive(Clone, Copy)]
pub(super) struct RuntimeIterator {
    pub(super) state: Value,
    pub(super) targets: IteratorTargets,
}

#[derive(Clone, Copy)]
pub(super) enum DynamicInput {
    Runtime(RuntimeIterator),
    Cursor {
        cursor: LiveCursor,
        output: Value,
    },
    Native {
        source: Value,
        output: Value,
        bound: Value,
    },
}

#[derive(Clone, Copy)]
pub(super) struct LiveCursor {
    pub(super) cursor: Value,
    pub(super) source: Value,
    pub(super) record: IterableRecord,
}

impl LiveCursor {
    pub(super) fn shared(self) -> bool {
        matches!(self.record, IterableRecord::Iterator(_))
    }
}

/// A static superclass or the evaluated base and prototype of a dynamic `extends`.
#[derive(Clone, Copy)]
pub(super) enum Heritage {
    Class(Value),
    Value { parent: Value, prototype: Value },
}

pub(super) enum StaticField<'s> {
    Class(
        &'s crate::engine::program::InstanceClass<'s>,
        Option<&'s perry_hir::ir::ClassField>,
    ),
    Local(LocalId),
}

pub(super) struct ComputedMember {
    pub(super) key: Value,
    pub(super) is_static: bool,
    pub(super) kind: crate::source::MemberKind,
    pub(super) arm: crate::engine::types::BoxedId,
}

#[derive(Clone, Copy)]
pub(super) struct PatternIterator {
    pub(super) payload: LocalId,
    pub(super) input: DynamicInput,
    pub(super) position: Value,
}

#[derive(Clone, Copy)]
pub(super) enum This {
    Unbound,
    Bound(Value),
    /// The allocation is passed to the parent. Only its result initializes the binding.
    Derived {
        allocation: Value,
        slot: Value,
    },
}

pub(super) struct Frame<'s> {
    pub(super) owner: BodyOwner,
    pub(super) patterns: Vec<PatternIterator>,
    pub(super) this: This,
    /// The own properties of the generator function expression's evaluation that runs
    /// ([FunctionBuilder::generator_properties]).
    pub(super) generator_properties: Option<Value>,
    pub(super) class_environment: Option<(crate::source::ClassId, Value)>,
    /// Keys evaluated before the fresh class and its prototype exist.
    pub(super) class_members: HashMap<crate::source::ClassId, Vec<ComputedMember>>,
    pub(super) controls: Vec<Control<'s>>,
    pub(super) return_to: Option<Ptr<BasicBlock>>,
}

impl<'s> Frame<'s> {
    pub(super) fn new(owner: BodyOwner, this: This) -> Self {
        Self {
            owner,
            this,
            generator_properties: None,
            class_environment: None,
            class_members: HashMap::new(),
            patterns: Vec::new(),
            controls: Vec::new(),
            return_to: None,
        }
    }
    /// The environment of the class whose code is being lowered.
    pub(super) fn class_env(&self) -> Result<Value> {
        let (_, env) = self
            .class_environment
            .ok_or_else(|| internal!("missing class environment"))?;
        Ok(env)
    }

    pub(super) fn pattern(&self, expr: &Expr) -> Option<PatternIterator> {
        let Expr::LocalGet(id) = expr else {
            return None;
        };
        self.patterns
            .iter()
            .rev()
            .find(|p| p.payload == *id)
            .copied()
    }

    pub(super) fn jump_target(
        &self,
        jump: Jump,
        label: Option<&str>,
    ) -> Result<(usize, Ptr<BasicBlock>)> {
        self.controls
            .iter()
            .enumerate()
            .rev()
            .find_map(|(index, control)| {
                control
                    .target(jump, label)
                    .map(|target| (index + 1, target))
            })
            .ok_or_else(|| match label {
                Some(label) => diag!(
                    codes::PARSE_ERROR,
                    "{} {label} has no enclosing target",
                    match jump {
                        Jump::Break => "break",
                        Jump::Continue => "continue",
                    }
                ),
                None => diag!(codes::PARSE_ERROR, "break/continue has no enclosing target"),
            })
    }
}

pub(super) enum Control<'s> {
    Finally {
        body: &'s [Stmt],
        handler: Option<Handler>,
    },
    IteratorClose {
        iterator: RuntimeIterator,
        handler: Option<Handler>,
    },
    Loop {
        label: Option<&'s str>,
        continue_to: Ptr<BasicBlock>,
        break_to: Ptr<BasicBlock>,
    },
    Switch {
        label: Option<&'s str>,
        break_to: Ptr<BasicBlock>,
    },
    Labeled {
        label: &'s str,
        break_to: Ptr<BasicBlock>,
    },
}

#[derive(Clone, Copy)]
pub(super) enum Jump {
    Break,
    Continue,
}

impl Control<'_> {
    fn target(&self, jump: Jump, label: Option<&str>) -> Option<Ptr<BasicBlock>> {
        let (own_label, break_to, continue_to) = match self {
            Self::Finally { .. } | Self::IteratorClose { .. } => return None,
            Self::Loop {
                label,
                break_to,
                continue_to,
            } => (*label, *break_to, Some(*continue_to)),
            Self::Switch { label, break_to } => (*label, *break_to, None),
            Self::Labeled { label, break_to } => (Some(*label), *break_to, None),
        };
        if let Some(label) = label {
            if own_label != Some(label) {
                return None;
            }
        } else if matches!(self, Self::Labeled { .. }) {
            return None;
        }
        match jump {
            Jump::Break => Some(break_to),
            Jump::Continue => continue_to,
        }
    }
}

/// The exceptional edge carries the thrown status into this block.
pub(super) type Handler = Ptr<BasicBlock>;
