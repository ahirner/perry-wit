//! Source identities and the calling convention before preparation erases static functions.
use crate::attrs::{attribute, set_attribute};
use pliron::{
    attribute::Attribute, context::Context, derive::pliron_attr, identifier::Identifier, op::Op,
};

#[pliron_attr(name = "perry.instance", format, verifier = "succ")]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Instance {
    pub function: u32,
    pub specialization: u32,
}

#[pliron_attr(name = "perry.local", format, verifier = "succ")]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Local(pub u32);

#[pliron::derive::format]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Argument {
    Environment,
    Parameter(u32),
}

#[pliron_attr(
    name = "perry.parameters",
    format = "`[` vec($0, CharSpace(`,`)) `]`",
    verifier = "succ"
)]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Parameters(pub Vec<Argument>);

pliron::dict_key!(INSTANCE, "perry_instance");
pliron::dict_key!(LOCAL, "perry_local");
pliron::dict_key!(PARAMETERS, "perry_parameters");

pub trait SourceAttribute: Attribute + Clone {
    fn key() -> &'static Identifier;

    fn attach(self, ctx: &Context, op: &impl Op) {
        set_attribute(ctx, op.get_operation(), Self::key(), self);
    }

    fn of(ctx: &Context, op: &impl Op) -> Option<Self> {
        attribute(ctx, op.get_operation(), Self::key())
    }
}

impl SourceAttribute for Instance {
    fn key() -> &'static Identifier {
        &INSTANCE
    }
}

impl SourceAttribute for Local {
    fn key() -> &'static Identifier {
        &LOCAL
    }
}

impl SourceAttribute for Parameters {
    fn key() -> &'static Identifier {
        &PARAMETERS
    }
}
