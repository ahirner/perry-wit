//! Array element access, mutation and iteration.
use super::*;
use crate::lower::control_flow::{ArrayOutput, Holes, Input, Span};
use perry_mir::ArrayAtOp;

mod callback;
mod index;
mod loops;
mod transform;
