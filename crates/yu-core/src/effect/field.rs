//! Annotated fields after substituting the receiver arguments.
//! Corresponds to Fresh.Effect.Branch.Open.{Bound, Transfer}.
use super::infer::Row;
use crate::interval::{Problem, Term};
use serde::Deserialize;
use std::collections::HashSet;

pub mod callbacks;

/// Fixed marks and field-local effect variables, scoped to one field.
#[derive(Clone, Debug, Default, Deserialize)]
pub struct Bound {
    pub fixed: Row,
    pub params: HashSet<usize>,
}

impl Bound {
    /// Normalize a sum in the inferred body. A finite mask may remove
    /// marks but cannot discharge a universally quantified variable.
    pub fn include(&mut self, other: &Self) {
        self.fixed.extend(other.fixed.iter().cloned());
        self.params.extend(&other.params);
    }

    pub fn mask(&mut self, caught: &Row) {
        self.fixed.retain(|o| !caught.contains(o));
    }

    pub fn admits(&self, body: &Self) -> bool {
        body.params.is_subset(&self.params) && body.fixed.is_subset(&self.fixed)
    }
}

/// A field taking one function argument. Keep the same receiver holes
/// across applications. The row instantiation is private to each call.
#[derive(Debug)]
pub struct Field {
    pub expected: Arrow,
    pub result: Return,
    pub effects: Transfer,
}

#[derive(Debug)]
pub struct Arrow {
    pub input: Term,
    pub output: Term,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Return {
    Unit,
    Value(Term),
}

impl Field {
    /// Require the actual function type to be below the expected one.
    /// Solve the joint system after collecting calls and other uses.
    /// A rejected row leaves the constraints untouched.
    pub fn apply(&self, arg: Arrow, row: Row, problem: &mut Problem) -> Option<Row> {
        let out = self.effects.project(row)?;
        self.constrain(arg, problem);
        Some(out)
    }

    fn constrain(&self, arg: Arrow, problem: &mut Problem) {
        problem.inequalities.extend([
            (self.expected.input.clone(), arg.input),
            (arg.output, self.expected.output.clone()),
        ]);
    }
}

#[derive(Debug)]
pub struct Transfer {
    accepts: Bound,
    emits: Bound,
    passes: bool,
}

impl Transfer {
    pub fn new(accepts: Bound, emits: Bound) -> Self {
        let passes = accepts.params.is_subset(&emits.params);
        Self {
            accepts,
            emits,
            passes,
        }
    }

    pub fn callback(&self) -> &Bound {
        &self.accepts
    }

    pub fn result(&self) -> &Bound {
        &self.emits
    }

    /// Least result row. If any parameter is private to the callback
    /// it can absorb the entire residual without affecting the result.
    pub fn project(&self, mut actual: Row) -> Option<Row> {
        if !self.passes {
            return Some(self.emits.fixed.clone());
        }
        if self.accepts.params.is_empty() {
            return actual
                .is_subset(&self.accepts.fixed)
                .then(|| self.emits.fixed.clone());
        }
        if !self.accepts.fixed.is_empty() {
            actual.retain(|o| !self.accepts.fixed.contains(o));
        }
        actual.extend(self.emits.fixed.iter().cloned());
        Some(actual)
    }
}
