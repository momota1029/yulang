//! A method sees the current marked row, prior to its own application.
//! Each step consumes the receiver and checks only the new handler.
//! The closed code contains no method scope or inference state.
use super::{Base, Union};
use crate::{
    effect::{
        Arm, Instr, Mark,
        infer::{self, Point, Summary},
    },
    method::{Direct, Scope, Selection, Target},
};
use serde::{Deserialize, Serialize};

mod tape;

#[derive(Debug, Clone)]
pub struct Action {
    code: Instr,
    summary: Summary,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Type(infer::Error),
    Unhandled(Mark),
    NonScalar,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(try_from = "Wire")]
pub struct Closed {
    #[serde(serialize_with = "tape::serialize")]
    pub(super) code: Instr,
    pub(super) fuel: usize,
    #[serde(skip)]
    pub(super) result: Union,
}

impl Action {
    pub fn new(code: Instr, allows: &dyn Fn(&Instr, u64) -> bool) -> Result<Self, Error> {
        let summary = code.infer(allows).map_err(Error::Type)?;
        Ok(Self { code, summary })
    }

    #[cfg(feature = "syntax")]
    pub(crate) fn code(&self) -> &Instr {
        &self.code
    }

    pub fn summary(&self) -> &Summary {
        &self.summary
    }

    /// Only occurrences at the current site are visible. Selection
    /// compares each candidate with the first and ignores repetitions
    /// from multiple operations of the same parent.
    pub fn resolve<I: IntoIterator<Item = Direct>>(
        &self,
        scope: &Scope,
        name: u64,
        direct: impl FnMut(&Point) -> I,
    ) -> Selection<Target> {
        Self::select(&self.summary, scope, name, direct)
    }

    pub(crate) fn select<I: IntoIterator<Item = Direct>>(
        summary: &Summary,
        scope: &Scope,
        name: u64,
        direct: impl FnMut(&Point) -> I,
    ) -> Selection<Target> {
        let hits: Vec<_> = summary.values.iter().flat_map(direct).collect();
        let visible = summary
            .row
            .iter()
            .filter(|mark| mark.weight.iter().all(|&w| w == 0))
            .map(|mark| mark.parent);
        let receiver = (!summary.values.is_empty()).then_some(hits.as_slice());
        scope.resolve(name, receiver, visible)
    }

    /// Emit a direct value method without installing a handler. Requests
    /// made by the operand carry the method in their continuation.
    #[cfg(feature = "syntax")]
    pub(crate) fn then(self, body: &Instr) -> Result<Self, Error> {
        let summary = infer::apply_value(self.summary, body).map_err(Error::Type)?;
        Ok(Self {
            code: Instr::Seq(Box::new(self.code), Box::new(body.clone())),
            summary,
        })
    }

    pub fn install(
        self,
        ops: Vec<Arm>,
        values: Vec<Arm>,
        allows: &dyn Fn(&Instr, u64) -> bool,
    ) -> Result<Self, Error> {
        // An act method wraps its receiver in the caller's root zone.
        if ops
            .iter()
            .filter_map(|a| a.target.as_ref())
            .any(|m| m.weight.iter().any(|&w| w != 0))
        {
            return Err(Error::Type(infer::Error::BadArm));
        }
        let code = Instr::Install(Box::new(self.code), ops, values);
        let summary = infer::install(&code, self.summary, allows).map_err(Error::Type)?;
        Ok(Self { code, summary })
    }

    pub fn close(self, fuel: usize) -> Result<Closed, Error> {
        if let Some(mark) = self
            .summary
            .row
            .into_iter()
            .min_by(|a, b| (a.parent, a.op, &a.weight).cmp(&(b.parent, b.op, &b.weight)))
        {
            return Err(Error::Unhandled(mark));
        }
        let mut result = Union::NEVER;
        for value in self.summary.values {
            let tag = match value {
                Point::Int(()) => Base::Int,
                Point::Bit(_) => Base::Bool,
                Point::Tag(..) => return Err(Error::NonScalar),
            };
            result = result.join(Union::atom(tag));
        }
        Ok(Closed {
            code: self.code,
            fuel,
            result,
        })
    }
}

#[derive(Deserialize)]
struct Wire {
    #[serde(deserialize_with = "tape::deserialize")]
    code: Instr,
    fuel: usize,
}

impl TryFrom<Wire> for Closed {
    type Error = &'static str;
    fn try_from(wire: Wire) -> Result<Self, Self::Error> {
        // Source permissions have been erased. Recompute the full type
        // and residual row once on load, before checking concrete callers.
        Action::new(wire.code, &|_, _| true)
            .and_then(|a| a.close(wire.fuel))
            .map_err(|_| "invalid or open handler computation")
    }
}
