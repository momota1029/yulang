//! Pure recursive source groups from Fresh.Effect...Link.Rec.Definitions.
//! Function IDs also name their result variables. A slot belongs to
//! its component unless it is explicitly captured by the group.

use std::collections::HashMap;

use serde::Deserialize;

use crate::interval::{Solution, Term, exports::Table};
use crate::mono::{
    Entry, Image, Value,
    assemble::assemble,
    assemble::{Draft, Pick},
    client::Client,
    direct::{CompileError, Compiled},
    infer,
};

pub mod branch;
pub mod effects;
pub(crate) mod graph;
mod lower;
mod resolve;
mod scheme;

#[derive(Debug, Deserialize)]
pub struct Definitions {
    pub names: Vec<u64>,
    pub declarations: HashMap<u64, Definition>,
    pub captured: Vec<u64>,
}

impl Definitions {
    pub fn resolve(&self) -> Result<Resolved, Error> {
        resolve::run(lower::build(self)?)
    }

    pub fn compile(&self, client: Client) -> Result<Compiled, Error> {
        self.resolve()?.compile(client)
    }
}

#[derive(Debug)]
pub struct Resolved {
    exports: Table<scheme::Shared>,
    captures: Vec<u64>,
    drafts: Vec<(u64, Draft)>,
    plan: Vec<Pick>,
    stats: Stats,
}

impl Resolved {
    pub fn stats(&self) -> Stats {
        self.stats
    }
    pub fn plan(&self) -> &[Pick] {
        &self.plan
    }

    /// Check all requested signatures with a single assignment for captured slots.
    pub fn solve(&self, route: &[Entry]) -> Option<Solution> {
        let mut solution = infer::solve(&self.exports, route)?;
        solution.restore_names(&self.captures);
        Some(solution)
    }

    /// Fresh.Mono.Native.build after resolution. Validate all exports
    /// together before erasing the captured variables.
    pub fn export(self, entries: Vec<Entry>) -> Result<Batch, Error> {
        let witness = self
            .solve(&entries)
            .ok_or(Error::Client(CompileError::NoSolution))?;
        let image = assemble(self.drafts, self.plan, entries)
            .map_err(|e| Error::Client(CompileError::Unresolved(e)))?;
        Ok(Batch { image, witness })
    }

    pub fn compile(self, client: Client) -> Result<Compiled, Error> {
        let mut result = client
            .compile_resolved(
                &self.exports,
                self.captures.is_empty(),
                self.drafts,
                self.plan,
            )
            .map_err(Error::Client)?;
        result.witness.restore_names(&self.captures);
        Ok(result)
    }
}

#[derive(Debug)]
pub struct Batch {
    pub image: Image,
    pub witness: Solution,
}

#[derive(Debug, Default, Copy, Clone, PartialEq, Eq)]
pub struct Stats {
    pub rounds: usize,
    pub graphs: usize,
    pub saved_components: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    MissingDefinition(u64),
    MissingTarget {
        caller: u64,
        target: u64,
    },
    Unresolved {
        caller: u64,
        producer: u64,
        key: String,
        slot: u64,
    },
    InconsistentComponent(u64),
    InconsistentCaptures,
    Client(CompileError),
}

#[derive(Debug, Deserialize)]
pub struct Definition {
    pub param: Parameter,
    pub body: Body,
    #[serde(default)]
    pub extra: Vec<Clause>,
}

#[derive(Debug, Deserialize)]
pub enum Clause {
    Le(Term, Term),
    Same(u64, u64),
    Within(u64, Vec<Term>, Vec<Term>),
}

#[derive(Debug, Deserialize)]
pub enum Parameter {
    Plain(Term),
    Method(String, String, Term),
}

#[derive(Debug, Deserialize)]
pub enum Body {
    One(Action),
    IfZero(Action, Action),
}

#[derive(Debug, Deserialize)]
pub enum Action {
    Ret(Arg),
    Call(u64, Arg),
    Dot(u64, String, u64, Arg),
}

#[derive(Debug, Deserialize)]
pub enum Arg {
    Input,
    Literal(Value),
    Dec,
    Pack(String, Box<Arg>),
    Unpack(String, u64),
}
