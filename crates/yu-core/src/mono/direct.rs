//! Compile and run a scalar client with the projected schemes, drafts,
//! and resolution plan of one recursive group. As in Fresh.Mono.direct,
//! each invocation uses the entry at its syntactic position.

use super::{
    Entry, Image, LinkError, Outcome, Program, Scalar, Value,
    assemble::{Draft, Pick, Unresolved, assemble},
    client::{Client, Env, Semantics},
    predict::Statement,
    two_pass,
};
use crate::interval::{
    Solution,
    exports::{Scheme, Table},
};
use num_bigint::BigInt;
use serde::{Deserialize, Serialize};

#[derive(Debug)]
pub struct Compiled {
    client: Client,
    image: Image,
    pub output: Scalar,
    pub witness: Solution,
}

#[derive(Debug, PartialEq, Eq)]
pub enum CompileError {
    NoSolution,
    Unresolved(Unresolved),
}

impl Client {
    /// The caller must supply schemes and erased drafts for the same
    /// group and method plan. This layer cannot reconstruct the group.
    pub fn compile(
        self,
        exports: &Table<impl Scheme>,
        drafts: Vec<(u64, Draft)>,
        plan: Vec<Pick>,
    ) -> Result<Compiled, CompileError> {
        let inferred = self.infer(exports).ok_or(CompileError::NoSolution)?;
        self.finish(inferred, drafts, plan)
    }

    /// The recursive resolver has checked every declaration. Only
    /// groups with an empty capture list can skip joint validation.
    pub(crate) fn compile_resolved(
        self,
        exports: &Table<impl Scheme>,
        independent: bool,
        drafts: Vec<(u64, Draft)>,
        plan: Vec<Pick>,
    ) -> Result<Compiled, CompileError> {
        let inferred =
            two_pass::resolve(&self, exports, independent).ok_or(CompileError::NoSolution)?;
        self.finish(inferred, drafts, plan)
    }

    fn finish(
        self,
        (route, output, witness): (Vec<Entry>, Scalar, Solution),
        drafts: Vec<(u64, Draft)>,
        plan: Vec<Pick>,
    ) -> Result<Compiled, CompileError> {
        let image = assemble(drafts, plan, route).map_err(CompileError::Unresolved)?;
        Ok(Compiled {
            client: self,
            image,
            output,
            witness,
        })
    }
}

/// A closed client and its monomorphic functions. Invocation order
/// selects the entry, even when two entries point at the same body.
#[derive(Debug, Deserialize, Serialize)]
pub struct ModuleImage {
    pub client: Client,
    pub image: Image,
    pub output: Scalar,
}

#[derive(Debug, PartialEq, Eq)]
pub enum ModuleError {
    Client,
    Code(LinkError),
}

impl ModuleImage {
    /// Validate the finite client against the saved entry list. As in
    /// Calls.File.load, this needs neither schemes nor a syntax tree.
    pub fn link(self) -> Result<Executable, ModuleError> {
        if self.client.check(&self.image.entries) != Some(self.output) {
            return Err(ModuleError::Client);
        }
        self.link_checked().map_err(ModuleError::Code)
    }

    fn link_checked(self) -> Result<Executable, LinkError> {
        Ok(Executable {
            client: self.client,
            program: self.image.link()?,
        })
    }
}

impl Compiled {
    pub fn image(&self) -> &Image {
        &self.image
    }

    pub fn into_module(self) -> ModuleImage {
        ModuleImage {
            client: self.client,
            image: self.image,
            output: self.output,
        }
    }

    pub fn link(self) -> Result<Executable, LinkError> {
        self.into_module().link_checked()
    }
}

#[derive(Debug)]
pub struct Executable {
    client: Client,
    program: Program,
}

impl Executable {
    pub fn program(&self) -> &Program {
        &self.program
    }

    pub fn run(&self, depth: usize) -> Outcome {
        self.evaluate(|i, x| self.program.run(i, x, depth))
    }

    pub(super) fn evaluate(&self, call: impl Fn(usize, Value) -> Outcome) -> Outcome {
        let mut env = Env::<Value>::new(&self.client.captured);
        let mut entry = 0;
        for statement in &self.client.body {
            let (name, rhs) = match statement {
                Statement::Unknown(_) => return Outcome::Stuck,
                Statement::Let(name, rhs) | Statement::Invoke(name, _, rhs) => (name, rhs),
            };
            let Some(mut value) = env.eval(rhs) else {
                return Outcome::Stuck;
            };
            if let Statement::Invoke(..) = statement {
                match call(entry, value) {
                    Outcome::Ok(v) => value = v,
                    stop => return stop,
                }
                entry += 1;
            }
            env.insert(*name, value);
        }
        env.get(self.client.result)
            .map_or(Outcome::Stuck, Outcome::Ok)
    }
}

impl Semantics for Value {
    fn literal(value: &Value) -> Self {
        value.clone()
    }

    fn add(self, rhs: impl FnOnce() -> Option<Self>) -> Option<Self> {
        let Value::Num(mut x) = self else { return None };
        let Value::Num(y) = rhs()? else { return None };
        x += y;
        Some(Value::Num(x))
    }

    fn zero(self) -> Option<Self> {
        let Value::Num(x) = self else { return None };
        Some(Value::Bit(x == BigInt::ZERO))
    }
}
