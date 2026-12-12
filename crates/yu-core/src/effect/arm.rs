//! A shallow handler calling a jointly checked scalar group.
//! The active flag belongs to each suspended branch, never to the shared code.
use super::{Mark, Outcome};
use crate::{mono, recursive};
use num_bigint::BigInt;
use std::collections::HashMap;

pub enum Argument {
    Payload,
    Choose(BigInt, BigInt),
}

pub enum Test {
    Boolean,
    Zero,
}

pub struct Rule {
    pub mark: Mark,
    pub target: u64,
    pub argument: Argument,
    pub test: Test,
    pub yes: u64,
    pub no: u64,
}

impl Rule {
    fn entry(&self) -> mono::Entry {
        use mono::Entry::*;
        match (&self.argument, &self.test) {
            (Argument::Payload, Test::Boolean) => BoolBool(self.target),
            (Argument::Payload, Test::Zero) => BoolInt(self.target),
            (Argument::Choose(..), Test::Boolean) => IntBool(self.target),
            (Argument::Choose(..), Test::Zero) => IntInt(self.target),
        }
    }
}

#[derive(Debug)]
pub enum Error {
    Denied(u64),
    Type(recursive::Error),
    Link(mono::LinkError),
}

pub struct Arms {
    rules: Vec<Rule>,
    first: HashMap<Mark, usize>,
    program: mono::Program,
}

impl Arms {
    pub fn compile(
        defs: &recursive::Definitions,
        rules: Vec<Rule>,
        allows: impl Fn(u64) -> bool,
    ) -> Result<Self, Error> {
        let mut first = HashMap::new();
        for (i, rule) in rules.iter().enumerate() {
            if !allows(rule.mark.parent) {
                return Err(Error::Denied(rule.mark.parent));
            }
            first.entry(rule.mark.clone()).or_insert(i);
        }
        let entries = rules.iter().map(Rule::entry).collect();
        let batch = defs
            .resolve()
            .and_then(|r| r.export(entries))
            .map_err(Error::Type)?;
        let program = batch.image.link().map_err(Error::Link)?;
        Ok(Self {
            rules,
            first,
            program,
        })
    }

    pub fn runner(&self, fuel: usize, depth: usize) -> Runner<'_> {
        Runner {
            arms: Some(self),
            fuel,
            depth,
            #[cfg(feature = "jit")]
            native: None,
        }
    }

    #[cfg(feature = "jit")]
    pub fn jit(&self, fuel: usize, depth: usize) -> Result<Runner<'_>, mono::jit::Error> {
        Ok(Runner {
            native: Some(self.program.jit()?),
            ..self.runner(fuel, depth)
        })
    }
}

/// Fuel is per VM interaction. Depth is per scalar invocation.
pub struct Runner<'a> {
    arms: Option<&'a Arms>,
    pub(super) fuel: usize,
    depth: usize,
    #[cfg(feature = "jit")]
    native: Option<mono::jit::Jit<'a>>,
}

impl Runner<'_> {
    pub fn plain(fuel: usize) -> Self {
        Self {
            arms: None,
            fuel,
            depth: 0,
            #[cfg(feature = "jit")]
            native: None,
        }
    }

    /// A miss preserves the wrapper across forwarding. A hit consumes it
    /// before resumption, including when the next request has the same mark.
    pub fn react<'p>(&self, active: bool, outcome: Outcome<'p>) -> (bool, Outcome<'p>) {
        let (true, Some(arms), Outcome::Suspended(q)) = (active, self.arms, &outcome) else {
            return (active, outcome);
        };
        let Some(&i) = arms.first.get(q.mark) else {
            return (true, outcome);
        };
        let rule = &arms.rules[i];
        let arg = match &rule.argument {
            Argument::Payload => mono::Value::Bit(q.payload),
            Argument::Choose(a, b) => mono::Value::Num(if q.payload { a } else { b }.clone()),
        };
        #[cfg(feature = "jit")]
        let result = match &self.native {
            Some(native) => native.run(i, arg, self.depth),
            None => arms.program.run(i, arg, self.depth),
        };
        #[cfg(not(feature = "jit"))]
        let result = arms.program.run(i, arg, self.depth);
        let test = match (&rule.test, result) {
            (Test::Boolean, mono::Outcome::Ok(mono::Value::Bit(b))) => b,
            (Test::Zero, mono::Outcome::Ok(mono::Value::Num(n))) => n == BigInt::ZERO,
            (_, mono::Outcome::Timeout) => return (false, Outcome::Timeout),
            _ => return (false, Outcome::Stuck),
        };
        (
            false,
            q.resume(if test { rule.yes } else { rule.no }, self.fuel),
        )
    }
}
