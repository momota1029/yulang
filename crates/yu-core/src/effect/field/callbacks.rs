//! Specialize the closed callbacks of Fresh.Effect.Branch.FieldScalar.
//! Operations of the enclosing fields stay in the caller's effect row.
use super::{Arrow, Field, Return};
use crate::{
    effect::infer::Row,
    interval::{Base, Problem, Solution, Term, View},
    mono::{Code, Entry, Image, Instr, Operand},
};
use std::collections::HashMap;

/// A sequence of calls on a known receiver. Offsets are in declaration
/// order. The emitted code implements each callback, not the receiver.
pub struct Calls {
    solution: Solution,
    effects: Row,
    sites: Vec<(usize, Body)>,
    fields: HashMap<usize, Field>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Deserialize)]
pub enum Body {
    Input,
    Int(u64),
    Bit(bool),
}

impl Body {
    pub(crate) fn constrain(self, field: &Field, problem: &mut Problem) {
        let input = &field.expected.input;
        let actual = match self {
            Body::Input => Arrow {
                input: input.clone(),
                output: input.clone(),
            },
            Body::Int(_) => Arrow {
                input: Term::Any,
                output: Term::Atom(Base::Int),
            },
            Body::Bit(_) => Arrow {
                input: Term::Any,
                output: Term::Atom(Base::Bool),
            },
        };
        field.constrain(actual, problem);
    }
}

impl Calls {
    pub fn solution(&self) -> &Solution {
        &self.solution
    }

    pub fn effects(&self) -> &Row {
        &self.effects
    }

    pub fn slots(&self) -> impl ExactSizeIterator<Item = usize> + '_ {
        self.sites.iter().map(|&(i, _)| i)
    }

    pub fn result(&self) -> Option<&Return> {
        self.sites.last().map(|(i, _)| &self.fields[i].result)
    }

    /// Export one typed entry per call, sharing identical function bodies.
    /// Return the first call index with a non-scalar or unresolved ABI.
    /// A successful type check need not select a scalar specialization.
    pub fn image(&self) -> Result<Image, usize> {
        let mut labels = HashMap::new();
        let mut code = Vec::new();
        let mut entries = Vec::with_capacity(self.sites.len());
        for (i, &(slot, body)) in self.sites.iter().enumerate() {
            let expected = &self.fields[&slot].expected;
            let input = self.scalar(&expected.input).ok_or(i)?;
            let output = self.scalar(&expected.output).ok_or(i)?;
            let label = *labels.entry(body).or_insert_with(|| {
                let label = code.len() as u64;
                let operand = match body {
                    Body::Input => Operand::Input,
                    Body::Int(x) => Operand::Const(x.into()),
                    Body::Bit(b) => Operand::Const(b.into()),
                };
                code.push((label, Code::One(Instr::Ret(operand))));
                label
            });
            entries.push(match (input, output) {
                (Base::Int, Base::Int) => Entry::IntInt(label),
                (Base::Int, Base::Bool) => Entry::IntBool(label),
                (Base::Bool, Base::Int) => Entry::BoolInt(label),
                (Base::Bool, Base::Bool) => Entry::BoolBool(label),
                _ => return Err(i),
            });
        }
        Ok(Image { code, entries })
    }

    fn scalar(&self, t: &Term) -> Option<Base> {
        match t {
            Term::Atom(b) => Some(*b),
            Term::Hole(id) => match self.solution.get(*id).view() {
                View::Atom(b) => Some(b),
                _ => None,
            },
            _ => None,
        }
    }
}

/// Intern each resolved field once per receiver. The pending constraints
/// can mention the same holes as the caller's initializer and result.
pub struct Batch {
    problem: Problem,
    effects: Row,
    sites: Vec<(usize, Body)>,
    fields: HashMap<usize, Field>,
}

impl Batch {
    pub fn new(problem: Problem) -> Self {
        Self {
            problem,
            effects: Row::new(),
            sites: Vec::new(),
            fields: HashMap::new(),
        }
    }

    pub fn push<E>(
        &mut self,
        slot: usize,
        body: Body,
        resolve: impl FnOnce() -> Result<Field, E>,
    ) -> Result<(), E> {
        use std::collections::hash_map::Entry;
        let field = match self.fields.entry(slot) {
            Entry::Occupied(e) => e.into_mut(),
            Entry::Vacant(e) => {
                let field = resolve()?;
                // These callbacks are pure. Transfer.project([]) always
                // yields exactly the fixed part of the outer row.
                self.effects
                    .extend(field.effects.result().fixed.iter().cloned());
                e.insert(field)
            }
        };
        body.constrain(field, &mut self.problem);
        self.sites.push((slot, body));
        Ok(())
    }

    pub fn solve(self) -> Option<Calls> {
        Some(Calls {
            solution: self.problem.prepare()?,
            effects: self.effects,
            sites: self.sites,
            fields: self.fields,
        })
    }
}
