//! Instantiate projected SCC schemes. The inequalities are
//! Fresh.Interval.Center.compile outputs for the required formula
//! and each exported function. The leading outer slot of a scheme is
//! its offered type. Every other outer slot denotes an ambient center.

use serde::Deserialize;
use std::collections::{HashMap, HashSet};

use super::{Base, Edge, Node, Solution, Source, Term, Variable};

/// The input format of the Lean bridge, with one flat scheme per declaration.
pub type Exports = Table<Vec<(Term, Term)>>;

#[derive(Debug, Deserialize)]
pub struct Table<S> {
    pub required: Vec<(Term, Term)>,
    pub signatures: HashMap<u64, S>,
    pub invariant: Vec<String>,
}

/// A scheme can also be a declaration-specific offer followed by
/// the shared bounds of its component. Renaming spans both parts.
pub trait Scheme {
    fn bounds(&self) -> impl Iterator<Item = &(Term, Term)>;
}

impl Scheme for Vec<(Term, Term)> {
    fn bounds(&self) -> impl Iterator<Item = &(Term, Term)> {
        self.iter()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Demand {
    pub target: u64,
    pub input: Base,
    pub output: Base,
}

impl<S: Scheme> Table<S> {
    /// Test all uses together, leaving the shared ambient types open.
    pub fn is_satisfiable(&self, requests: impl IntoIterator<Item = Demand>) -> bool {
        self.lower(requests).is_some_and(|(source, constraints)| {
            source.is_satisfiable(&constraints, &self.invariant)
        })
    }

    /// Retain the joint witness as a table and defer its projections.
    pub fn prepare(&self, requests: impl IntoIterator<Item = Demand>) -> Option<Solution> {
        let (source, constraints) = self.lower(requests)?;
        source.prepare(&constraints, &self.invariant)
    }

    /// Solve a conjunction for one common ambient witness. Unused
    /// declarations are checked by the required formula.
    pub fn solve(&self, requests: impl IntoIterator<Item = Demand>) -> Option<Solution> {
        let (source, constraints) = self.lower(requests)?;
        source.solve(&constraints, &self.invariant)
    }

    fn lower(&self, requests: impl IntoIterator<Item = Demand>) -> Option<(Source<'_>, Vec<Edge>)> {
        let mut source = Source::default();
        let mut constraints = Vec::with_capacity(self.required.len());
        source.append(
            &self.required,
            |i| {
                if i % 2 == 0 {
                    Variable::Ambient(i / 2)
                } else {
                    Variable::Local(0, i / 2)
                }
            },
            &mut constraints,
        );

        // Identical demands may reuse one existential proof at a given
        // ambient assignment (Link.available_subset in both directions).
        let mut seen = HashSet::new();
        for request in requests {
            if !seen.insert(request) {
                continue;
            }
            let signature = self.signatures.get(&request.target)?;
            let instance = seen.len();
            let offer = Variable::Offer(instance);
            source.append(
                signature.bounds(),
                |i| match i {
                    0 => offer,
                    _ if i % 2 == 0 => Variable::Ambient(i / 2 - 1),
                    _ => Variable::Local(instance, i / 2),
                },
                &mut constraints,
            );
            let arena = &mut source.arena;
            let arg = arena.intern(Node::Atom(request.input));
            let result = arena.intern(Node::Atom(request.output));
            let target = arena.intern(Node::Arr(arg, result));
            let provided = arena.intern(Node::Hole(offer));
            constraints.push((provided, target));
        }
        Some((source, constraints))
    }
}
