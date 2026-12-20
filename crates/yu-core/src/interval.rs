//! Finite structural type intervals, following Fresh.Interval.Numeric.
//! Solve simultaneous inequalities and independently check the resulting
//! assignment. An invariant field forces equality of the complete child.

use serde::Deserialize;
use std::collections::HashMap;

mod check;
mod closure;
mod decision;
mod deferred;
pub mod exports;
pub mod list;
pub(crate) mod projection;
mod rational;
pub use rational::Rational;
mod rows;
pub mod variance;
mod walk;

#[derive(Debug, Default, Deserialize)]
pub struct Problem {
    pub inequalities: Vec<(Term, Term)>,
    pub invariant: Vec<String>,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Hash)]
pub enum Term {
    Hole(u64),
    Any,
    Atom(Base),
    Field(String, Box<Term>),
    Arr(Box<Term>, Box<Term>),
}

#[derive(Clone, Copy, Debug, Deserialize, serde::Serialize, PartialEq, Eq, Hash)]
pub enum Base {
    Int,
    Bool,
    Str,
    Rat,
    Float,
}

impl Base {
    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "int" => Self::Int,
            "bool" => Self::Bool,
            "str" => Self::Str,
            "rat" | "frac" => Self::Rat,
            "float" => Self::Float,
            _ => return None,
        })
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Int => "int",
            Self::Bool => "bool",
            Self::Str => "str",
            Self::Rat => "rat",
            Self::Float => "float",
        }
    }

    pub fn below(self, upper: Self) -> bool {
        self == upper
            || matches!(
                (self, upper),
                (Self::Int, Self::Rat | Self::Float) | (Self::Rat, Self::Float)
            )
    }
}

impl Problem {
    /// Decide existence of a finite solution without constructing one.
    pub fn is_satisfiable(&self) -> bool {
        let (source, constraints) = self.lower();
        source.is_satisfiable(&constraints, &self.invariant)
    }

    /// Decide all constraints now and expose only requested parts of
    /// the same assignment as solve, through TypeRef::view.
    pub fn prepare(&self) -> Option<Solution> {
        let (source, constraints) = self.lower();
        source.prepare(&constraints, &self.invariant)
    }

    /// Return one witness for the entire system, including holes shared
    /// between inequalities. A failed final check rejects the problem.
    pub fn solve(&self) -> Option<Solution> {
        let (source, constraints) = self.lower();
        source.solve(&constraints, &self.invariant)
    }

    fn lower(&self) -> (Source<'_>, Vec<Edge>) {
        let mut source = Source::default();
        let mut constraints = Vec::with_capacity(self.inequalities.len());
        source.append(&self.inequalities, Variable::Ambient, &mut constraints);
        (source, constraints)
    }
}

impl Source<'_> {
    fn is_satisfiable(&self, constraints: &[Edge], invariant: &[String]) -> bool {
        decision::checked(&self.arena.nodes, constraints, &self.fixed(invariant)).is_some()
    }

    fn fixed(&self, invariant: &[String]) -> Vec<bool> {
        let mut fixed = vec![false; self.labels.len() + 1];
        for key in invariant {
            if let Some(&i) = self.labels.get(key.as_str()) {
                fixed[i] = true;
            }
        }
        fixed
    }

    fn solve(self, constraints: &[Edge], invariant: &[String]) -> Option<Solution> {
        let source = self;
        let fixed = source.fixed(invariant);
        let (mut values, resolved) = source.validated(constraints, &fixed)?;
        let nodes = &source.arena.nodes;
        let default = values.intern(Node::Any);
        let holes = nodes
            .iter()
            .zip(resolved)
            .filter_map(|(n, val)| {
                if let Node::Hole(Variable::Ambient(i)) = n {
                    Some((*i, val))
                } else {
                    None
                }
            })
            .collect();
        Some(Solution {
            holes,
            values: Values::Ready(values.nodes),
            labels: owned_labels(source.labels),
            default,
        })
    }

    fn validated(&self, constraints: &[Edge], fixed: &[bool]) -> Option<(Arena, Vec<Id>)> {
        let nodes = &self.arena.nodes;
        let mut edges = closure::Closure::new(nodes, constraints);
        loop {
            let mut values = Arena::default();
            let (assignment, pending) = walk::scan(nodes, fixed, &edges, &mut values)?;
            // New equalities use only original subterms. Each non-final
            // round must add a previously absent comparison.
            if edges.extend(nodes, &pending) {
                continue;
            }

            let resolved = check::substitute(nodes, &assignment, &mut values);
            if !check::accepts(constraints, &resolved, &values.nodes, fixed) {
                return None;
            }
            return Some((values, resolved));
        }
    }
}

fn owned_labels(names: HashMap<&str, Id>) -> Vec<String> {
    let mut labels = vec![String::new(); names.len() + 1];
    for (key, i) in names {
        labels[i] = key.to_owned();
    }
    labels
}

/// A finite shared type graph. Unconstrained variables default to Any.
#[derive(Debug)]
pub struct Solution {
    holes: HashMap<u64, Id>,
    values: Values,
    labels: Vec<String>,
    default: Id,
}

#[derive(Debug)]
enum Values {
    Ready(Vec<Node>),
    Deferred(Box<deferred::Plan>),
}

impl Solution {
    pub(crate) fn unconstrained() -> Self {
        Self {
            holes: HashMap::new(),
            values: Values::Ready(vec![Node::Any]),
            labels: vec![],
            default: 0,
        }
    }

    pub(crate) fn restore_names(&mut self, names: &[u64]) {
        self.holes = self
            .holes
            .drain()
            .map(|(i, t)| (names[i as usize], t))
            .collect();
    }

    pub fn get(&self, hole: u64) -> TypeRef<'_> {
        TypeRef(self, self.holes.get(&hole).copied().unwrap_or(self.default))
    }
}

#[derive(Clone, Copy, Debug)]
pub struct TypeRef<'a>(&'a Solution, Id);

#[derive(Clone, Copy, Debug)]
pub enum View<'a> {
    Any,
    Atom(Base),
    Field(&'a str, TypeRef<'a>),
    Arr(TypeRef<'a>, TypeRef<'a>),
}

impl<'a> TypeRef<'a> {
    fn node(self) -> Node {
        match &self.0.values {
            Values::Ready(nodes) => nodes[self.1],
            Values::Deferred(plan) => plan.view(self.1),
        }
    }

    /// Inspect one source node. A numeric atom needs at most two
    /// additional reads of the private chain in the shared graph.
    pub fn view(self) -> View<'a> {
        let child = |id| TypeRef(self.0, id);
        match self.node() {
            Node::Any => View::Any,
            Node::Atom(b) => View::Atom(b),
            Node::Field(NUMBER, a) => View::Atom(numeric_tag(a, |id| child(id).node())),
            Node::Field(k, a) => View::Field(&self.0.labels[k], child(a)),
            Node::Arr(a, b) => View::Arr(child(a), child(b)),
            Node::Hole(_) => unreachable!("substitution leaves only closed values"),
        }
    }
}

// Reserve a label id outside the user namespace, including the empty
// string. This implements the fresh label of Fresh.Interval.Numeric.
const NUMBER: usize = 0;

fn numeric_tag(child: Id, read: impl Fn(Id) -> Node) -> Base {
    match read(child) {
        Node::Field(_, grandchild) => match read(grandchild) {
            Node::Field(..) => Base::Int,
            _ => Base::Rat,
        },
        _ => Base::Float,
    }
}

type Id = usize;
type Edge = (Id, Id);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
enum Variable {
    Ambient(u64),
    Local(usize, u64),
    Offer(usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
enum Node {
    Hole(Variable),
    Any,
    Atom(Base),
    Field(usize, Id),
    Arr(Id, Id),
}

#[derive(Default)]
struct Arena {
    nodes: Vec<Node>,
    ids: HashMap<Node, Id>,
}

impl Arena {
    /// Each extra covariant layer narrows the allowed precision. All
    /// occurrences of numeric atoms share the same three interned nodes.
    fn atom(&mut self, base: Base) -> Id {
        let levels = match base {
            Base::Int => 3,
            Base::Rat => 2,
            Base::Float => 1,
            Base::Bool | Base::Str => return self.intern(Node::Atom(base)),
        };
        let mut child = self.intern(Node::Any);
        for _ in 0..levels {
            child = self.intern(Node::Field(NUMBER, child));
        }
        child
    }

    fn intern(&mut self, n: Node) -> Id {
        *self.ids.entry(n).or_insert_with(|| {
            let id = self.nodes.len();
            self.nodes.push(n);
            id
        })
    }
}

#[derive(Default)]
struct Source<'a> {
    arena: Arena,
    labels: HashMap<&'a str, usize>,
}

impl<'a> Source<'a> {
    fn append(
        &mut self,
        terms: impl IntoIterator<Item = &'a (Term, Term)>,
        slot: impl Fn(u64) -> Variable,
        out: &mut Vec<Edge>,
    ) {
        out.extend(
            terms
                .into_iter()
                .map(|(a, b)| (self.lower(a, &slot), self.lower(b, &slot))),
        );
    }

    // Postorder makes substitution a single forward traversal.
    fn lower(&mut self, t: &'a Term, slot: &impl Fn(u64) -> Variable) -> Id {
        let n = match t {
            Term::Hole(i) => Node::Hole(slot(*i)),
            Term::Any => Node::Any,
            Term::Atom(b) => return self.arena.atom(*b),
            Term::Field(label, a) => {
                let next = self.labels.len() + 1;
                let key = *self.labels.entry(label).or_insert(next);
                Node::Field(key, self.lower(a, slot))
            }
            Term::Arr(a, b) => Node::Arr(self.lower(a, slot), self.lower(b, slot)),
        };
        self.arena.intern(n)
    }
}
