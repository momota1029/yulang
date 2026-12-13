use super::{
    Base, Diagnostic, Error,
    shape::{Place, Shape},
};
use crate::recursive::graph;
use std::{fmt, ops::Range};

#[cfg(test)]
mod tests;

mod precision;
pub(super) use precision::Precision;

/// A closed union of runtime atoms. An unsolved center instead has
/// both a lower and an upper bound, and may depend on other centers.
#[derive(Debug, Copy, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Union(u8);

const ATOMS: [Base; 5] = [Base::Int, Base::Str, Base::Bool, Base::Rat, Base::Float];

impl Union {
    pub const NEVER: Self = Self(0);
    pub const ALL: Self = Self((1 << ATOMS.len()) - 1);

    pub const fn atom(a: Base) -> Self {
        Self(1 << a as u8)
    }
    pub fn contains(self, a: Base) -> bool {
        self.0 & Self::atom(a).0 != 0
    }
    pub fn join(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
    /// Tags accepted by the type denoted by this representation mask.
    pub fn downward(self) -> Self {
        if self.contains(Base::Float) {
            self.join(Self::atom(Base::Rat)).join(Self::atom(Base::Int))
        } else if self.contains(Base::Rat) {
            self.join(Self::atom(Base::Int))
        } else {
            self
        }
    }

    /// Keep only maximal tags when publishing a type. Specialization
    /// still needs the raw mask to decide between direct and dynamic calls.
    pub fn canonical(self) -> Self {
        let drop = if self.contains(Base::Float) {
            Self::atom(Base::Rat).join(Self::atom(Base::Int))
        } else if self.contains(Base::Rat) {
            Self::atom(Base::Int)
        } else {
            Self::NEVER
        };
        Self(self.0 & !drop.0)
    }

    pub fn is_subtype_of(self, other: Self) -> bool {
        self.subset(other.downward())
    }

    pub fn lub(self, other: Self) -> Self {
        self.join(other).canonical()
    }

    pub fn meet(self, other: Self) -> Self {
        self.downward().intersect(other.downward()).canonical()
    }

    pub(super) fn without(self, a: Base) -> Self {
        Self(self.0 & !Self::atom(a).0)
    }

    pub(super) fn unique(self) -> Option<usize> {
        self.0
            .is_power_of_two()
            .then(|| self.0.trailing_zeros() as usize)
    }
    pub(super) fn subset(self, upper: Self) -> bool {
        self.0 & !upper.0 == 0
    }
    fn intersect(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }
}

impl fmt::Display for Union {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if *self == Self::NEVER {
            return f.write_str("never");
        }
        let mut sep = "";
        for a in ATOMS {
            if self.canonical().contains(a) {
                f.write_str(sep)?;
                f.write_str(a.name())?;
                sep = " | ";
            }
        }
        Ok(())
    }
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct Signature {
    pub upper: Union,
    pub lower: Union,
    pub forwards: bool,
}

impl Signature {
    pub fn apply(self, input: Union) -> Option<Union> {
        input.subset(self.upper).then(|| {
            if self.forwards {
                self.lower.join(input)
            } else {
                self.lower
            }
        })
    }
}

#[derive(Debug)]
pub(super) enum Profile {
    Bottom(Signature),
    Scalar(Signature),
    Named(usize, Box<[Signature]>),
}

impl Profile {
    pub fn scalar(&self) -> Option<Signature> {
        match self {
            Self::Scalar(s) | Self::Bottom(s) => Some(*s),
            Self::Named(..) => None,
        }
    }

    pub fn columns(&self) -> &[Signature] {
        match self {
            Self::Scalar(s) | Self::Bottom(s) => std::slice::from_ref(s),
            Self::Named(_, columns) => columns,
        }
    }
}

pub(super) struct Function {
    pub range: Range<usize>,
    pub result: Place,
    pub calls: Vec<Call>,
}

pub(super) struct Call {
    pub target: usize,
    pub arg: usize,
    pub out: usize,
}

struct Row {
    lower: Union,
    upper: Union,
    successors: Vec<usize>,
    predecessors: Vec<usize>,
    stamp: Option<usize>,
}

#[derive(Default)]
pub(super) struct System(Vec<Row>);

impl System {
    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn fresh(&mut self, lower: Union) -> usize {
        let index = self.len();
        self.0.push(Row {
            lower,
            upper: Union::ALL,
            successors: Vec::new(),
            predecessors: Vec::new(),
            stamp: None,
        });
        index
    }

    pub fn edge(&mut self, from: usize, to: usize) {
        self.0[from].successors.push(to);
        self.0[to].predecessors.push(from);
    }

    pub fn seed(&mut self, i: usize, lower: Union) {
        self.0[i].lower = self.0[i].lower.join(lower);
    }

    pub fn require(&mut self, i: usize, upper: Union) {
        self.0[i].upper = self.0[i].upper.intersect(upper);
    }

    pub(super) fn solve(
        mut self,
        functions: &[Function],
        mut roles: Option<super::demands::Plan>,
        pending: &[Vec<Precision>],
        code: &mut [(Vec<super::Instruction>, usize)],
        links: &super::Links,
    ) -> Result<Vec<Profile>, Diagnostic> {
        let mut edges: Vec<Vec<_>> = functions
            .iter()
            .map(|f| f.calls.iter().map(|c| c.target).collect())
            .collect();
        // WeakCalls.models and Ports.generated. Both endpoints need the
        // same SCC, even for directed transfers: propagating a lower bound
        // forward can send a requirement back to the source. Only equal
        // weak positions also propagate the lower bound in reverse.
        for (&(i, j), equal) in links
            .equal
            .iter()
            .map(|e| (e, true))
            .chain(links.flow.iter().map(|e| (e, false)))
        {
            let output = |function: usize| {
                functions[function]
                    .result
                    .input()
                    .map_err(|error| Diagnostic { function, error })
            };
            let a = output(i)?;
            let b = output(j)?;
            self.edge(a, b);
            if equal {
                self.edge(b, a);
            }
            edges[i].push(j);
            edges[j].push(i);
        }
        let parts = graph::partition(&edges, std::iter::empty());
        let mut saved: Vec<Option<Profile>> = (0..functions.len()).map(|_| None).collect();
        let mut work = Vec::new();
        let mut ranks = Vec::new();
        for (id, members) in parts.members.iter().enumerate() {
            for &i in members {
                for &Call { target, arg, out } in &functions[i].calls {
                    if parts.index[target] == id {
                        self.edge(arg, functions[target].range.start);
                        let result = functions[target].result;
                        for j in 0..result.shape.width() {
                            self.edge(result.first + j, out + j);
                        }
                    } else {
                        let callee = saved[target].as_ref().expect("dependency first");
                        self.require(arg, callee.columns()[0].upper);
                        for (j, col) in callee.columns().iter().enumerate() {
                            self.seed(out + j, col.lower);
                            if col.forwards {
                                self.edge(arg, out + j);
                            }
                        }
                    }
                }
            }
            // Each member's cells occupy a disjoint range. No edge crosses
            // the component after projecting the imported signatures.
            let first = self.len();
            if let Some(plan) = &mut roles {
                plan.attach(members, functions, &mut self)?;
            }
            let extra = first..self.len();
            let cells = || {
                members
                    .iter()
                    .flat_map(|&i| functions[i].range.clone())
                    .chain(extra.clone())
            };
            if members
                .iter()
                .any(|&i| pending.get(i).is_some_and(|ops| !ops.is_empty()))
            {
                self.resolve_precision(cells(), members, pending, code, &mut ranks, &mut work);
            }
            for atom in ATOMS {
                self.propagate(cells(), atom, &mut work);
            }
            if extra
                .clone()
                .any(|x| !self.0[x].lower.subset(self.0[x].upper))
            {
                return Err(Diagnostic {
                    function: members[0],
                    error: Error::Inconsistent,
                });
            }
            for &i in members {
                let f = &functions[i];
                if f.range
                    .clone()
                    .any(|x| !self.0[x].lower.subset(self.0[x].upper))
                {
                    return Err(Diagnostic {
                        function: i,
                        error: Error::Inconsistent,
                    });
                }
                let input = f.range.start;
                let first = f.result.first;
                let outputs = first..first + f.result.shape.width();
                self.mark(input, outputs.clone(), &mut work);
                let project = |j: usize| Signature {
                    lower: self.0[j].lower,
                    upper: self.0[input].upper,
                    forwards: self.0[j].stamp == Some(input),
                };
                saved[i] = Some(match f.result.shape {
                    Shape::Named { owner, .. } => {
                        Profile::Named(owner, outputs.map(project).collect())
                    }
                    Shape::Scalar => Profile::Scalar(project(first)),
                    Shape::Bottom => Profile::Bottom(project(first)),
                });
            }
        }
        Ok(saved
            .into_iter()
            .map(|x| x.expect("all functions visited"))
            .collect())
    }

    fn propagate(
        &mut self,
        cells: impl Iterator<Item = usize> + Clone,
        a: Base,
        work: &mut Vec<usize>,
    ) {
        let mask = Union::atom(a);
        work.extend(cells.clone().filter(|&i| self.0[i].lower.contains(a)));
        while let Some(i) = work.pop() {
            for n in 0..self.0[i].successors.len() {
                let j = self.0[i].successors[n];
                let r = &mut self.0[j];
                if !r.lower.contains(a) {
                    r.lower = r.lower.join(mask);
                    work.push(j);
                }
            }
        }
        work.extend(cells.filter(|&i| !self.0[i].upper.contains(a)));
        while let Some(i) = work.pop() {
            for n in 0..self.0[i].predecessors.len() {
                let j = self.0[i].predecessors[n];
                let r = &mut self.0[j];
                if r.upper.contains(a) {
                    r.upper.0 &= !mask.0;
                    work.push(j);
                }
            }
        }
    }

    fn mark(&mut self, input: usize, outputs: Range<usize>, work: &mut Vec<usize>) {
        // Visit once per input, stopping as soon as every result port
        // is known to forward. A scalar still stops on the first hit.
        let mut left = outputs.len();
        work.push(input);
        while let Some(i) = work.pop() {
            if self.0[i].stamp.replace(input) == Some(input) {
                continue;
            }
            if outputs.contains(&i) {
                left -= 1;
                if left == 0 {
                    work.clear();
                    break;
                }
            }
            work.extend_from_slice(&self.0[i].successors);
        }
    }
}
