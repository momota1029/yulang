use super::{
    Base, Diagnostic, Error,
    shape::{Place, Shape},
};
use crate::{inference::propagate, recursive::graph};
use std::{fmt, ops::Range};

#[cfg(test)]
mod tests;

mod forward;
mod precision;
mod upper;
pub(super) use precision::Precision;

/// A closed union of runtime atoms. An unsolved center instead has
/// both a lower and an upper bound, and may depend on other centers.
#[derive(Debug, Copy, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize, Hash)]
pub struct Union(u8);

const ATOMS: [Base; 5] = [Base::Int, Base::Str, Base::Bool, Base::Rat, Base::Float];

impl Union {
    pub const NEVER: Self = Self(0);
    pub const ALL: Self = Self((1 << ATOMS.len()) - 1);

    // The private entry table is indexed by the raw set of result tags.
    // Downward closure and canonicalization would conflate distinct images.
    pub(super) const fn mask_index(self) -> usize {
        self.0 as usize
    }

    pub(super) const fn from_mask_index(i: usize) -> Self {
        assert!(i <= Self::ALL.mask_index());
        Self(i as u8)
    }

    pub const fn atom(a: Base) -> Self {
        Self(1 << a as u8)
    }
    pub fn contains(self, a: Base) -> bool {
        self.0 & Self::atom(a).0 != 0
    }

    #[cfg(feature = "syntax")]
    pub(crate) fn sole_atom(self) -> Option<Base> {
        ATOMS.into_iter().find(|&b| self == Self::atom(b))
    }

    #[cfg(feature = "syntax")]
    pub(crate) fn atoms(self) -> impl Iterator<Item = Base> {
        ATOMS.into_iter().filter(move |&b| self.contains(b))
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

    #[cfg(feature = "syntax")]
    pub(crate) fn has_alternatives(self) -> bool {
        self.canonical().0.count_ones() > 1
    }

    pub fn lub(self, other: Self) -> Self {
        self.join(other).canonical()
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
    // A private closed initializer has no input or output graph cells.
    pub fixed: Option<Union>,
    pub range: Range<usize>,
    pub result: Place,
    pub calls: Vec<Call>,
}

pub(super) struct Call {
    pub target: usize,
    pub arg: usize,
    pub out: usize,
}

use crate::recursive::graph::edges::{Edges, Lists};

struct Row {
    lower: Union,
    upper: Union,
    successors: Edges,
    predecessors: Edges,
    // Input stamp during independent walks, then a dense component id.
    mark: usize,
}

#[derive(Default)]
pub(super) struct System {
    rows: Vec<Row>,
    lists: Lists,
}

impl System {
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn fresh(&mut self, lower: Union) -> usize {
        let index = self.len();
        self.rows.push(Row {
            lower,
            upper: Union::ALL,
            successors: Edges::new(),
            predecessors: Edges::new(),
            mark: usize::MAX,
        });
        index
    }

    pub fn edge(&mut self, from: usize, to: usize) {
        self.transfer(from, to);
        self.rows[to].predecessors.push(&mut self.lists, from);
    }

    // No public input bound to infer for independent initializers.
    pub fn transfer(&mut self, from: usize, to: usize) {
        self.rows[from].successors.push(&mut self.lists, to);
    }

    pub fn seed(&mut self, i: usize, lower: Union) {
        self.rows[i].lower = self.rows[i].lower.join(lower);
    }

    pub fn require(&mut self, i: usize, upper: Union) {
        self.rows[i].upper = self.rows[i].upper.intersect(upper);
    }

    fn connect_links(
        &mut self,
        functions: &[Function],
        links: &super::Links,
        mut same_component: impl FnMut(usize, usize),
    ) -> Result<(), Diagnostic> {
        // WeakCalls.models and Ports.generated. Both endpoints need the
        // same SCC, even for directed transfers: propagating a lower bound
        // forward can send a requirement back to the source. Only equal
        // weak positions also propagate the lower bound in reverse.
        for ((i, j), equal) in links.pairs() {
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
            same_component(i, j);
        }
        Ok(())
    }

    fn propagate_lower(&mut self, cells: impl Iterator<Item = usize>, work: &mut Vec<usize>) {
        work.extend(cells.filter(|&i| self.rows[i].lower != Union::NEVER));
        propagate(
            self,
            work,
            |graph, i| graph.rows[i].successors.slice(&graph.lists),
            |graph, i| &mut graph.rows[i].lower,
            Union::join,
        );
    }

    // ClosedInitializers.compose_least and import_upper. All dependencies
    // are transfers, including module links. A final check of each lower
    // bound against its local demands suffices without reverse edges.
    pub(super) fn solve_module(
        &mut self,
        pending: &[(usize, Precision)],
        code: &mut [Vec<super::Instruction>],
    ) -> Result<(), Diagnostic> {
        let mut work = Vec::new();
        if !pending.is_empty() {
            self.resolve_precision(
                0..self.len(),
                pending.iter().map(|(i, op)| (*i, op)),
                |i, pc, op| code[i][pc] = super::Instruction::Op(op),
                &mut Vec::new(),
                &mut work,
            );
        }
        self.propagate_lower(0..self.len(), &mut work);
        if self.rows.iter().any(|r| !r.lower.subset(r.upper)) {
            return Err(Diagnostic {
                function: 0,
                error: Error::Inconsistent,
            });
        }
        Ok(())
    }

    pub(super) fn lower(&self, i: usize) -> Union {
        self.rows[i].lower
    }

    pub(super) fn solve(
        mut self,
        functions: &[Function],
        mut roles: Option<super::demands::Plan>,
        pending: &[Vec<Precision>],
        code: &mut [(Vec<super::Instruction>, usize)],
        links: &super::Links,
    ) -> Result<Vec<Profile>, Diagnostic> {
        // Include erased calls and span summaries. Even a directed module
        // link schedules both ends together and must still be validated.
        let (schedule, index) = if links.pairs().next().is_none()
            && let Some(order) =
                graph::Schedule::ordered(functions, |f| f.calls.iter().map(|c| c.target))
        {
            (order, None)
        } else {
            let mut edges: Vec<Vec<_>> = functions
                .iter()
                .map(|f| f.calls.iter().map(|c| c.target).collect())
                .collect();
            self.connect_links(functions, links, |i, j| {
                edges[i].push(j);
                edges[j].push(i);
            })?;
            let parts = graph::partition(&edges, std::iter::empty());
            (
                graph::Schedule::Groups(parts.members.into()),
                Some(parts.index),
            )
        };
        let mut saved: Vec<Option<Profile>> = (0..functions.len()).map(|_| None).collect();
        let mut work = Vec::new();
        let mut ranks = Vec::new();
        for (id, group) in schedule.iter().enumerate() {
            let members = group.as_ref();
            // ClosedInitializers.masks. A fixed result may be imported by
            // a later span, but has no outgoing calls or module links.
            // Its dummy argument cannot influence the result.
            if let [i] = members
                && let Some(lower) = functions[*i].fixed
            {
                debug_assert!(functions[*i].calls.is_empty() && roles.is_none());
                saved[*i] = Some(Profile::Scalar(Signature {
                    lower,
                    upper: Union::ALL,
                    forwards: false,
                }));
                continue;
            }
            for &i in members {
                for &Call { target, arg, out } in &functions[i].calls {
                    if index.as_ref().map_or(i == target, |ids| ids[target] == id) {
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
                self.resolve_precision(
                    cells(),
                    members
                        .iter()
                        .flat_map(|&i| pending.get(i).into_iter().flatten().map(move |s| (i, s))),
                    |i, pc, op| code[i].0[pc] = super::Instruction::Op(op),
                    &mut ranks,
                    &mut work,
                );
            }
            if let [i] = members
                && extra.is_empty()
                && let Some(profile) = self.isolated(*i, &functions[*i])?
            {
                saved[*i] = Some(profile);
                continue;
            }
            // Propagate complete masks. Preserve raw tags until code
            // selection, even if one tag subsumes another at publication.
            self.propagate_lower(cells(), &mut work);
            work.extend(cells().filter(|&i| self.rows[i].upper != Union::ALL));
            propagate(
                &mut self,
                &mut work,
                |graph, i| graph.rows[i].predecessors.slice(&graph.lists),
                |graph, i| &mut graph.rows[i].upper,
                Union::intersect,
            );
            self.project(members, functions, extra, &mut work, &mut saved)?;
        }
        Ok(saved
            .into_iter()
            .map(|x| x.expect("all functions visited"))
            .collect())
    }
}
