//! §4.7, §5.5c, §10.24. Infer strict functions before specialization.
//! In an SCC all references use the same monomorphic ports. References
//! from later components open a fresh copy of the solved interface.
use super::{
    bindings::{Definition, Param},
    *,
};
use crate::recursive::graph::partition;
use graph::{Graph, Id};

mod display;
mod graph;
mod shape;
mod signed;
mod source;
pub use signed::Activation;
pub(super) use source::{Arm, Clause, Handler};

const TREE_LIMIT: usize = 4096;

#[derive(Debug)]
pub struct Scheme {
    ty: Ty,
}

#[derive(Debug)]
enum Ty {
    Input(Id, Option<Bound>),
    Output(Vec<Id>, Bound),
    Arrow(Box<Ty>, Vec<Atom>, Box<Ty>),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Atom {
    Tail(Id),
    Op(Operation),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Operation {
    pub parent: u64,
    pub op: u64,
    pub name: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Bound(Union, bool);

impl Default for Bound {
    fn default() -> Self {
        Self(Union::NEVER, false)
    }
}

impl Bound {
    pub const UNIT: Self = Self(Union::NEVER, true);
    pub fn scalar(b: Base) -> Self {
        Self(Union::atom(b), false)
    }
    fn join(self, b: Self) -> Self {
        Self(self.0.lub(b.0), self.1 || b.1)
    }
    fn meet(self, b: Self) -> Self {
        Self(self.0.meet(b.0), self.1 && b.1)
    }
}

impl Scheme {
    fn instantiate(&self, g: &mut Graph) -> Id {
        Instance::default().open(g, &self.ty, true)
    }
}

#[derive(Default)]
struct Instance {
    values: HashMap<Id, Id>,
    tails: HashMap<Id, Id>,
}

impl Instance {
    fn open(&mut self, g: &mut Graph, ty: &Ty, pos: bool) -> Id {
        match ty {
            Ty::Input(i, upper) => {
                let id = *self.values.entry(*i).or_insert_with(|| g.port());
                if let Some(b) = upper {
                    g.require(id, *b);
                }
                id
            }
            Ty::Output(inputs, lower) => {
                let id = g.literal(*lower);
                for i in inputs {
                    let from = *self.values.entry(*i).or_insert_with(|| g.port());
                    g.flow(from, id);
                }
                id
            }
            Ty::Arrow(dom, row, cod) => {
                let input = self.open(g, dom, !pos);
                let output = self.open(g, cod, pos);
                let latent = g.row();
                for atom in row {
                    match atom {
                        Atom::Op(op) => g.emit(op.clone(), latent),
                        Atom::Tail(i) => {
                            let r = *self.tails.entry(*i).or_insert_with(|| g.row());
                            if pos {
                                g.include(r, latent);
                            } else {
                                g.include(latent, r);
                            }
                        }
                    }
                }
                g.arrow(input, output, latent)
            }
        }
    }
}

impl Driver<'_> {
    pub(super) fn infer_rows(&self, group: &mut Vec<Rc<Definition>>) -> Check<()> {
        if group.is_empty() {
            return Ok(());
        }
        let ids: HashMap<_, _> = group
            .iter()
            .enumerate()
            .map(|(i, f)| (Rc::as_ptr(f), i))
            .collect();
        let edges: Vec<Vec<usize>> = group
            .iter()
            .map(|f| {
                f.references
                    .iter()
                    .filter_map(|token| {
                        let Data::Function(target) = self.globals.get(token.text())? else {
                            return None;
                        };
                        ids.get(&Rc::as_ptr(target)).copied()
                    })
                    .collect()
            })
            .collect();
        let mut schedule = Schedule {
            ids,
            edges,
            changed: false,
            frozen: HashMap::new(),
        };
        loop {
            schedule.changed = false;
            for component in partition(&schedule.edges, std::iter::empty()).members {
                if group[component[0]].inferred.get().is_some() {
                    continue;
                }
                let members: Vec<_> = component.iter().map(|&i| group[i].as_ref()).collect();
                if let Some(schemes) = source::component(self, &members, &mut schedule) {
                    for (f, s) in members.iter().zip(schemes?) {
                        let _ = f.inferred.set(Arc::new(s));
                    }
                }
            }
            if !schedule.changed {
                break;
            }
        }
        group.clear();
        Ok(())
    }
}

// Only an unresolved component can gain an edge. Reading an unsolved
// target always suspends the caller, so a published component cannot
// depend on any suspended definition. Each retry adds a new edge.
struct Schedule {
    ids: HashMap<*const Definition, usize>,
    edges: Vec<Vec<usize>>,
    changed: bool,
    frozen: HashMap<u32, Handler>,
}

impl Schedule {
    fn defer(&mut self, owner: usize, target: *const Definition) {
        if let Some(&to) = self.ids.get(&target)
            && !self.edges[owner].contains(&to)
        {
            self.edges[owner].push(to);
            self.changed = true;
        }
    }
}
