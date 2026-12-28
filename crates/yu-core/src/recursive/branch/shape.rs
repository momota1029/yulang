//! Find the head of every result before assigning interval centers.
//! Each slot can move from bottom to a concrete head once. A worklist
//! carries this information through forward references and cycles.
use super::{Diagnostic, Error, Expr, Function, cases::Plan};
use crate::recursive::graph::edges::{Edges, Lists};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub(super) enum Shape {
    #[default]
    Bottom,
    Scalar,
    Named {
        owner: usize,
        width: usize,
    },
}

impl Shape {
    pub fn declared(ty: super::Union) -> Self {
        if ty == super::Union::NEVER {
            Self::Bottom
        } else {
            Self::Scalar
        }
    }

    pub fn join(self, other: Self) -> Result<Self, Error> {
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => Ok(x),
            (a, b) if a == b => Ok(a),
            _ => Err(Error::Inconsistent),
        }
    }

    pub fn width(self) -> usize {
        match self {
            Self::Named { width, .. } => width,
            _ => 1,
        }
    }

    pub fn arms(heads: &[Self], plan: &Plan) -> Result<Self, Error> {
        plan.targets().try_fold(Self::Bottom, |acc, i| {
            acc.join(*heads.get(i).ok_or(Error::MissingTarget(i))?)
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Place {
    pub first: usize,
    pub shape: Shape,
}

impl Place {
    pub fn scalar(first: usize) -> Self {
        Self {
            first,
            shape: Shape::Scalar,
        }
    }

    pub fn input(self) -> Result<usize, Error> {
        self.shape.join(Shape::Scalar)?;
        Ok(self.first)
    }
}

pub(super) fn resolve(functions: &[Function]) -> Result<Vec<Shape>, Diagnostic> {
    resolve_scoped(functions, None, &super::Links::default())
}

pub(super) fn resolve_scoped(
    functions: &[Function],
    module: Option<super::Bindings<'_>>,
    links: &super::Links,
) -> Result<Vec<Shape>, Diagnostic> {
    let bindings = module.unwrap_or(super::Bindings::Table(&[]));
    let count = functions.len();
    // Reserve the frame space without exposing unbound locals to reads.
    let locals = functions.iter().map(|f| f.bindings.len()).sum();
    let mut flow = Flow::new(count, locals);
    for (i, f) in functions.iter().enumerate() {
        let report = |error| Diagnostic { function: i, error };
        // Only preceding bindings are visible. The suffix starting at
        // first is the local frame, with no separate array of indices.
        let first = flow.slots.len();
        for e in &f.bindings {
            flow.result(e, first, flow.slots.len(), bindings)
                .map_err(report)?;
            flow.slots.push(Slot::new(i));
        }
        flow.result(&f.body, first, i, bindings).map_err(report)?;
    }
    // UnionHeadEvidence.Problem.forced. A slot with a diverging
    // initializer may still receive a scalar through a module link.
    // Publish its head to every reader before emitting branch joins.
    for ((i, j), equal) in links.pairs() {
        flow.slots[count + i].users.push(&mut flow.lists, count + j);
        if equal {
            flow.slots[count + j].users.push(&mut flow.lists, count + i);
        }
    }
    let mut heads = flow.propagate(|| {})?;
    // The entry frame's slots already follow the public functions.
    // Keep their heads in exactly this order for the private entries.
    let private = if module.is_none() {
        0
    } else {
        functions[0].bindings.len()
    };
    heads.truncate(count + private);
    Ok(heads)
}

struct Slot {
    owner: usize,
    users: Edges,
}

impl Slot {
    fn new(owner: usize) -> Self {
        Self {
            owner,
            users: Edges::new(),
        }
    }
}

struct Flow {
    count: usize,
    slots: Vec<Slot>,
    lists: Lists,
    work: Vec<usize>,
    // Only nominal seeds need a payload. The position identifies the
    // seed even when several different heads target the same slot.
    named: Vec<(usize, Shape)>,
}

impl Flow {
    fn new(count: usize, locals: usize) -> Self {
        let mut slots = Vec::with_capacity(count + locals);
        slots.extend((0..count).map(Slot::new));
        Self {
            count,
            slots,
            lists: Lists::new(),
            work: Vec::new(),
            named: Vec::new(),
        }
    }

    fn seed(&mut self, out: usize, head: Shape) {
        debug_assert_ne!(head, Shape::Bottom);
        if head != Shape::Scalar {
            self.named.push((self.work.len(), head));
        }
        self.work.push(out);
    }

    fn target(&mut self, i: usize, out: usize) -> Result<(), Error> {
        if i >= self.count {
            return Err(Error::MissingTarget(i));
        }
        self.slots[i].users.push(&mut self.lists, out);
        Ok(())
    }

    fn result(
        &mut self,
        e: &Expr,
        first: usize,
        out: usize,
        bindings: super::Bindings<'_>,
    ) -> Result<(), Error> {
        match e {
            Expr::Read(0) => self.seed(out, Shape::Scalar),
            Expr::Read(n) => {
                let slot = self.slots[first..]
                    .get_mut(n - 1)
                    .ok_or(Error::Unbound(*n))?;
                slot.users.push(&mut self.lists, out);
            }
            Expr::Capture(pos) => {
                let slot = bindings.value(*pos)?;
                self.slots[self.count..]
                    .get_mut(slot)
                    .ok_or(Error::Unbound(*pos))?
                    .users
                    .push(&mut self.lists, out);
            }
            Expr::Call(i, _) => self.target(*i, out)?,
            Expr::Make(layout, ..) => self.seed(
                out,
                Shape::Named {
                    owner: layout.owner,
                    width: layout.width(),
                },
            ),
            Expr::Case(plan, _) => {
                for i in plan.targets() {
                    self.target(i, out)?;
                }
            }
            Expr::Branch(_, yes, no) => {
                self.result(yes, first, out, bindings)?;
                self.result(no, first, out, bindings)?;
            }
            Expr::Select(rows, fallback) => {
                for (_, body) in rows {
                    self.result(body, first, out, bindings)?;
                }
                self.result(fallback, first, out, bindings)?;
            }
            Expr::Abort(_) => {}
            // A bottom seed cannot refine a head. Sending it around
            // a cycle after a concrete seed would keep requeuing it.
            Expr::Ascribe(ty, _) if Shape::declared(*ty) == Shape::Bottom => {}
            Expr::Ascribe(..)
            | Expr::Literal(_)
            | Expr::Action(_)
            | Expr::Binary(..)
            | Expr::Numeric(..)
            | Expr::Index(..)
            | Expr::CapturedIndex(..)
            | Expr::Format(..)
            | Expr::Display(_) => self.seed(out, Shape::Scalar),
        }
        Ok(())
    }

    // Each initial job is popped at most once. The first successful
    // assignment to a slot adds exactly one job per outgoing edge.
    fn propagate(mut self, mut on_pop: impl FnMut()) -> Result<Vec<Shape>, Diagnostic> {
        let mut heads = vec![Shape::Bottom; self.slots.len()];
        // Each seed and all jobs it pushes carry the same head. Process
        // a run of scalar seeds down to the next nominal seed, or just
        // that nominal seed. The LIFO order still decides the first error.
        while !self.work.is_empty() {
            let (base, head) = match self.named.last() {
                None => (0, Shape::Scalar),
                Some(&(pos, _)) if pos + 1 < self.work.len() => (pos + 1, Shape::Scalar),
                Some(_) => self.named.pop().unwrap(),
            };
            while self.work.len() > base {
                let i = self.work.pop().unwrap();
                on_pop();
                if heads[i] == head {
                    continue;
                }
                let slot = &self.slots[i];
                heads[i] = heads[i].join(head).map_err(|error| Diagnostic {
                    function: slot.owner,
                    error,
                })?;
                self.work.extend_from_slice(slot.users.slice(&self.lists));
            }
        }
        Ok(heads)
    }
}

#[cfg(test)]
mod tests;
