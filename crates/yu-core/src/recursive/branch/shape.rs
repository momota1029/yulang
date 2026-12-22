//! Find the head of every result before assigning interval centers.
//! Each slot can move from bottom to a concrete head once. A worklist
//! carries this information through forward references and cycles.
use super::{Diagnostic, Error, Expr, Function, cases::Plan};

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
    module: Option<&[super::Binding]>,
    links: &super::Links,
) -> Result<Vec<Shape>, Diagnostic> {
    let bindings = module.unwrap_or_default();
    let count = functions.len();
    let mut flow = Flow {
        count,
        slots: (0..count).map(Slot::new).collect(),
        work: Vec::new(),
    };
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
        flow.slots[count + i].users.push(count + j);
        if equal {
            flow.slots[count + j].users.push(count + i);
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
    users: smallvec::SmallVec<[usize; 1]>,
}

impl Slot {
    fn new(owner: usize) -> Self {
        Self {
            owner,
            users: Default::default(),
        }
    }
}

struct Flow {
    count: usize,
    slots: Vec<Slot>,
    work: Vec<(usize, Shape)>,
}

impl Flow {
    fn target(&mut self, i: usize, out: usize) -> Result<(), Error> {
        if i >= self.count {
            return Err(Error::MissingTarget(i));
        }
        self.slots[i].users.push(out);
        Ok(())
    }

    fn result(
        &mut self,
        e: &Expr,
        first: usize,
        out: usize,
        bindings: &[super::Binding],
    ) -> Result<(), Error> {
        match e {
            Expr::Read(0) => self.work.push((out, Shape::Scalar)),
            Expr::Read(n) => {
                let slot = self.slots[first..]
                    .get_mut(n - 1)
                    .ok_or(Error::Unbound(*n))?;
                slot.users.push(out);
            }
            Expr::Capture(pos) => {
                let slot = super::Binding::value(bindings, *pos)?;
                self.slots[self.count..]
                    .get_mut(slot)
                    .ok_or(Error::Unbound(*pos))?
                    .users
                    .push(out);
            }
            Expr::Call(i, _) => self.target(*i, out)?,
            Expr::Make(layout, ..) => self.work.push((
                out,
                Shape::Named {
                    owner: layout.owner,
                    width: layout.width(),
                },
            )),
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
            | Expr::Index(..)
            | Expr::CapturedIndex(..)
            | Expr::Format(..)
            | Expr::Display(_) => self.work.push((out, Shape::Scalar)),
        }
        Ok(())
    }

    // Each initial job is popped at most once. The first successful
    // assignment to a slot adds exactly one job per outgoing edge.
    fn propagate(mut self, mut on_pop: impl FnMut()) -> Result<Vec<Shape>, Diagnostic> {
        let mut heads = vec![Shape::Bottom; self.slots.len()];
        while let Some((i, head)) = self.work.pop() {
            on_pop();
            if heads[i] == head {
                continue;
            }
            let slot = &self.slots[i];
            heads[i] = heads[i].join(head).map_err(|error| Diagnostic {
                function: slot.owner,
                error,
            })?;
            self.work.extend(slot.users.iter().map(|&j| (j, head)));
        }
        Ok(heads)
    }
}

#[cfg(test)]
mod tests;
