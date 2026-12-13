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

struct Flow {
    count: usize,
    uses: Vec<Vec<usize>>,
    work: Vec<(usize, Shape)>,
}

impl Flow {
    fn target(&mut self, i: usize, out: usize) -> Result<(), Error> {
        if i >= self.count {
            return Err(Error::MissingTarget(i));
        }
        self.uses[i].push(out);
        Ok(())
    }

    fn result(&mut self, e: &Expr, locals: &[usize], out: usize) -> Result<(), Error> {
        match e {
            Expr::Read(0) => self.work.push((out, Shape::Scalar)),
            Expr::Read(n) => {
                let i = *locals.get(n - 1).ok_or(Error::Unbound(*n))?;
                self.uses[i].push(out);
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
                self.result(yes, locals, out)?;
                self.result(no, locals, out)?;
            }
            Expr::Abort(_) => {}
            Expr::Literal(_) | Expr::Action(_) | Expr::Binary(..) | Expr::Display(_) => {
                self.work.push((out, Shape::Scalar))
            }
        }
        Ok(())
    }
}

pub(super) fn resolve(functions: &[Function]) -> Result<Vec<Shape>, Diagnostic> {
    let count = functions.len();
    let mut flow = Flow {
        count,
        uses: vec![vec![]; count],
        work: vec![],
    };
    let mut owner: Vec<_> = (0..count).collect();
    let mut locals = Vec::new();
    for (i, f) in functions.iter().enumerate() {
        let report = |error| Diagnostic { function: i, error };
        locals.clear();
        for e in &f.bindings {
            let slot = flow.uses.len();
            flow.uses.push(Vec::new());
            owner.push(i);
            flow.result(e, &locals, slot).map_err(report)?;
            locals.push(slot);
        }
        flow.result(&f.body, &locals, i).map_err(report)?;
    }
    let mut heads = vec![Shape::Bottom; owner.len()];
    while let Some((i, head)) = flow.work.pop() {
        if heads[i] == head {
            continue;
        }
        heads[i] = heads[i].join(head).map_err(|error| Diagnostic {
            function: owner[i],
            error,
        })?;
        flow.work.extend(flow.uses[i].iter().map(|&j| (j, head)));
    }
    heads.truncate(count);
    Ok(heads)
}
