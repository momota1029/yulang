//! An unprofitable register transfer can still be a profitable expansion
//! to skip. Snapshot the validated private region before any later layout
//! rewrites. Every replay appends the same cells and control in order.
use super::*;

pub(super) struct Template {
    pc: usize,
    steps: Box<[Step]>,
    cells: Box<[Expr]>,
}

impl Template {
    pub(super) fn new(pc: usize, steps: &[Step], cells: &[Expr]) -> Self {
        Self {
            pc,
            steps: steps.into(),
            cells: cells.into(),
        }
    }

    pub(super) fn emit(
        &self,
        d: &mut Driver<'_>,
        input: usize,
        sources: &[usize],
        output: &Tree<Output>,
    ) -> Data {
        #[cfg(test)]
        tests::INLINE.update(|k| k + 1);
        let first = input + sources.len();
        let start = d.cells.len();
        let slot = |i: usize| {
            if i < first {
                sources[i - input]
            } else {
                start + (i - first)
            }
        };
        let pc = d.steps.len();
        let target = |t: usize| pc + (t - self.pc);
        for mut expr in self.cells.iter().cloned() {
            relocate(&mut expr, &slot);
            d.cells.push(expr);
            d.publish.push(Event::Private);
        }
        d.steps.reserve(self.steps.len());
        for mut step in self.steps.iter().cloned() {
            match &mut step {
                Step::Eval(i) => *i = slot(*i),
                Step::Primitive(call) => {
                    let (args, _) = call.op.signature();
                    for arg in &mut call.args[..args.len()] {
                        *arg = slot(*arg);
                    }
                    call.result = slot(call.result);
                }
                Step::Set { to, from } => {
                    *to = slot(*to);
                    *from = slot(*from);
                }
                Step::Jump(to) => *to = target(*to),
                Step::Unless { test, target: to } => {
                    *test = slot(*test);
                    *to = target(*to);
                }
                _ => unreachable!("validated scalar control"),
            }
            d.steps.push(step);
        }
        output.relocate(&slot)
    }
}

// Only the operands admitted by closed_expr can occur here. Expr::Read
// is one-based, unlike primitive operands and control registers.
fn relocate(expr: &mut Expr, slot: &impl Fn(usize) -> usize) {
    match expr {
        Expr::Literal(_) => (),
        Expr::Read(i) => *i = slot(*i - 1) + 1,
        Expr::Binary(_, a, b) => {
            relocate(a, slot);
            relocate(b, slot);
        }
        Expr::Branch(c, a, b) => {
            relocate(c, slot);
            relocate(a, slot);
            relocate(b, slot);
        }
        Expr::Ascribe(_, a) | Expr::Display(a) | Expr::Abort(a) => relocate(a, slot),
        _ => unreachable!("validated scalar expression"),
    }
}
