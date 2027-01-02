//! An unprofitable register transfer can still be a profitable expansion
//! to skip. Snapshot the validated private region before any later layout
//! rewrites. Every replay appends the same cells and control in order.
use super::*;

pub(super) const LIMIT: usize = u32::BITS as usize;

pub(super) struct Template {
    flows: u32,
    pc: usize,
    steps: Box<[Step]>,
    cells: Box<[Expr]>,
}

impl Template {
    pub(super) fn new(
        pc: usize,
        steps: &[Step],
        cells: &[Expr],
        flows: impl Iterator<Item = Option<(usize, usize)>>,
    ) -> Option<Self> {
        if steps.len() > LIMIT {
            return None;
        }
        // A join also contributes a directed constraint. Ordinary copies
        // need no such edge. Match the original edge sequence against the
        // validated local writes, including repeated writes to one slot.
        let mut writes = steps.iter().enumerate();
        let mut mask = 0u32;
        for edge in flows {
            let (a, b) = edge?;
            let (i, _) = writes
                .find(|(_, s)| matches!(s, Step::Set { from, to } if (*from, *to) == (a, b)))?;
            mask |= 1 << i;
        }
        Some(Self {
            flows: mask,
            pc,
            steps: steps.into(),
            cells: cells.into(),
        })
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
        for (i, mut step) in self.steps.iter().cloned().enumerate() {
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
                    if self.flows & (1 << i) != 0 {
                        d.exit_flow(*from, *to);
                    }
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

#[test]
fn inline_flow_mask_preserves_direction_order_and_multiplicity() {
    let steps = [
        Step::Set { from: 1, to: 2 },
        Step::Set { from: 2, to: 3 },
        Step::Set { from: 1, to: 2 },
    ];
    let mask = |edges: &[Option<(usize, usize)>]| {
        Template::new(0, &steps, &[], edges.iter().copied()).map(|t| t.flows)
    };
    let a = Some((1, 2));
    let b = Some((2, 3));
    assert_eq!(mask(&[a, a]), Some(0b101));
    assert_eq!(mask(&[b, a]), Some(0b110));
    assert_eq!(mask(&[b, a, b]), None);
    assert_eq!(mask(&[Some((2, 1))]), None);
    assert_eq!(mask(&[None]), None);
}

#[test]
fn inline_flow_mask_includes_the_last_allowed_step() {
    let mut steps = vec![Step::Eval(0); LIMIT - 1];
    steps.push(Step::Set { from: 1, to: 2 });
    let mask =
        |steps: &[Step]| Template::new(0, steps, &[], [Some((1, 2))].into_iter()).map(|t| t.flows);
    assert_eq!(mask(&steps), Some(1 << 31));
    steps.insert(0, Step::Eval(0));
    assert_eq!(mask(&steps), None);
}
