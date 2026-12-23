//! Separate an ordered tuple fold into ordered scans when each update
//! uses only its own old field and values available from earlier scans.
//! The old and new columns of a field have the same row index. See
//! RegisterCalls.ordered_scans. A coupled recurrence stays scalar.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum Step {
    Column(Slot, Expr),
    Scan {
        field: Slot,
        out: Slot,
        input: Slot,
        op: Arithmetic,
        reverse: bool,
    },
}

impl Step {
    pub(super) fn run(
        self,
        code: &Kernel,
        grid: &Grid,
        columns: &mut [Column],
        acc: &mut State,
        offset: usize,
        len: usize,
    ) -> Option<()> {
        let (field, out, input, op, reverse) = match self {
            Self::Column(id, expr) => return compute(columns, code, grid, id, expr, offset, len),
            Self::Scan {
                field,
                out,
                input,
                op,
                reverse,
            } => (field, out, input, op, reverse),
        };
        let kind = code.nodes[field as usize].kind;
        let seed = &mut acc[field as usize];
        if field as usize + 1 == code.carried() {
            // No downstream field consumes this scan's history.
            *seed = reduce(kind, op, reverse, *seed, &columns[input as usize][..len])?;
            return Some(());
        }
        let (before, after) = columns.split_at_mut(out as usize);
        let after = &mut after[0][..len];
        if input != out {
            after.copy_from_slice(&before[input as usize][..len]);
        }
        let old = &mut before[field as usize][..len];
        if kind == Kind::Real {
            *seed = ordered::Real::History { old, data: after }.run(op, reverse, *seed)?;
            return Some(());
        }
        let mut a = *seed;
        for (old, value) in old.iter_mut().zip(after) {
            *old = a;
            let (x, y) = if reverse { (*value, a) } else { (a, *value) };
            a = apply(kind, op, x, y)?;
            *value = a;
        }
        *seed = a;
        Some(())
    }
}

pub(super) fn plan(code: &Kernel, steps: &mut Vec<Step>) -> Option<()> {
    steps.clear();
    // Only dependencies of the outputs are scheduled below. A
    // division using old state can fail even if its result is dead.
    // Independent divisions always run in the column workspace.
    if code.carried() < 2
        || code.nodes.iter().any(|n| {
            matches!(n.op, Expr::Check(..)) || n.uses.seed && matches!(n.op, Expr::DivideInt(..))
        })
    {
        return None;
    }
    let mut b = Builder {
        code,
        steps,
        ready: [false; 256],
    };
    for (i, &out) in code.outputs.iter().enumerate() {
        b.field(i as Slot, out)?;
    }
    Some(())
}

struct Builder<'a> {
    code: &'a Kernel,
    steps: &'a mut Vec<Step>,
    ready: [bool; 256],
}

// Separate the read of the old field from the rest of its update.
// Both the stream and column schedules consume the same decomposition.
#[derive(Clone, Copy)]
pub(super) enum Input {
    Direct(Slot),
    Select(Slot, Slot, Slot),
}

impl Kernel {
    pub(super) fn update(&self, field: Slot, out: Slot) -> Option<(Arithmetic, bool, Input)> {
        let expr = |id: Slot| self.nodes[id as usize].op;
        let split = |id| match expr(id) {
            Expr::Binary(op, a, b) if a == field && b != field => Some((op, false, b)),
            Expr::Binary(op, a, b) if b == field && a != field => Some((op, true, a)),
            _ => None,
        };
        if let Expr::Choose(test, yes, no) = expr(out) {
            let (op, rev, x) = split(yes)?;
            let (other, direction, y) = split(no)?;
            if op != other || rev != direction {
                return None;
            }
            // Both arms combine the old field with a value on the
            // same side. Select that value first, without reassociation.
            Some((op, rev, Input::Select(test, x, y)))
        } else {
            let (op, rev, x) = split(out)?;
            Some((op, rev, Input::Direct(x)))
        }
    }
}

impl Builder<'_> {
    fn field(&mut self, field: Slot, out: Slot) -> Option<()> {
        let (op, reverse, source) = self.code.update(field, out)?;
        let input = match source {
            Input::Direct(x) => {
                self.column(x)?;
                x
            }
            Input::Select(test, x, y) => {
                self.column(test)?;
                self.column(x)?;
                self.column(y)?;
                self.steps.push(Step::Column(out, Expr::Choose(test, x, y)));
                out
            }
        };
        self.steps.push(Step::Scan {
            field,
            out,
            input,
            op,
            reverse,
        });
        self.ready[field as usize] = true;
        self.ready[out as usize] = true;
        Some(())
    }

    // Each edge goes to an earlier numbered value. The ordinary
    // workspace has already evaluated all independent columns.
    fn column(&mut self, id: Slot) -> Option<()> {
        let n = self.code.nodes[id as usize];
        if !n.uses.seed || self.ready[id as usize] {
            return Some(());
        }
        if matches!(n.op, Expr::Seed(_)) {
            return None;
        }
        let mut valid = Some(());
        n.op.visit(|x| valid = valid.and_then(|_| self.column(x)));
        valid?;
        self.steps.push(Step::Column(id, n.op));
        self.ready[id as usize] = true;
        Some(())
    }
}
