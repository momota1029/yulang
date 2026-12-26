//! IndexedUpdate.replace_eq and ColumnSum.replace_eq describe one
//! successful indexed write. Each output has its own copy of the old
//! list. No other expression can read it, so repeated indices see
//! exactly the earlier updates to that position, in row order.
//! FilteredColumns.pair_eq applies with an always-true predicate and
//! each entire list as state. FilteredColumns.resume_eq leaves the final
//! row to the original loop. The Rust recognizer itself is not verified.
use super::*;
use lists::{List, Op as L, sum::Column};
use project::Projection;
use row::{Binary, Element};

#[derive(Clone)]
pub(super) struct Plan {
    indices: usize,
    inputs: Box<[usize]>,
    outputs: Box<[(usize, Projection)]>,
}

impl Check<'_> {
    // The state snapshots and their indexed reads precede every
    // expression. A second copy of the same key addresses every write.
    pub(super) fn scatter(
        &self,
        steps: &[Step],
        key: usize,
        indices: usize,
        index: usize,
        bound: Bound,
        next: usize,
    ) -> Option<Plan> {
        let width = steps
            .iter()
            .take_while(|s| matches!(s, Step::List(op) if matches!(op.op, L::Alias(_))))
            .count();
        if width == 0
            || !(self.private)(key)
            || !self.typed(indices, Base::Int)
            || !self.typed(key, Base::Int)
        {
            return None;
        }
        let (body, writes) = steps.split_at(steps.len().checked_sub(width)?);
        let mut last = key;
        for step in body {
            let id = match step {
                Step::List(op)
                    if op.cast.is_none()
                        && (matches!(op.op, L::Alias(_)) || (self.private)(op.to)) =>
                {
                    op.to
                }
                Step::Eval(i) if (self.private)(*i) => *i,
                _ => return None,
            };
            if id <= last || id >= next {
                return None;
            }
            last = id;
        }
        let (snapshots, body) = body.split_at_checked(width)?;
        let copy = |i| {
            self.typed(i, Base::Int)
                && matches!(self.code(i), Some([I::Capture(k), I::Return]) if *k == key)
        };
        let [Step::Eval(read_key), body @ .., Step::Eval(write_key)] = body else {
            return None;
        };
        if !copy(*read_key) || !copy(*write_key) {
            return None;
        }
        let (reads, mut terms) = body.split_at_checked(width)?;
        let mut states = Vec::with_capacity(width);
        for snapshot in snapshots {
            let Step::List(op) = snapshot else {
                return None;
            };
            let L::Alias(src) = op.op else { return None };
            if src >= index
                || src == indices
                || bound.depends_on(src)
                || states.last().is_some_and(|&old| src <= old)
            {
                return None;
            }
            states.push(src);
        }
        let mut columns = Vec::new();
        let mut outputs = Vec::with_capacity(width);
        for i in 0..width {
            let (Step::List(alias), Step::List(read), Step::List(write)) =
                (&snapshots[i], &reads[i], &writes[i])
            else {
                return None;
            };
            let L::Replace {
                source,
                index: k,
                item,
            } = write.op
            else {
                return None;
            };
            if source != states[i]
                || write.to != source
                || write.cast.is_some()
                || k != *write_key
                || !matches!(read.op, L::Read(xs,k) if xs == alias.to && k == *read_key)
            {
                return None;
            }
            // Each input is a frozen column indexed by the loop counter.
            // Resolve even unused reads so a short input still fails.
            while let [Step::List(op), rest @ ..] = terms {
                let L::Read(xs, k) = op.op else { return None };
                if k != index || xs >= index || states.binary_search(&xs).is_ok() {
                    return None;
                }
                columns.push((op.to, xs));
                terms = rest;
            }
            let n = terms
                .iter()
                .position(|s| matches!(s, Step::Eval(dst) if *dst == item))?;
            let (temps, rest) = terms.split_at(n);
            terms = &rest[1..];
            let [I::Capture(old), term @ .., I::Op(op), I::Return] = self.code(item)? else {
                return None;
            };
            let base = addition(*op)?;
            if *old != read.to
                || ![source, alias.to, read.to, item]
                    .into_iter()
                    .all(|id| self.typed(id, base))
            {
                return None;
            }
            let column = |slot| {
                let j = columns.binary_search_by_key(&slot, |&(to, _)| to).ok()?;
                (self.typed(slot, base) && self.typed(columns[j].1, base)).then_some(j)
            };
            // RowExpression.emit_eq and run_eq. Every intermediate
            // Eval must be consumed by this term, in evaluation order.
            let expr = match base {
                Base::Int => Projection::Int(row::Expr::lower(self, temps, term, column)?),
                Base::Float => Projection::Float(row::Expr::lower(self, temps, term, column)?),
                _ => return None,
            };
            outputs.push((source, expr));
        }
        terms.is_empty().then(|| Plan {
            indices,
            inputs: columns.iter().map(|&(_, i)| i).collect(),
            outputs: outputs.into(),
        })
    }
}

impl Plan {
    pub(super) fn run(&self, cells: &[Slot], end: usize) -> Option<Vec<(usize, List)>> {
        // Don't force a lazy selection just to try this optimization.
        let list = |i: usize| match cells.get(i)? {
            Slot::List(xs) if xs.selected().is_none() => Some(xs),
            _ => None,
        };
        let Column::Int(keys) = list(self.indices)?.column(end)? else {
            return None;
        };
        let inputs = self
            .inputs
            .iter()
            .map(|&i| list(i)?.column(end))
            .collect::<Option<Vec<_>>>()?;
        let mut buffers = Vec::with_capacity(self.outputs.len());
        for (slot, expr) in &self.outputs {
            let old = list(*slot)?;
            // Avoid flattening a sparse destination much larger than the scan.
            if old.len() > end.checked_add(1)? || old.len() == 0 {
                return None;
            }
            buffers.push(match expr {
                Projection::Int(expr) => Buffer::Int(copy(old)?, Term::bind(expr, &inputs)?),
                Projection::Float(expr) => Buffer::Float(copy(old)?, Term::bind(expr, &inputs)?),
            });
        }
        // Keep all writes private until every checked expression succeeds.
        // On a miss the VM runs the original loop from its unchanged head.
        for (i, &key) in keys[..end].iter().enumerate() {
            let key = usize::try_from(key).ok()?;
            for buf in &mut buffers {
                match buf {
                    Buffer::Int(xs, term) => {
                        let dst = xs.get_mut(key)?;
                        *dst = i64::apply(Binary::Add, *dst, term.eval(i, &inputs)?)?;
                    }
                    Buffer::Float(xs, term) => {
                        let dst = xs.get_mut(key)?;
                        *dst = f64::apply(Binary::Add, *dst, term.eval(i, &inputs)?)?;
                    }
                }
            }
        }
        #[cfg(test)]
        RUNS.set(RUNS.get() + 1);
        Some(
            self.outputs
                .iter()
                .zip(buffers)
                .map(|((slot, _), buf)| {
                    (
                        *slot,
                        match buf {
                            Buffer::Int(xs, _) => List::ints(xs),
                            Buffer::Float(xs, _) => List::floats(xs),
                        },
                    )
                })
                .collect(),
        )
    }
}

enum Buffer<'a> {
    Int(Vec<i64>, Term<'a, i64>),
    Float(Vec<f64>, Term<'a, f64>),
}

// Unroll RowExpression.run for complete one-load and two-load product
// expressions. Bind the typed slices once, after column(end) has checked
// every input length. The outer addition stays a separate operation.
enum Term<'a, T> {
    Literal(T),
    Load(&'a [T]),
    Product(&'a [T], &'a [T]),
    General(row::Bound<'a, T>),
}

impl<'a, T: Element> Term<'a, T> {
    fn bind(expr: &'a row::Expr<T>, inputs: &[Column<'a>]) -> Option<Self> {
        use row::Instruction::{Apply, Literal, Load};
        let column = |i: usize| T::column(*inputs.get(i)?);
        Some(match expr.code.as_ref() {
            [Literal(x)] => Self::Literal(*x),
            [Load(i)] => Self::Load(column(*i)?),
            [Load(i), Load(j), Apply(Binary::Mul)] => Self::Product(column(*i)?, column(*j)?),
            _ => Self::General(expr.bind(inputs)?),
        })
    }

    fn eval(&mut self, i: usize, inputs: &[Column<'_>]) -> Option<T> {
        match self {
            Self::Literal(x) => Some(*x),
            Self::Load(xs) => Some(xs[i]),
            Self::Product(xs, ys) => T::apply(Binary::Mul, xs[i], ys[i]),
            Self::General(term) => term.eval(i, inputs),
        }
    }
}

fn copy<T: Element>(xs: &List) -> Option<Vec<T>> {
    if let Some(column) = xs.column(0) {
        return Some(T::column(column)?.to_vec());
    }
    // A map of tuples can initialize a column by appending singletons.
    xs.slice().iter().map(T::literal).collect()
}

#[cfg(test)]
thread_local! {
    static RUNS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
impl Step {
    pub(crate) fn test_scatter_runs<T>(run: impl FnOnce() -> T) -> (T, usize) {
        let before = RUNS.get();
        let result = run();
        (result, RUNS.get() - before)
    }
}
