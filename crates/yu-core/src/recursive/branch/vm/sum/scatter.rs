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
                widen: None,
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
        // Independent destinations never read one another. Scan each
        // in row order so the choice of type and term is outside the loop.
        // If any scan fails, discard all private outputs and replay the
        // original VM in its original interleaved diagnostic order.
        let mut outputs = Vec::with_capacity(self.outputs.len());
        for (slot, expr) in &self.outputs {
            let old = list(*slot)?;
            // Avoid flattening a sparse destination much larger than the scan.
            if old.len() > end.checked_add(1)? || old.len() == 0 {
                return None;
            }
            let output = match expr {
                Projection::Int(expr) => List::ints(accumulate(old, &keys[..end], &inputs, expr)?),
                Projection::Float(expr) => {
                    List::floats(accumulate(old, &keys[..end], &inputs, expr)?)
                }
            };
            outputs.push((*slot, output));
        }
        #[cfg(test)]
        RUNS.set(RUNS.get() + 1);
        Some(outputs)
    }
}

// column(end) established the lengths of all inputs, including unused
// reads. The product and the sum each retain their own rounding point.
fn accumulate<T: Element>(
    old: &List,
    keys: &[i64],
    inputs: &[Column<'_>],
    expr: &row::Expr<T>,
) -> Option<Vec<T>> {
    use row::Instruction::{Apply, Literal, Load};
    let column = |i: usize| T::column(*inputs.get(i)?);
    let mut totals = copy(old)?;
    match expr.code.as_ref() {
        [Literal(x)] => add(&mut totals, keys, |_| Some(*x))?,
        [Load(i)] => {
            let xs = column(*i)?;
            add(&mut totals, keys, |j| Some(xs[j]))?;
        }
        [Load(i), Load(j), Apply(Binary::Mul)] => {
            let (xs, ys) = (column(*i)?, column(*j)?);
            add(&mut totals, keys, |k| T::apply(Binary::Mul, xs[k], ys[k]))?;
        }
        _ => {
            let mut term = expr.bind(inputs)?;
            add(&mut totals, keys, |i| term.eval(i, inputs))?;
        }
    }
    Some(totals)
}

#[inline]
fn add<T: Element>(
    totals: &mut [T],
    keys: &[i64],
    mut term: impl FnMut(usize) -> Option<T>,
) -> Option<()> {
    for (i, &key) in keys.iter().enumerate() {
        let dst = totals.get_mut(usize::try_from(key).ok()?)?;
        *dst = T::apply(Binary::Add, *dst, term(i)?)?;
    }
    Some(())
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
