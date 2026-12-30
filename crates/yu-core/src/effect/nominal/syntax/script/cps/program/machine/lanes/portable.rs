//! A fixed-width column per operand. Only instructions that read a
//! loop-carried value have to run in the original scalar order.
use super::*;
mod binary;
mod choice;
pub(super) mod compact;
mod grid;
mod ordered;
mod packed;
mod scans;
pub(super) use binary::binary;
use binary::real_word;
pub(super) use grid::fill_grid;
pub(super) use packed::{append, check, facing, fields, first, map};

pub(super) const WIDTH: usize = 128;
type Column = [i64; WIDTH];

// Row i of a truth table gives variable k the value of bit k of i.
const VARIABLES: [u8; 3] = [0xaa, 0xcc, 0xf0];

#[derive(Default)]
pub(super) struct Workspace {
    columns: Vec<Column>,
    state: Vec<(Slot, Expr)>,
    inputs: Vec<Slot>,
    work: Vec<(Slot, Expr)>,
    scans: Vec<scans::Step>,
}

#[derive(Clone, Copy)]
pub(super) struct RowEnd {
    pub seed: i64,
    pub op: Arithmetic,
    pub reverse: bool,
}

impl Workspace {
    pub(super) fn prepare_columns(&mut self, n: usize) -> &mut [Column] {
        if self.columns.len() < n {
            self.columns.resize(n, [0; WIDTH]);
        }
        &mut self.columns[..n]
    }

    pub(super) fn run(
        &mut self,
        code: &Kernel,
        grid: &Grid,
        env: &[i64; real::SLOTS],
        mut acc: State,
        out: &mut Vec<i64>,
    ) -> Option<State> {
        if code.carried() == 1
            && code.result() != Kind::Bit
            && let Some(result) = compact::conditional(code, grid, env, acc[0])
        {
            acc[0] = result;
            return Some(acc);
        }
        if code.mask().is_some() && compact::run(code, grid, env, out).is_some() {
            return Some(acc);
        }
        if let Some(result) = packed::run(code, grid, env, acc, out) {
            return Some(result);
        }
        self.blocks(code, grid, env, acc, out, None)
    }

    // A separate reduction restarts at its own seed for each complete
    // inner traversal. Never reassociate floating point operations.
    pub(super) fn blocks(
        &mut self,
        code: &Kernel,
        grid: &Grid,
        env: &[i64; real::SLOTS],
        mut acc: State,
        out: &mut Vec<i64>,
        finish: Option<RowEnd>,
    ) -> Option<State> {
        self.state.clear();
        self.work.clear();
        self.inputs.clear();
        self.prepare_columns(code.nodes.len());
        let size = grid.height.checked_mul(grid.width)?;
        if size == 0 {
            return None;
        }
        // When whole rows fit, the column indices and all expressions
        // depending only on those indices repeat exactly in each block.
        let whole = grid.width <= WIDTH;
        let block = if whole {
            WIDTH / grid.width * grid.width
        } else {
            WIDTH
        };
        let carried = code.carried();
        let output = code.outputs[0];
        let staged = carried > 1 && scans::plan(code, &mut self.scans).is_some();
        for (i, n) in code.nodes.iter().enumerate() {
            let id = i as Slot;
            match n.op {
                Expr::Fixed(x) => self.columns[i].fill(x),
                Expr::Capture(k) => self.columns[i].fill(env[k as usize]),
                Expr::Seed(_) => (),
                _ if n.uses.seed && staged => (),
                expr if n.uses.seed => {
                    self.state.push((id, expr));
                    expr.visit(|k| {
                        if !code.nodes[k as usize].uses.seed && !self.inputs.contains(&k) {
                            self.inputs.push(k);
                        }
                    });
                }
                expr => {
                    if n.uses.row || (n.uses.item && !whole) {
                        self.work.push((id, expr));
                    } else {
                        compute(&mut self.columns, code, grid, id, expr, 0, block.min(size))?;
                    }
                }
            }
        }
        // A guard may read the accumulator while the returned value
        // comes from an independent column.
        if !staged && (!self.state.is_empty() || carried > 1) {
            for &id in &code.outputs {
                if !code.nodes[id as usize].uses.seed && !self.inputs.contains(&id) {
                    self.inputs.push(id);
                }
            }
        }
        let kind = code.result();
        let choice = choice::Choice::prepare(code, &self.state);
        let mut scalars = [0; 256];
        let mut inner = finish.map_or(0, |f| f.seed);
        for i in (0..size).step_by(block) {
            let len = (size - i).min(block);
            for &(dst, expr) in &self.work {
                compute(&mut self.columns, code, grid, dst, expr, i, len)?;
            }
            if let Some(end) = finish {
                if carried != 1 {
                    return None;
                }
                let mut lo = 0;
                while lo < len {
                    let left = grid.width - (i + lo) % grid.width;
                    let hi = (lo + left).min(len);
                    if let [(d, Expr::Binary(op, x, y))] = self.state[..]
                        && d == output
                        && (x == 0) != (y == 0)
                    {
                        let values = &self.columns[x.max(y) as usize][lo..hi];
                        inner = reduce(kind, op, y == 0, inner, values)?;
                    } else {
                        for j in lo..hi {
                            scalars[0] = inner;
                            for &id in &self.inputs {
                                scalars[id as usize] = self.columns[id as usize][j];
                            }
                            for &(d, expr) in &self.state {
                                scalars[d as usize] = expr.step(code, &scalars)?;
                            }
                            inner = scalars[output as usize];
                        }
                    }
                    if hi - lo == left {
                        acc[0] = if end.reverse {
                            apply(kind, end.op, inner, acc[0])?
                        } else {
                            apply(kind, end.op, acc[0], inner)?
                        };
                        inner = end.seed;
                    }
                    lo = hi;
                }
                continue;
            }
            if carried == 0 {
                let data = &self.columns[output as usize][..len];
                if let Some(mask) = code.mask() {
                    for (&v, &bit) in data.iter().zip(&self.columns[mask as usize]) {
                        if bit != 0 {
                            out.push(v);
                        }
                    }
                } else {
                    out.extend_from_slice(data);
                }
                continue;
            }
            if staged {
                for &step in &self.scans {
                    step.run(code, grid, &mut self.columns, &mut acc, i, len)?;
                }
                continue;
            }
            if carried == 1 && self.state.is_empty() {
                if output != 0 {
                    acc[0] = self.columns[output as usize][len - 1];
                }
                continue;
            }
            // In one state the transition is the identity. In the
            // other it takes a precomputed bit. The absorbing state
            // therefore survives the rest of a successful block.
            if carried == 1
                && kind == Kind::Bit
                && let [(d, Expr::Choose(0, yes, no))] = self.state[..]
                && d == output
                && (yes == 0) != (no == 0)
            {
                let bits = &self.columns[yes.max(no) as usize][..len];
                acc[0] = if no == 0 {
                    bits.iter().fold(acc[0], |a, b| a & b)
                } else {
                    bits.iter().fold(acc[0], |a, b| a | b)
                };
                continue;
            }
            // A single last binary operation can consume the whole
            // column without an interpreter dispatch for each element.
            if carried == 1
                && let [(d, Expr::Binary(op, x, y))] = self.state[..]
                && d == output
                && (x == 0) != (y == 0)
            {
                let reverse = y == 0;
                let vals = &self.columns[if reverse { x } else { y } as usize][..len];
                acc[0] = reduce(kind, op, reverse, acc[0], vals)?;
                continue;
            }
            // The independent operand and bit are already available
            // for every row. Keep both the original checked operation
            // and the order of updates (MaskedUpdate.blocks).
            if carried == 1
                && kind != Kind::Bit
                && let [
                    (step, Expr::Binary(op, x, y)),
                    (d, Expr::Choose(test, a, b)),
                ] = self.state[..]
                && d == output
                && (x == 0) != (y == 0)
                && ((a, b) == (step, 0) || (a, b) == (0, step))
            {
                let values = &self.columns[x.max(y) as usize][..len];
                let flags = &self.columns[test as usize][..len];
                let reverse = y == 0;
                let when = a == step;
                acc[0] = if kind == Kind::Real {
                    ordered::Real::Masked {
                        values,
                        flags,
                        when,
                    }
                    .run(op, reverse, acc[0])?
                } else {
                    masked_integer(op, reverse, acc[0], values, flags, when)?
                };
                continue;
            }
            // Compare and select in left-to-right order. The chosen
            // operand's bits survive even for equal zeros and NaNs.
            if carried == 1
                && let [(test, Expr::Binary(op, x, y)), (d, Expr::Choose(c, a, b))] = self.state[..]
                && test == c
                && d == output
                && (x == 0) != (y == 0)
                && ((x, y) == (a, b) || (x, y) == (b, a))
            {
                let reverse = y == 0;
                let vals = &self.columns[if reverse { x } else { y } as usize][..len];
                acc[0] = select(kind, op, reverse, a == 0, acc[0], vals)?;
                continue;
            }
            if let Some(choice) = &choice {
                acc[0] = choice.run(kind, &self.columns, acc[0], len);
                continue;
            }
            for j in 0..len {
                scalars[..carried].copy_from_slice(&acc[..carried]);
                for &id in &self.inputs {
                    scalars[id as usize] = self.columns[id as usize][j];
                }
                for &(d, expr) in &self.state {
                    scalars[d as usize] = expr.step(code, &scalars)?;
                }
                for (slot, &id) in acc.iter_mut().zip(&code.outputs) {
                    *slot = scalars[id as usize];
                }
            }
        }
        Some(acc)
    }
}

#[inline]
fn compute(
    columns: &mut [Column],
    code: &Kernel,
    grid: &Grid,
    dst: Slot,
    expr: Expr,
    i: usize,
    len: usize,
) -> Option<()> {
    let (before, dest) = columns.split_at_mut(dst as usize);
    let dest = &mut dest[0][..len];
    match expr {
        Expr::Item => grid.fill(i, dest, false),
        Expr::Column(slot) => {
            let values = grid.columns.get(slot as usize)?;
            dest.copy_from_slice(values.get(i..i + len)?);
        }
        Expr::Row => grid.fill(i, dest, true),
        Expr::Math(method, x, y) => {
            let call = method.function();
            let (a, b) = (&before[x as usize], &before[y as usize]);
            for (j, v) in dest.iter_mut().enumerate() {
                *v = math(call, a[j], b[j]);
            }
        }
        Expr::DivideInt(op, x, y) => {
            let (a, b) = (&before[x as usize], &before[y as usize]);
            for (j, v) in dest.iter_mut().enumerate() {
                *v = op.checked(a[j], b[j])?;
            }
        }
        Expr::Binary(op, x, y) => {
            let kind = code.nodes[x as usize].kind;
            binary(
                &before[x as usize],
                &before[y as usize],
                dest,
                kind,
                op,
                code.nodes[dst as usize].exposed,
            )?;
        }
        Expr::Choose(test, x, y) => {
            let (c, a, b) = (
                &before[test as usize],
                &before[x as usize],
                &before[y as usize],
            );
            for (j, v) in dest.iter_mut().enumerate() {
                // Bit columns contain only 0 and 1. Select the exact
                // word, including the sign and payload of float data.
                let mask = -c[j];
                *v = (a[j] & mask) | (b[j] & !mask);
            }
        }
        Expr::Check(x, expect) => {
            let diff = before[x as usize][..len]
                .iter()
                .fold(0, |m, &bit| m | (bit ^ i64::from(expect)));
            if diff != 0 {
                return None;
            }
        }
        Expr::Not(x) => {
            for (v, &a) in dest.iter_mut().zip(&before[x as usize]) {
                *v = a ^ 1;
            }
        }
        Expr::Float(x) => {
            // A speculative conversion never escapes if any operand
            // was outside the exact interval.
            let mut inexact = false;
            for (v, &a) in dest.iter_mut().zip(&before[x as usize]) {
                inexact |= a.unsigned_abs() > 1 << 53;
                *v = (a as f64).to_bits() as i64;
            }
            if inexact {
                return None;
            }
        }
        _ => return None,
    }
    Some(())
}

fn select(
    kind: Kind,
    op: Arithmetic,
    reverse: bool,
    keep: bool,
    mut acc: i64,
    values: &[i64],
) -> Option<i64> {
    if kind == Kind::Real {
        // Dispatch once. Reversing the operands exchanges < and >
        // without complementing any comparison on NaN.
        let ordered = |test: fn(f64, f64) -> bool| {
            let real = |x| f64::from_bits(x as u64);
            values.iter().fold(acc, |word, &v| {
                if test(real(word), real(v)) == keep {
                    word
                } else {
                    v
                }
            })
        };
        use Arithmetic::*;
        return Some(match (op, reverse) {
            (Less, false) | (Greater, true) => ordered(|a, b| a < b),
            (Greater, false) | (Less, true) => ordered(|a, b| a > b),
            (Eq, _) => ordered(|a, b| a == b),
            _ => return None,
        });
    }
    for &v in values {
        let (x, y) = if reverse { (v, acc) } else { (acc, v) };
        if (apply(kind, op, x, y)? != 0) != keep {
            acc = v;
        }
    }
    Some(acc)
}

#[inline]
fn math(call: extern "C" fn(f64, f64) -> f64, x: i64, y: i64) -> i64 {
    call(f64::from_bits(x as u64), f64::from_bits(y as u64)).to_bits() as i64
}

impl Expr {
    #[inline]
    fn step(self, code: &Kernel, scalars: &[i64; 256]) -> Option<i64> {
        let get = |i: Slot| scalars[i as usize];
        match self {
            Self::Binary(op, x, y) => apply(code.nodes[x as usize].kind, op, get(x), get(y)),
            Self::Math(method, x, y) => Some(math(method.function(), get(x), get(y))),
            Self::DivideInt(op, x, y) => op.checked(get(x), get(y)),
            Self::Choose(c, x, y) => Some(if get(c) != 0 { get(x) } else { get(y) }),
            Self::Float(c) => convert(get(c)),
            Self::Not(c) => Some(get(c) ^ 1),
            Self::Check(c, v) => ((get(c) != 0) == v).then_some(0),
            _ => None,
        }
    }
}

fn convert(n: i64) -> Option<i64> {
    (n.unsigned_abs() <= 1 << 53).then(|| (n as f64).to_bits() as i64)
}

#[inline(always)]
pub(super) fn apply(kind: Kind, op: Arithmetic, x: i64, y: i64) -> Option<i64> {
    use Arithmetic::*;
    if kind == Kind::Real {
        return Some(real_word(op, x, y));
    }
    match op {
        Add => x.checked_add(y),
        Sub => x.checked_sub(y),
        Mul => x.checked_mul(y),
        Div => None,
        Less => Some(i64::from(x < y)),
        Greater => Some(i64::from(x > y)),
        Eq => Some(i64::from(x == y)),
    }
}

// Evaluate the checked candidate even when the row is skipped.
// This preserves fallback on overflow in a speculative update.
fn masked_integer(
    op: Arithmetic,
    reverse: bool,
    start: i64,
    values: &[i64],
    flags: &[i64],
    when: bool,
) -> Option<i64> {
    let mut rows = values.iter().zip(flags);
    let update = |old, next: Option<i64>, flag: i64| {
        let next = next?;
        Some(if (flag != 0) == when { next } else { old })
    };
    use Arithmetic::*;
    match (op, reverse) {
        (Add, _) => rows.try_fold(start, |s, (&x, &b)| update(s, s.checked_add(x), b)),
        (Mul, _) => rows.try_fold(start, |s, (&x, &b)| update(s, s.checked_mul(x), b)),
        (Sub, false) => rows.try_fold(start, |s, (&x, &b)| update(s, s.checked_sub(x), b)),
        (Sub, true) => rows.try_fold(start, |s, (&x, &b)| update(s, x.checked_sub(s), b)),
        _ => None,
    }
}

fn reduce(kind: Kind, op: Arithmetic, reverse: bool, seed: i64, xs: &[i64]) -> Option<i64> {
    if kind == Kind::Real {
        return ordered::Real::Total(xs).run(op, reverse, seed);
    }
    if matches!((kind, op), (Kind::Int, Arithmetic::Add)) {
        // Pay one loop branch per four words, but keep every intermediate
        // overflow check in source order even if later terms cancel.
        let (groups, tail) = xs.as_chunks::<4>();
        let mut sum = seed;
        for &[a, b, c, d] in groups {
            sum = sum.checked_add(a)?.checked_add(b)?;
            sum = sum.checked_add(c)?.checked_add(d)?;
        }
        return tail.iter().copied().try_fold(sum, i64::checked_add);
    }
    let step = |a, x| {
        if reverse {
            apply(kind, op, x, a)
        } else {
            apply(kind, op, a, x)
        }
    };
    xs.iter().copied().try_fold(seed, step)
}

impl Grid<'_> {
    // Iterate contiguous portions of each row, including blocks
    // straddling a row end and rectangular views with repeated indices.
    fn fill(&self, start: usize, dest: &mut [i64], rows: bool) {
        let mut r = start / self.width;
        let mut c = start % self.width;
        let mut tail = dest;
        while !tail.is_empty() {
            let (a, b) = tail.split_at_mut(tail.len().min(self.width - c));
            if rows {
                a.fill(match &self.rows {
                    Axis::Range(lo) => lo + r as i64,
                    Axis::Values(xs) => xs[r],
                });
            } else {
                match &self.cols {
                    Axis::Range(lo) => {
                        for (j, x) in a.iter_mut().enumerate() {
                            *x = lo + (c + j) as i64;
                        }
                    }
                    Axis::Values(xs) => a.copy_from_slice(&xs[c..c + a.len()]),
                }
            }
            tail = b;
            c = 0;
            r += 1;
        }
    }
}

#[cfg(test)]
mod tests;
