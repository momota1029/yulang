//! A fixed-width column per operand. Only instructions that read a
//! loop-carried value have to run in the original scalar order.
use super::*;

const WIDTH: usize = 128;
type Column = [i64; WIDTH];

#[derive(Default)]
pub(super) struct Workspace {
    columns: Vec<Column>,
    state: Vec<(Slot, Expr)>,
    inputs: Vec<Slot>,
    work: Vec<(Slot, Expr)>,
}

impl Workspace {
    pub(super) fn run(
        &mut self,
        code: &Kernel,
        grid: &Grid,
        env: &[i64; real::SLOTS],
        mut acc: i64,
        out: &mut Vec<i64>,
    ) -> Option<i64> {
        self.state.clear();
        self.work.clear();
        self.inputs.clear();
        if self.columns.len() < code.nodes.len() {
            self.columns.resize(code.nodes.len(), [0; WIDTH]);
        }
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
        let mut varying = [false; 256];
        let mut seed = None;
        for (i, n) in code.nodes.iter().enumerate() {
            let id = i as Slot;
            match n.op {
                Expr::Fixed(x) => self.columns[i].fill(x),
                Expr::Capture(k) => self.columns[i].fill(env[k as usize]),
                Expr::Seed => seed = Some(i),
                expr if n.state => {
                    self.state.push((id, expr));
                    expr.visit(|k| {
                        if !code.nodes[k as usize].state && !self.inputs.contains(&k) {
                            self.inputs.push(k);
                        }
                    });
                }
                expr => {
                    let mut changes = expr == Expr::Row || (expr == Expr::Item && !whole);
                    expr.visit(|k| changes |= varying[k as usize]);
                    varying[i] = changes;
                    if changes {
                        self.work.push((id, expr));
                    } else {
                        compute(&mut self.columns, code, grid, id, expr, 0, block.min(size))?;
                    }
                }
            }
        }
        // A guard may read the accumulator while the returned value
        // comes from an independent column.
        if !self.state.is_empty()
            && !code.nodes[code.output as usize].state
            && !self.inputs.contains(&code.output)
        {
            self.inputs.push(code.output);
        }
        let mut scalars = [0; 256];
        for i in (0..size).step_by(block) {
            let len = (size - i).min(block);
            for &(dst, expr) in &self.work {
                compute(&mut self.columns, code, grid, dst, expr, i, len)?;
            }
            let output = code.output as usize;
            let Some(seed) = seed else {
                out.extend_from_slice(&self.columns[output][..len]);
                continue;
            };
            if self.state.is_empty() {
                if output != seed {
                    acc = self.columns[output][len - 1];
                }
                continue;
            }
            // A single last binary operation can consume the whole
            // column without an interpreter dispatch for each element.
            if let [(d, Expr::Binary(op, x, y))] = self.state[..]
                && d == code.output
                && (x as usize == seed) != (y as usize == seed)
            {
                let reverse = y as usize == seed;
                let vals = &self.columns[if reverse { x } else { y } as usize][..len];
                acc = reduce(code.seed?, op, reverse, acc, vals)?;
                continue;
            }
            // Compare and select in left-to-right order. The chosen
            // operand's bits survive even for equal zeros and NaNs.
            if let [(test, Expr::Binary(op, x, y)), (d, Expr::Choose(c, a, b))] = self.state[..]
                && test == c
                && d == code.output
                && (x as usize == seed) != (y as usize == seed)
                && ((x, y) == (a, b) || (x, y) == (b, a))
            {
                let reverse = y as usize == seed;
                let vals = &self.columns[if reverse { x } else { y } as usize][..len];
                acc = select(code.seed?, op, reverse, a as usize == seed, acc, vals)?;
                continue;
            }
            for j in 0..len {
                scalars[seed] = acc;
                for &id in &self.inputs {
                    scalars[id as usize] = self.columns[id as usize][j];
                }
                for &(d, expr) in &self.state {
                    scalars[d as usize] = expr.step(code, &scalars)?;
                }
                acc = scalars[output];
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
        Expr::Row => grid.fill(i, dest, true),
        Expr::Binary(op, x, y) => {
            let kind = code.nodes[x as usize].kind;
            binary(&before[x as usize], &before[y as usize], dest, kind, op)?;
        }
        Expr::Choose(test, x, y) => {
            let (c, a, b) = (
                &before[test as usize],
                &before[x as usize],
                &before[y as usize],
            );
            for (j, v) in dest.iter_mut().enumerate() {
                *v = if c[j] != 0 { a[j] } else { b[j] };
            }
        }
        Expr::Check(x, expect) => {
            if before[x as usize][..len]
                .iter()
                .any(|&v| (v != 0) != expect)
            {
                return None;
            }
        }
        Expr::Not(x) => {
            for (v, &a) in dest.iter_mut().zip(&before[x as usize]) {
                *v = a ^ 1;
            }
        }
        Expr::Float(x) => {
            for (v, &a) in dest.iter_mut().zip(&before[x as usize]) {
                *v = convert(a)?;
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
    for &v in values {
        let (x, y) = if reverse { (v, acc) } else { (acc, v) };
        if (apply(kind, op, x, y)? != 0) != keep {
            acc = v;
        }
    }
    Some(acc)
}

impl Expr {
    fn visit(self, mut add: impl FnMut(Slot)) {
        match self {
            Self::Binary(_, x, y) => {
                add(x);
                add(y)
            }
            Self::Choose(c, x, y) => {
                add(c);
                add(x);
                add(y)
            }
            Self::Check(c, _) | Self::Float(c) | Self::Not(c) => add(c),
            _ => (),
        }
    }

    #[inline]
    fn step(self, code: &Kernel, scalars: &[i64; 256]) -> Option<i64> {
        let get = |i: Slot| scalars[i as usize];
        match self {
            Self::Binary(op, x, y) => apply(code.nodes[x as usize].kind, op, get(x), get(y)),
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
fn apply(kind: Kind, op: Arithmetic, x: i64, y: i64) -> Option<i64> {
    use Arithmetic::*;
    if kind == Kind::Real {
        return match op.real(f64::from_bits(x as u64), f64::from_bits(y as u64)) {
            Value::Float(bits) => Some(bits as i64),
            Value::Bit(b) => Some(i64::from(b)),
            _ => None,
        };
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

fn reduce(kind: Kind, op: Arithmetic, reverse: bool, seed: i64, xs: &[i64]) -> Option<i64> {
    let step = |a, x| {
        if reverse {
            apply(kind, op, x, a)
        } else {
            apply(kind, op, a, x)
        }
    };
    xs.iter().copied().try_fold(seed, step)
}

fn binary(a: &Column, b: &Column, dest: &mut [i64], kind: Kind, op: Arithmetic) -> Option<()> {
    for (j, d) in dest.iter_mut().enumerate() {
        *d = apply(kind, op, a[j], b[j])?;
    }
    Some(())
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
