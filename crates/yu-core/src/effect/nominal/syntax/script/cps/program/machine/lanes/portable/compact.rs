//! Stream a boolean expression over already checked slices. Each
//! truth-table bit says whether to copy the current word. All input
//! words stay in the original order, even across runs of false bits.
use super::*;

pub(super) fn run(
    code: &Kernel,
    grid: &Grid,
    env: &[i64; real::SLOTS],
    out: &mut Vec<i64>,
) -> Option<()> {
    let mask = code.mask()?;
    if grid.height != 1 || grid.width == 0 {
        return None;
    }
    let slice = |op| {
        let xs = match op {
            Expr::Item => {
                let Axis::Values(xs) = &grid.cols else {
                    return None;
                };
                xs.as_ref()
            }
            Expr::Column(k) => grid.columns.get(k as usize)?.as_ref(),
            _ => return None,
        };
        (xs.len() == grid.width).then_some(xs)
    };
    let mut tables = [0u8; 256];
    let mut inputs = SmallVec::<[&[i64]; 3]>::new();
    let mut threshold = None;
    let constant = |x: i64| if x == 0 { 0 } else { !0 };
    for (i, n) in code.nodes.iter().enumerate() {
        use Expr::*;
        let bits = |k: Slot| tables[k as usize];
        tables[i] = match n.op {
            Item | Column(_) if n.kind == Kind::Bit && threshold.is_none() => {
                let var = *VARIABLES.get(inputs.len())?;
                inputs.push(slice(n.op)?);
                var
            }
            Fixed(x) if n.kind == Kind::Bit => constant(x),
            Capture(k) if n.kind == Kind::Bit => constant(env[k as usize]),
            Item | Column(_) | Fixed(_) | Capture(_) if n.kind != Kind::Bit => continue,
            Not(x) => !bits(x),
            Choose(c, x, y) if n.kind == Kind::Bit => (bits(c) & bits(x)) | (!bits(c) & bits(y)),
            Binary(Arithmetic::Eq, x, y) if code.nodes[x as usize].kind == Kind::Bit => {
                !(bits(x) ^ bits(y))
            }
            Binary(op @ (Arithmetic::Eq | Arithmetic::Less | Arithmetic::Greater), x, y)
                if threshold.is_none() && inputs.is_empty() =>
            {
                // Like a bit column, a total comparison supplies one
                // variable. The table retains any surrounding negation.
                let a = &code.nodes[x as usize];
                let b = &code.nodes[y as usize];
                threshold = Some(Threshold::new(op, a, b, env, slice)?);
                VARIABLES[0]
            }
            // A dead guard or arithmetic operation can still fail.
            _ => return None,
        };
    }
    let truth = tables[mask as usize];
    let payload = code.nodes[code.outputs[0] as usize].op;
    let (values, first) = match (&grid.cols, payload) {
        (Axis::Range(lo), Expr::Item) => (None, *lo),
        _ => (Some(slice(payload)?), 0),
    };
    if threshold.is_none() && inputs.is_empty() {
        return None;
    }
    let prefix = out.len();
    let end = prefix.checked_add(grid.width)?;
    out.try_reserve_exact(grid.width).ok()?;
    out.resize(end, 0);
    let rows = Rows {
        dst: &mut out[prefix..],
        values,
        first,
        truth,
    };
    let taken = match (threshold, inputs.as_slice()) {
        (Some(test), []) => match test.kind {
            Kind::Real => rows.compare(test, |x| f64::from_bits(x as u64)),
            Kind::Int => rows.compare(test, |x| x),
            Kind::Bit => unreachable!("numeric threshold"),
        },
        (None, [a]) => rows.write(a.iter().copied()),
        (None, [a, b]) => rows.write(a.iter().zip(*b).map(|(&x, &y)| x | (y << 1))),
        (None, [a, b, c]) => rows.write(
            a.iter()
                .zip(*b)
                .zip(*c)
                .map(|((&x, &y), &z)| x | (y << 1) | (z << 2)),
        ),
        _ => unreachable!("one threshold or one to three bit inputs"),
    };
    out.truncate(prefix + taken);
    Some(())
}

struct Threshold<'a> {
    kind: Kind,
    op: Arithmetic,
    xs: &'a [i64],
    limit: i64,
}

impl<'a> Threshold<'a> {
    fn new(
        op: Arithmetic,
        a: &Node,
        b: &Node,
        env: &[i64; real::SLOTS],
        slice: impl Fn(Expr) -> Option<&'a [i64]>,
    ) -> Option<Self> {
        if a.kind != b.kind || a.kind == Kind::Bit {
            return None;
        }
        let literal = |op| match op {
            Expr::Fixed(x) => Some(x),
            Expr::Capture(k) => Some(env[k as usize]),
            _ => None,
        };
        let (op, xs, limit) = if let Some(c) = literal(b.op) {
            (op, slice(a.op)?, c)
        } else {
            // Interchange the operands. Negating the comparison
            // instead would give the wrong answer for NaN.
            let swapped = match op {
                Arithmetic::Less => Arithmetic::Greater,
                Arithmetic::Greater => Arithmetic::Less,
                _ => op,
            };
            (swapped, slice(b.op)?, literal(a.op)?)
        };
        Some(Self {
            kind: a.kind,
            op,
            xs,
            limit,
        })
    }
}

struct Rows<'a> {
    dst: &'a mut [i64],
    values: Option<&'a [i64]>,
    first: i64,
    truth: u8,
}

impl Rows<'_> {
    fn compare<T: PartialOrd>(self, test: Threshold<'_>, read: impl Fn(i64) -> T) -> usize {
        let y = read(test.limit);
        let xs = test.xs.iter().copied().map(read);
        match test.op {
            Arithmetic::Eq => self.write(xs.map(|x| i64::from(x == y))),
            Arithmetic::Less => self.write(xs.map(|x| i64::from(x < y))),
            Arithmetic::Greater => self.write(xs.map(|x| i64::from(x > y))),
            _ => unreachable!("comparison"),
        }
    }

    #[inline]
    fn write(self, keys: impl Iterator<Item = i64>) -> usize {
        let mut count = 0;
        for (i, key) in keys.enumerate() {
            // RegisterCalls.append_selected. The cursor advances by at
            // most one per row, so a rejected value is overwritten or
            // truncated and the existing prefix is never touched.
            self.dst[count] = match self.values {
                Some(xs) => xs[i],
                None => self.first + i as i64,
            };
            count += usize::from((self.truth >> key) & 1);
        }
        count
    }
}
