//! A strict unary branch with a leaf and an integer join. Check the
//! longest path and build the result in a private row. Rejection consumes
//! no instructions, even when a late join could need wider arithmetic.
use super::*;
use num_bigint::BigInt;

pub(super) struct Body {
    pub(super) leaf: Option<i64>,
    first: i64,
    second: i64,
    op: Arithmetic,
    cost: usize,
    pub(super) ret: usize,
}

impl Body {
    pub(super) fn read(p: &Program, id: u32, pc: usize, other: usize, root: u32) -> Option<Self> {
        let leaf = match p.code[other] {
            Instr::Return(Src::Local(1) | Src::Take(1)) => None,
            Instr::Return(Src::Small(k)) => Some(i64::from(k)),
            _ => return None,
        };
        // Each argument consumes its own temporary. Both child results
        // must survive until the binary and be joined in that order.
        let (first, edge) = shift(p, id, pc, 2)?;
        let (second, right) = shift(p, id, pc + 2, 3)?;
        // Named calls may use Invoke even when the same body has
        // ordinary callers. Charge the actual edge on both paths.
        if edge != right {
            return None;
        }
        let (cost, child) =
            p.functions[id as usize].enter(p, id, Some(root), CallMode { tail: false, edge });
        if child != root {
            return None;
        }
        let [
            Instr::Binary(2, op, Src::Local(2) | Src::Take(2), Src::Local(3) | Src::Take(3)),
            Instr::Return(Src::Local(2) | Src::Take(2)),
            ..,
        ] = p.code[pc + 4..]
        else {
            return None;
        };
        if !matches!(op, Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul) {
            return None;
        }
        Some(Self {
            leaf,
            first,
            second,
            op,
            cost,
            ret: pc + 5,
        })
    }

    pub(super) fn run(
        &self,
        arg: i64,
        cmp: Arithmetic,
        condition: bool,
        bound: i32,
        remaining: usize,
    ) -> Option<i64> {
        self.solve(
            arg,
            cmp,
            condition,
            bound,
            remaining,
            |x: i64, y: i64| match self.op {
                Arithmetic::Add => x.checked_add(y),
                Arithmetic::Sub => x.checked_sub(y),
                Arithmetic::Mul => x.checked_mul(y),
                _ => unreachable!(),
            },
        )
    }

    #[cold]
    pub(super) fn wide(
        &self,
        arg: i64,
        cmp: Arithmetic,
        condition: bool,
        bound: i32,
        remaining: usize,
    ) -> Option<BigInt> {
        // Repeated products can double in bit length at every step.
        // Bound speculative work only. An oversized value resumes the
        // original code with the entire frame and its budget intact.
        self.solve(
            arg,
            cmp,
            condition,
            bound,
            remaining,
            |x: BigInt, y: BigInt| {
                let z = match self.op {
                    Arithmetic::Add => x + y,
                    Arithmetic::Sub => x - y,
                    Arithmetic::Mul => x * y,
                    _ => unreachable!(),
                };
                (z.bits() <= 4096).then_some(z)
            },
        )
    }

    fn solve<T: From<i64> + Clone + Default>(
        &self,
        arg: i64,
        cmp: Arithmetic,
        condition: bool,
        bound: i32,
        remaining: usize,
        join: impl Fn(T, T) -> Option<T>,
    ) -> Option<T> {
        // Locate the first integer where crossing the guard towards
        // the leaf terminates a branch.
        let bound = i64::from(bound);
        let stop = match (cmp, condition) {
            (Arithmetic::Less, false) => bound - 1,
            (Arithmetic::Greater, false) => bound + 1,
            (Arithmetic::Less | Arithmetic::Greater, true) | (Arithmetic::Eq, false) => bound,
            _ => return None,
        };
        let toward = |step: i64| if arg > stop { -step } else { step };
        let shortest = toward(self.first).min(toward(self.second));
        if shortest <= 0 {
            return None;
        }
        let gap = arg.abs_diff(stop);
        let step = shortest as u64;
        // An equality guard must land exactly on its boundary.
        if cmp == Arithmetic::Eq && (self.first != self.second || !gap.is_multiple_of(step)) {
            return None;
        }
        let height = gap.div_ceil(step);
        // The machine has charged the outer call. The longest path
        // takes the shorter step every time, including the final leaf.
        const LIMIT: usize = 128;
        if height == 0 || height > LIMIT as u64 {
            return None;
        }
        let height = height as usize;
        if height.checked_mul(self.cost)? > remaining {
            return None;
        }
        if height == 1 {
            return join(
                self.leaf.unwrap_or(arg + self.first).into(),
                self.leaf.unwrap_or(arg + self.second).into(),
            );
        }

        // Only successful checked joins can escape. Every internal
        // argument is reachable: all its predecessors are strictly
        // farther from the stop. The bound and shifts come from i32,
        // and arg is at most LIMIT shifts away, even on the last row.
        let mut row: [T; LIMIT + 1] = std::array::from_fn(|_| T::default());
        let left = toward(self.first) as u64;
        let right = toward(self.second) as u64;
        if left.is_multiple_of(step) && right.is_multiple_of(step) {
            // IntegerSubproblems.line. Both edges stay on the same
            // progression. Only the leaves may overshoot its last point.
            let stride = if arg > stop { -shortest } else { shortest };
            let a = (left / step) as usize;
            let b = (right / step) as usize;
            for i in (0..height).rev() {
                let x = arg + stride * i as i64;
                let child = |index: usize, shift| {
                    if index < height {
                        row[index].clone()
                    } else {
                        self.leaf.unwrap_or(x + shift).into()
                    }
                };
                row[i] = join(child(i + a, self.first), child(i + b, self.second))?;
            }
        } else {
            // IntegerSubproblems.layers. At level k, entry i has
            // followed k-i left and i right edges in any order. Reading
            // i and i+1 before writing i keeps both children alive.
            let diff = self.second - self.first;
            let start = arg + height as i64 * self.first;
            for (i, slot) in row[..=height].iter_mut().enumerate() {
                *slot = self.leaf.unwrap_or(start + i as i64 * diff).into();
            }
            for k in (0..height).rev() {
                let mut x = arg + k as i64 * self.first;
                for i in 0..=k {
                    let done = if arg > stop { x <= stop } else { x >= stop };
                    row[i] = if done {
                        self.leaf.unwrap_or(x).into()
                    } else {
                        join(row[i].clone(), row[i + 1].clone())?
                    };
                    x += diff;
                }
            }
        }
        Some(row[0].clone())
    }
}

fn shift(p: &Program, id: u32, pc: usize, slot: u32) -> Option<(i64, Edge)> {
    let [
        Instr::Binary(dst, op, x, y),
        Instr::Call {
            dest,
            function: Src::Function(f),
            args,
            tail: false,
            edge: edge @ (Edge::Ordinary | Edge::Invoke),
        },
        ..,
    ] = p.code[pc..]
    else {
        return None;
    };
    if dst != slot || dest != slot || f != id || args.slice(p) != [Src::Local(slot)] {
        return None;
    }
    match (x, op, y) {
        // Last-use marking can consume the parameter on the second add.
        (Src::Local(1) | Src::Take(1), Arithmetic::Add, Src::Small(n))
        | (Src::Small(n), Arithmetic::Add, Src::Local(1) | Src::Take(1)) => {
            Some((i64::from(n), edge))
        }
        (Src::Local(1), Arithmetic::Sub, Src::Small(n)) => Some((-i64::from(n), edge)),
        _ => None,
    }
}

#[cfg(test)]
mod rows;

#[cfg(test)]
mod tests {
    use super::*;

    fn compiled(source: &str) -> Body {
        let program = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(source.into(), None)
            .unwrap();
        let p = &program.0;
        let (id, f) = p
            .functions
            .iter()
            .enumerate()
            .find(|(_, f)| f.charged)
            .unwrap();
        let Instr::Unless(_, recurse) = p.code[f.pc + 1] else {
            panic!()
        };
        Body::read(p, id as u32, recurse, f.pc + 2, id as u32).unwrap()
    }

    #[test]
    fn the_last_use_of_an_increasing_argument_is_still_an_integer_shift() {
        let body = compiled(
            r#"our rise(n:int):int =
    if n > 0: n
    else: rise (n + 1) + rise (n + 3)
say: rise (-4)"#,
        );
        assert_eq!(body.run(-4, Arithmetic::Greater, false, 0, 5), Some(17));
    }

    #[test]
    fn a_compiled_join_uses_the_longest_path_budget() {
        let source = r#"our branches(n:int):int =
    if n < 2: n
    else: branches (n - 4) - branches (n - 2)
say: branches 6"#;
        let body = compiled(source);
        let run = |budget| body.run(6, Arithmetic::Less, false, 2, budget);
        assert_eq!(run(2), None);
        assert_eq!(run(3), Some(-4));
        assert_eq!(
            body.run(i64::MAX, Arithmetic::Less, false, 2, usize::MAX),
            None
        );
    }
}
