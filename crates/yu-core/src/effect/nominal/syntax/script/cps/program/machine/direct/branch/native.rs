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
            |x: i64, &y: &i64, reverse| match self.op {
                Arithmetic::Add => x.checked_add(y),
                Arithmetic::Sub if reverse => y.checked_sub(x),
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
            |x: BigInt, y: &BigInt, reverse| {
                let z = match self.op {
                    Arithmetic::Add => x + y,
                    Arithmetic::Sub if reverse => y - x,
                    Arithmetic::Sub => x - y,
                    Arithmetic::Mul => x * y,
                    _ => unreachable!(),
                };
                (self.op != Arithmetic::Mul || z.bits() <= 4096).then_some(z)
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
        combine: impl Fn(T, &T, bool) -> Option<T>,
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
        if height == 0 || height > 65_536 {
            return None;
        }
        let height = height as usize;
        if height.checked_mul(self.cost)? > remaining {
            return None;
        }
        if height > LIMIT {
            return self.window(arg, stop, height, combine);
        }
        let join = |x, y| combine(x, &y, false);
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

    // IntegerSubproblems.line on the finest progression needed by
    // these shifts. Some intermediate points may be unreachable.
    // A checked failure there only declines this optimization.
    fn window<T: From<i64> + Clone + Default>(
        &self,
        arg: i64,
        stop: i64,
        height: usize,
        combine: impl Fn(T, &T, bool) -> Option<T>,
    ) -> Option<T> {
        let l = self.first.unsigned_abs();
        let r = self.second.unsigned_abs();
        let stride = num_integer::gcd(l, r);
        let count = arg.abs_diff(stop).div_ceil(stride);
        if count > 65_536 {
            return None;
        }
        let count = count as usize;
        let shift = |d: u64| (d / stride).min(count as u64) as usize;
        let (a, b) = (shift(l), shift(r));
        // An edge at least count long always goes straight to a leaf.
        // The other edges only read the following width entries.
        let distance = |d: usize| if d < count { d } else { 1 };
        let width = distance(a).max(distance(b)).next_power_of_two();
        // Add and subtract grow by at most one bit per level.
        // Products are checked separately at every join.
        let bits = if self.op == Arithmetic::Mul {
            4096
        } else {
            64 + height
        };
        if width > 4096 || width * bits > 1 << 24 {
            return None;
        }
        let mask = width - 1;
        let step = if arg > stop {
            -(stride as i64)
        } else {
            stride as i64
        };
        let mut row = SmallVec::<[T; 4]>::new();
        row.try_reserve_exact(width).ok()?;
        row.resize_with(width, T::default);
        let (near, far) = (a.min(b), a.max(b));
        // Seed the suffix with all direct leaves. Equal shifts read a
        // single cell twice, so retain both values in that case too.
        let interior = if a == b { 0 } else { count - far };
        for i in (interior..count).rev() {
            // The last internal point lies between arg and stop.
            // The shifts and bound are i32 and count is bounded above.
            let x = arg + step * i as i64;
            let child = |d: usize, delta: i64| {
                if i + d < count {
                    row[(i + d) & mask].clone()
                } else {
                    T::from(self.leaf.unwrap_or(x + delta))
                }
            };
            let z = combine(child(a, self.first), &child(b, self.second), false)?;
            row[i & mask] = z;
        }
        for i in (0..interior).rev() {
            // No earlier parent can read i+far. The other child has
            // a different slot since 0 < near < far <= width.
            let last = std::mem::take(&mut row[(i + far) & mask]);
            let z = combine(last, &row[(i + near) & mask], a < b)?;
            row[i & mask] = z;
        }
        Some(std::mem::take(&mut row[0]))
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
    fn signed_bounds_and_leaves_remain_constants() {
        let b = compiled(
            r#"my g n =
    if n > -3: -7
    else: g(n+2) + g(n+11)
say: g (-6)"#,
        );
        assert_eq!(b.run(-6, Arithmetic::Greater, false, -3, 2), Some(-21));
        assert_eq!(b.run(-6, Arithmetic::Greater, false, -3, 1), None);
        assert_eq!(b.leaf, Some(-7));
    }

    #[test]
    fn exact_constants_do_not_change_the_wider_and_floating_negations() {
        let source = r#"say (-0.0)
say (-2147483648)
say (-9223372036854775808)
say (-9223372036854775809)
say (-(-23))"#;
        let program = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(source.into(), None)
            .unwrap();
        let expected = b"-0.0\n-2147483648\n-9223372036854775808\n-9223372036854775809\n23\n";
        assert_eq!(program.run(128).unwrap(), expected);
        assert_eq!(program.observe(128).unwrap().0, expected);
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
