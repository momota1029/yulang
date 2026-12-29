//! A strict unary branch with a leaf and an integer join. Prove the
//! entire call tree fits before entering native code. Rejection consumes
//! no instructions, even when a late join could need wider arithmetic.
use super::*;

pub(super) struct Body {
    leaf: Option<i64>,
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
        // Bound native stack usage independently of the script's depth.
        // The machine has already charged the outer call.
        if height == 0 || height > 64 || height as usize * self.cost > remaining {
            return None;
        }

        // Internal arguments lie between arg and stop. Leaves may
        // overshoot stop by at most the larger (signed i32) stride
        // minus one. Even that endpoint is well within i64.
        let overshoot = self.first.abs().max(self.second.abs()) - 1;
        let mut magnitude = self.leaf.map_or(stop.abs() + overshoot, i64::abs);
        for _ in 0..height {
            magnitude = match self.op {
                Arithmetic::Mul => magnitude.checked_mul(magnitude)?,
                _ => magnitude.checked_add(magnitude)?,
            };
        }
        Some(match self.op {
            Arithmetic::Add => self.tree(arg, stop, |x, y| x + y),
            Arithmetic::Sub => self.tree(arg, stop, |x, y| x - y),
            Arithmetic::Mul => self.tree(arg, stop, |x, y| x * y),
            _ => unreachable!(),
        })
    }

    fn tree(&self, n: i64, stop: i64, join: impl Fn(i64, i64) -> i64 + Copy) -> i64 {
        if n > stop {
            self.node::<true>(n, stop, join)
        } else {
            self.node::<false>(n, stop, join)
        }
    }

    // Dispatch comparison and arithmetic once, outside recursion.
    // Inline both leaves. Non-leaf calls follow source evaluation order.
    fn node<const DOWN: bool>(
        &self,
        n: i64,
        stop: i64,
        join: impl Fn(i64, i64) -> i64 + Copy,
    ) -> i64 {
        let child = |x| {
            let done = if DOWN { x <= stop } else { x >= stop };
            if done {
                self.leaf.unwrap_or(x)
            } else {
                self.node::<DOWN>(x, stop, join)
            }
        };
        join(child(n + self.first), child(n + self.second))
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
