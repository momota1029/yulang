//! A call with one varying item and up to three fixed integer operands.
//! Decode the same checked straight-line back edge as direct execution.
//! Neither argument changes nor partial sums escape a failed traversal.
use super::*;

pub(in super::super) struct Iteration {
    path: Path,
    args: SmallVec<[Option<i64>; 4]>,
    test: Step,
    result: u8,
}

impl Iteration {
    pub(in super::super) fn read(
        p: &Program,
        target: u32,
        root: u32,
        args: SmallVec<[Option<i64>; 4]>,
    ) -> Option<Self> {
        let f = &p.functions[target as usize];
        if !matches!(f.entry, Entry::Code)
            || f.arity != args.len()
            || f.lexical != 0
            || f.delayed != 0
            || f.erased != 0
            || f.records != 0
            || !f.lists.is_empty()
            || args.iter().all(Option::is_some)
        {
            return None;
        }
        // The enclosing fold has already charged the first call.
        // No iteration can change the depth or the controlling root.
        let mode = CallMode {
            tail: true,
            edge: Edge::Ordinary,
        };
        if f.enter(p, target, Some(root), mode) != (0, root) || root == SCALAR {
            return None;
        }
        let [Instr::Binary(dst, ..), Instr::Unless(Src::Local(i), no), ..] = p.code[f.pc..] else {
            return None;
        };
        if i != dst || dst as usize != f.arity + 1 {
            return None;
        }
        let yes = f.pc + 2;
        let (start, leaf) = if matches!(p.code.get(yes), Some(Instr::Return(_))) {
            (no, yes)
        } else {
            (yes, no)
        };
        let Instr::Return(Src::Local(k) | Src::Take(k)) = *p.code.get(leaf)? else {
            return None;
        };
        let result = k.checked_sub(1)?;
        if result as usize >= f.arity {
            return None;
        }

        let mut end = start;
        while end.checked_sub(f.pc)? <= 32 {
            match *p.code.get(end)? {
                Instr::Binary(_, Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul, ..)
                | Instr::Primitive(..) => end += 1,
                Instr::Call {
                    function: Src::Function(id),
                    tail: true,
                    edge: Edge::Ordinary,
                    ..
                } if id == target => break,
                _ => return None,
            }
        }
        let mut path = Path::read(p, f.pc, end, &[Word::Int(0); 4][..f.arity])?;
        let test = path.ops.remove(0);
        if !matches!(test.op, Op::Guard(_,take) if take == (start == yes)) {
            return None;
        }
        Some(Self {
            path,
            args,
            test,
            result: u8::try_from(result).ok()?,
        })
    }

    pub(in super::super) fn at(&mut self, x: i64) -> Option<i64> {
        let path = &mut self.path;
        for (slot, fixed) in path.values.iter_mut().zip(&self.args) {
            *slot = fixed.unwrap_or(x);
        }
        let Op::Guard(op, expected) = self.test.op else {
            return None;
        };
        // Limit work performed before falling back on an unexpectedly
        // long path. The original interpreter still owns all arguments.
        for _ in 0..1024 {
            let left = path.values[self.test.x as usize];
            let right = path.values[self.test.y as usize];
            let Word::Bit(actual) = Word::whole(left, op, right)? else {
                return None;
            };
            if actual != expected {
                return Some(path.values[self.result as usize]);
            }
            path.advance()?;
        }
        None
    }
}

impl Iteration {
    /// The index must be fixed, so every item executes the same
    /// instructions the same number of times. Each intermediate value is
    /// affine in the item. Checking both endpoints bounds the whole range.
    pub(in super::super) fn range_sum(
        &self,
        first: i64,
        len: usize,
        seed: i64,
        subtract: bool,
    ) -> Option<i64> {
        let index = self.test.x as usize;
        let start = (*self.args.get(index)?)?;
        let (series, count) =
            sum::difference::prepare(&self.path, &self.test, &self.path.ops, start)?;
        let endpoint = |x| {
            let mut args = [0; 4];
            for (dst, fixed) in args.iter_mut().zip(&self.args) {
                *dst = fixed.unwrap_or(x);
            }
            let result = series.run(&args[..self.args.len()], count)?;
            let value = i128::from(result[self.result as usize]);
            Some(if subtract { -value } else { value })
        };
        let n = u32::try_from(len).ok()?;
        let a = endpoint(first)?;
        let b = endpoint(first.checked_add(i64::from(n.checked_sub(1)?))?)?;
        let n = i128::from(n);
        let seed = i128::from(seed);
        // Check every prefix of the outer fold too, including when the
        // contributions change sign. No cancellation can hide overflow.
        i64::try_from(seed + a.min(b).min(0) * n).ok()?;
        i64::try_from(seed + a.max(b).max(0) * n).ok()?;
        (seed + (a + b) * n / 2).try_into().ok()
    }
}
