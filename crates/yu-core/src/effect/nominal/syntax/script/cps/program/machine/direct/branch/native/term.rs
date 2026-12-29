use super::{Arithmetic, BigInt, power};

// Both widths use the same lattice and depth charges. A failed checked
// join can restart in arbitrary precision with the original operands.
pub(super) trait Term: From<i64> + Default + Clone {
    fn join(self, op: Arithmetic, y: &Self, reverse: bool) -> Option<Self>;

    fn long(
        _op: Arithmetic,
        _a: usize,
        _b: usize,
        _n: usize,
        _initial: impl Fn(usize) -> i64,
    ) -> Option<Self> {
        None
    }
}

impl Term for i64 {
    #[inline]
    fn join(self, op: Arithmetic, &y: &Self, reverse: bool) -> Option<Self> {
        match op {
            Arithmetic::Add => self.checked_add(y),
            Arithmetic::Sub if reverse => y.checked_sub(self),
            Arithmetic::Sub => self.checked_sub(y),
            Arithmetic::Mul => self.checked_mul(y),
            _ => unreachable!(),
        }
    }
}

impl Term for BigInt {
    fn join(self, op: Arithmetic, y: &Self, reverse: bool) -> Option<Self> {
        let z = match op {
            Arithmetic::Add => self + y,
            Arithmetic::Sub if reverse => y - self,
            Arithmetic::Sub => self - y,
            Arithmetic::Mul => self * y,
            _ => unreachable!(),
        };
        (op != Arithmetic::Mul || z.bits() <= 4096).then_some(z)
    }

    fn long(
        op: Arithmetic,
        a: usize,
        b: usize,
        n: usize,
        initial: impl Fn(usize) -> i64,
    ) -> Option<Self> {
        let d = a.max(b);
        if d > power::MAX_ORDER || n < 512 * d || op == Arithmetic::Mul {
            return None;
        }
        Some(power::at(a, b, op == Arithmetic::Sub, n, initial))
    }
}
