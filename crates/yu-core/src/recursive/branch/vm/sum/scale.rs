//! A product between one input element and an invariant binary64 factor.
//! The enclosing loop checks all writes to slots preceding its index.
use super::*;
use lists::{List, sum::Column};
use row::{Binary, Element};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Weight {
    Literal(u64),
    Cell(usize),
}

#[derive(Clone)]
pub(super) struct Scale {
    pub(super) weight: Weight,
    pub(super) left: bool,
}

impl Check<'_> {
    pub(super) fn scale(&self, result: usize, item: usize, index: usize) -> Option<Scale> {
        let [x, y, I::Op(Op::Real(Arithmetic::Mul)), I::Return] = self.code(result)? else {
            return None;
        };
        let (factor, left) = match (x, y) {
            (k, I::Capture(i)) if *i == item => (k, true),
            (I::Capture(i), k) if *i == item => (k, false),
            _ => return None,
        };
        let weight = match factor {
            I::Push(Value::Float(bits)) => Weight::Literal(*bits),
            I::Capture(i) if *i < index && self.typed(*i, Base::Float) => Weight::Cell(*i),
            _ => return None,
        };
        Some(Scale { weight, left })
    }
}

impl Weight {
    pub(super) fn read(self, cells: &[Slot]) -> Option<f64> {
        match self {
            Self::Literal(bits) => Some(f64::from_bits(bits)),
            Self::Cell(i) => cells.get(i)?.atom()?.value.real(),
        }
    }
}

impl Scale {
    // ScaleMap.tail_eq from the empty array, or ScaleMap.seeded_eq.
    // A separately evaluated seed need not equal the first product.
    // No writes are visible to the VM until the complete result is ready.
    pub(super) fn collect(
        &self,
        input: Column<'_>,
        seed: Option<&Value>,
        cells: &[Slot],
    ) -> Option<List> {
        let Column::Float(xs) = input else {
            return None;
        };
        let k = self.weight.read(cells)?;
        let mut out = Vec::new();
        out.try_reserve_exact(xs.len()).ok()?;
        if let Some(seed) = seed {
            out.push(f64::literal(seed)?);
        }
        for &x in xs.get(out.len()..)? {
            let (a, b) = if self.left { (k, x) } else { (x, k) };
            out.push(f64::apply(Binary::Mul, a, b)?);
        }
        #[cfg(test)]
        RUNS.set(RUNS.get() + 1);
        Some(List::floats(out))
    }
}

#[cfg(test)]
thread_local! {
    static RUNS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
impl Step {
    pub(crate) fn test_scale_runs<T>(run: impl FnOnce() -> T) -> (T, usize) {
        let before = RUNS.get();
        let result = run();
        (result, RUNS.get() - before)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fatal::Exit;

    #[test]
    fn signed_zero_overflow_and_nan_match_the_scalar_operation_bit_for_bit() {
        let values = [
            42.0,
            -0.0,
            0.0,
            f64::from_bits(1),
            1.0,
            -2.0,
            f64::MAX,
            f64::INFINITY,
            -f64::NAN,
        ];
        for k in [-0.0, -2.0, f64::MAX, f64::INFINITY, f64::NAN] {
            for left in [true, false] {
                let plan = Scale {
                    weight: Weight::Literal(k.to_bits()),
                    left,
                };
                for seed in [None, Some(Value::float(-0.0))] {
                    let out = plan
                        .collect(Column::Float(&values), seed.as_ref(), &[])
                        .unwrap();
                    let actual = out.as_floats().unwrap();
                    assert_eq!(actual.len(), values.len());
                    if seed.is_some() {
                        assert_eq!(actual[0].to_bits(), (-0.0_f64).to_bits());
                    }
                    for (&x, &y) in values
                        .iter()
                        .zip(actual.iter())
                        .skip(usize::from(seed.is_some()))
                    {
                        let (a, b) = if left { (k, x) } else { (x, k) };
                        let Some(Exit::Return(Value::Float(bits))) =
                            Op::Real(Arithmetic::Mul).borrowed(&Value::float(a), &Value::float(b))
                        else {
                            panic!("scalar product")
                        };
                        assert_eq!(y.to_bits(), bits);
                    }
                }
            }
        }
    }
}
