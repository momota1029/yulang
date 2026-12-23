//! Keep integer identity until the caller selects an entry. A bad value
//! outside a requested sparse rectangle must not poison the result.
use std::ops::Range;

use anyhow::{Context, Result, bail, ensure};
use hdf5::types::{IntSize, TypeDescriptor};
use hdf5::{Container, Dataset, Selection};
use ndarray::IxDyn;
use num_bigint::BigInt;

const INEXACT: &str = "integer cannot be represented exactly as binary64";

// R's arithmetic.c, R_ValueOfNA and R_IsNA. The quiet bit can change
// during transport, so inspect the low word only after checking NaN.
pub const R_NA: f64 = f64::from_bits(0x7ff0_0000_0000_0000 | 1954);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Missing {
    Na,
    Nan,
}

impl Missing {
    pub(crate) fn real(x: f64) -> Option<Self> {
        if !x.is_nan() {
            None
        } else if x.to_bits() as u32 == 1954 {
            Some(Self::Na)
        } else {
            Some(Self::Nan)
        }
    }
}

pub fn number(text: &str) -> Result<f64> {
    let text = text.trim();
    let x: f64 = text.parse().context("expected a decimal number")?;
    ensure!(x.is_finite(), "nonfinite matrix entry");
    // Decimal or exponential notation explicitly permits rounding.
    if x.abs() >= 9007199254740992.0 && !text.contains(['.', 'e', 'E']) {
        let int: BigInt = text.parse().context("expected a decimal number")?;
        ensure!(
            int.bits() - int.trailing_zeros().unwrap_or(0) <= 53,
            INEXACT
        );
    }
    Ok(x)
}

pub fn flag(data: &Dataset, name: &str) -> Result<bool> {
    if !data.attr_names()?.iter().any(|s| s == name) {
        return Ok(false);
    }
    let attr = data.attr(name)?;
    Ok(attr.size() == 1 && attr.read_raw::<f64>()? == [1.0])
}

#[derive(Clone, Copy)]
pub enum Numeric {
    Real,
    Signed { int_na: bool },
    Unsigned,
}

pub enum Values {
    Real(Vec<f64>),
    Signed(Vec<i64>, bool),
    Unsigned(Vec<u64>),
}

impl Numeric {
    pub fn of(ds: &Dataset) -> Result<Self> {
        let kind = ds.dtype()?.to_descriptor()?;
        Ok(match kind {
            TypeDescriptor::Float(_) if kind.size() <= 8 => Self::Real,
            TypeDescriptor::Integer(size) => Self::Signed {
                int_na: size == IntSize::U4 && flag(ds, "rhdf5-NA.OK")?,
            },
            TypeDescriptor::Unsigned(_) => Self::Unsigned,
            _ => bail!("expected a real or integer dataset"),
        })
    }

    pub fn read(self, ds: &Dataset, selected: impl Into<Selection>) -> Result<Values> {
        let selected = selected.into();
        fn block<T: hdf5::H5Type>(ds: &Dataset, selected: Selection) -> Result<Vec<T>> {
            let array = ds.read_slice::<T, _, IxDyn>(selected)?;
            let (data, offset) = array.into_raw_vec_and_offset();
            ensure!(
                offset.unwrap_or_default() == 0,
                "non-contiguous input block"
            );
            Ok(data)
        }
        Ok(match self {
            Self::Real => Values::Real(block(ds, selected)?),
            Self::Signed { int_na } => Values::Signed(block(ds, selected)?, int_na),
            Self::Unsigned => Values::Unsigned(block(ds, selected)?),
        })
    }
}

impl Values {
    pub fn missing(&self, index: usize) -> Option<Missing> {
        match self {
            Self::Real(xs) => Missing::real(xs[index]),
            Self::Signed(xs, true) if xs[index] == i64::from(i32::MIN) => Some(Missing::Na),
            _ => None,
        }
    }

    pub fn at(&self, index: usize) -> Result<f64> {
        let x = match self {
            Self::Real(xs) => xs[index],
            Self::Signed(xs, na) => {
                let v = xs[index];
                ensure!(!na || v != i64::from(i32::MIN), "missing R integer");
                let x = v as f64;
                ensure!(x as i128 == i128::from(v), INEXACT);
                x
            }
            Self::Unsigned(xs) => {
                let v = xs[index];
                let x = v as f64;
                // Comparing in u64 would silently accept u64::MAX by saturation.
                ensure!(x as u128 == u128::from(v), INEXACT);
                x
            }
        };
        ensure!(x.is_finite(), "nonfinite matrix entry");
        Ok(x)
    }
}

// Sparse dimensions, indices and pointers are positions, not measurements.
// Avoid HDF5's saturating signed/unsigned conversions even on errors.
pub fn integers(data: &Container, part: Option<Range<usize>>) -> Result<Vec<usize>> {
    fn read<T: hdf5::H5Type + TryInto<usize> + Copy>(
        data: &Container,
        part: Option<Range<usize>>,
    ) -> Result<Vec<usize>> {
        let xs = match part {
            Some(range) => data.read_slice_1d::<T, _>(range)?.to_vec(),
            None => data.read_raw::<T>()?,
        };
        xs.into_iter()
            .map(|x| {
                x.try_into()
                    .ok()
                    .context("expected a nonnegative integer extent or index")
            })
            .collect()
    }
    match data.dtype()?.to_descriptor()? {
        TypeDescriptor::Integer(_) => read::<i64>(data, part),
        TypeDescriptor::Unsigned(_) => read::<u64>(data, part),
        _ => bail!("expected integer extents or indices"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn integer_literals_keep_their_exact_value() {
        for s in [
            "9007199254740993",
            "-9007199254740993",
            "18446744073709551615",
        ] {
            assert!(number(s).unwrap_err().to_string().contains("exactly"));
        }
        assert_eq!(number("18446744073709551616").unwrap(), 2.0_f64.powi(64));
        assert_eq!(number(" +9007199254740993.0 ").unwrap(), 2.0_f64.powi(53));
        assert_eq!(number("-0").unwrap().to_bits(), (-0.0_f64).to_bits());
        for s in ["", "NA", "inf", "1e500", "1_000", "nan", "1.2x"] {
            assert!(number(s).is_err());
        }
    }
}
