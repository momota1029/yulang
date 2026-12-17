//! Shared exact scalar representation for branch and list programs.
#[cfg(test)]
mod checks;
mod round;

use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use std::{fmt, sync::Arc};

/// Always reduced with a positive denominator, including on image reload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rational(pub(crate) Arc<BigRational>);

impl Rational {
    pub fn new(n: BigInt, d: BigInt) -> Option<Self> {
        (!d.is_zero()).then(|| Self(Arc::new(BigRational::new(n, d))))
    }

    pub fn from_integer(n: BigInt) -> Self {
        Self(Arc::new(BigRational::from_integer(n)))
    }

    pub fn to_f64(&self) -> f64 {
        round::convert(self.0.numer(), self.0.denom().magnitude())
    }

    pub(crate) fn integer_float(n: &BigInt) -> f64 {
        round::convert(n, &BigUint::ONE)
    }

    pub fn parts(&self) -> (&BigInt, &BigInt) {
        (self.0.numer(), self.0.denom())
    }
}

impl Serialize for Rational {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let (n, d) = self.parts();
        [n.to_string(), d.to_string()].serialize(s)
    }
}

impl<'de> Deserialize<'de> for Rational {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        use serde::de::Error;
        let [n, d] = <[String; 2]>::deserialize(d)?;
        let q = Self::new(
            n.parse().map_err(D::Error::custom)?,
            d.parse().map_err(D::Error::custom)?,
        )
        .ok_or_else(|| D::Error::custom("zero denominator"))?;
        let (num, den) = q.parts();
        if num.to_string() != n || den.to_string() != d {
            return Err(D::Error::custom("noncanonical rational"));
        }
        Ok(q)
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (n, d) = self.parts();
        write!(f, "{n}/{d}")
    }
}
