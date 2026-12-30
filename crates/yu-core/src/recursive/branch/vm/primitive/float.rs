//! Strict binary64 operations. Both execution engines use the same
//! bundled implementation and the same argument order (receiver first).
use super::Base;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum Method {
    Sqrt,
    Exp,
    Ln,
    Pow,
    Sin,
    Cos,
    Tan,
    Atan2,
    Abs,
    Floor,
    Ceil,
    Round,
}

impl Method {
    pub(super) fn resolve(name: &str) -> Option<Self> {
        Some(match name {
            "sqrt" => Self::Sqrt,
            "exp" => Self::Exp,
            "ln" => Self::Ln,
            "pow" => Self::Pow,
            "sin" => Self::Sin,
            "cos" => Self::Cos,
            "tan" => Self::Tan,
            "atan2" => Self::Atan2,
            "abs" => Self::Abs,
            "floor" => Self::Floor,
            "ceil" => Self::Ceil,
            "round" => Self::Round,
            _ => return None,
        })
    }

    pub(super) fn signature(self) -> (&'static [Base], &'static [Base]) {
        use Base::Float;
        match self {
            Self::Pow | Self::Atan2 => (&[Float, Float], &[Float]),
            _ => (&[Float], &[Float]),
        }
    }

    pub(crate) fn run(self, arg: impl Fn(usize) -> Option<f64>) -> Option<f64> {
        let x = arg(0)?;
        let y = match self {
            Self::Sqrt => libm::sqrt(x),
            Self::Exp => libm::exp(x),
            Self::Ln => libm::log(x),
            Self::Pow => libm::pow(x, arg(1)?),
            Self::Sin => libm::sin(x),
            Self::Cos => libm::cos(x),
            Self::Tan => libm::tan(x),
            Self::Atan2 => libm::atan2(x, arg(1)?),
            Self::Abs => libm::fabs(x),
            Self::Floor => libm::floor(x),
            Self::Ceil => libm::ceil(x),
            Self::Round => libm::roundeven(x),
        };
        // Invalid operations can produce NaNs with a target-specific
        // sign or payload. Keep the externally observable bits stable.
        Some(if y.is_nan() { f64::NAN } else { y })
    }
}
