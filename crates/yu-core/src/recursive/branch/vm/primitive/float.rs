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
        let y = if self.arity() == 2 { arg(1)? } else { x };
        Some(self.function()(x, y))
    }

    pub(crate) fn arity(self) -> usize {
        self.signature().0.len()
    }

    // All entry points use the platform C ABI. A unary operation
    // ignores the second argument. The native emitter can therefore
    // use the same signature and the same result bits as the VM.
    pub(crate) fn function(self) -> extern "C" fn(f64, f64) -> f64 {
        macro_rules! entry {
            ($x:ident, $y:pat_param, $e:expr) => {{
                extern "C" fn eval($x: f64, $y: f64) -> f64 {
                    let value = $e;
                    // Invalid operations can produce NaNs with a
                    // target-specific sign or payload.
                    if value.is_nan() { f64::NAN } else { value }
                }
                eval
            }};
        }
        match self {
            Self::Sqrt => entry!(x, _, libm::sqrt(x)),
            Self::Exp => entry!(x, _, libm::exp(x)),
            Self::Ln => entry!(x, _, libm::log(x)),
            Self::Pow => entry!(x, y, libm::pow(x, y)),
            Self::Sin => entry!(x, _, libm::sin(x)),
            Self::Cos => entry!(x, _, libm::cos(x)),
            Self::Tan => entry!(x, _, libm::tan(x)),
            Self::Atan2 => entry!(x, y, libm::atan2(x, y)),
            Self::Abs => entry!(x, _, libm::fabs(x)),
            Self::Floor => entry!(x, _, libm::floor(x)),
            Self::Ceil => entry!(x, _, libm::ceil(x)),
            Self::Round => entry!(x, _, libm::roundeven(x)),
        }
    }
}
