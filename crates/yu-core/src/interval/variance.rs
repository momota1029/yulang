//! Constructor transfers with unchanged parameters (§4b.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variance {
    Covariant,
    Contravariant,
    Invariant,
    Unused,
}

impl Variance {
    pub fn directions(mode: Option<Self>) -> (bool, bool) {
        match mode.unwrap_or(Self::Invariant) {
            Self::Covariant => (true, false),
            Self::Contravariant => (false, true),
            Self::Invariant => (true, true),
            Self::Unused => (false, false),
        }
    }
}

/// A row parameter cannot be exchanged for a value parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Parameter {
    Value(Variance),
    Row(Variance),
}

/// §4b.1, ArrayVariance.permits_iff. This never discovers a new edge.
pub fn permits(edge: bool, source: &[Parameter], target: &[Parameter]) -> bool {
    edge && source == target
}
