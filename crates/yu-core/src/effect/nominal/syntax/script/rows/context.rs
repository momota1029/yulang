//! The typed test projection of ScriptContextSource. The same verified
//! declaration supplies the operands of the VM test image and Lean terms.
use super::Key;
use std::fmt;

#[derive(Debug)]
pub(super) struct Report {
    pub graph: Box<str>,
    pub allowed: Vec<u64>,
    pub keys: Vec<Key>,
    pub target: Key,
    pub expr: Shots,
    pub value: Scalar,
}

#[derive(Debug)]
pub(super) enum Shots {
    Install(u64, Scalar),
    Add(Box<Shots>, Box<Shots>),
}

#[derive(Debug)]
pub(super) enum Scalar {
    Lit(u64),
    Hole,
    Add(Box<Scalar>, Box<Scalar>),
    Mul(Box<Scalar>, Box<Scalar>),
}

impl fmt::Display for Report {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "⟨{},{:?},{:?},{},{}⟩",
            self.graph, self.allowed, self.target, self.expr, self.value
        )
    }
}

impl fmt::Display for Scalar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lit(n) => write!(f, "(.lit {n})"),
            Self::Hole => f.write_str(".state"),
            Self::Add(a, b) => write!(f, "(.add {a} {b})"),
            Self::Mul(a, b) => write!(f, "(.mul {a} {b})"),
        }
    }
}

impl fmt::Display for Shots {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Install(n, after) => write!(f, "(.install {n} {after})"),
            Self::Add(a, b) => write!(f, "(.add {a} {b})"),
        }
    }
}
