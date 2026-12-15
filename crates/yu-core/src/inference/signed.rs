//! §7.3 and §10.3. A weight is relative to its lexical boundaries.
//! Only a request with every coordinate zero is visible locally.
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize, Serialize)]
pub struct Mark {
    pub parent: u64,
    pub op: u64,
    pub weight: Vec<i64>,
}

impl Mark {
    pub(crate) fn visible(&self) -> bool {
        self.weight.iter().all(|&w| w == 0)
    }

    /// A new coordinate cannot cancel protection from another scope.
    #[cfg(feature = "syntax")]
    pub(crate) fn protect(&self, allowed: bool) -> Self {
        let mut weight = Vec::with_capacity(self.weight.len() + 1);
        weight.push(i64::from(!allowed));
        weight.extend_from_slice(&self.weight);
        Self { weight, ..*self }
    }

    /// Discharge this boundary only when subtraction leaves zero.
    /// A mismatched boundary must never erase a nonzero coordinate.
    #[cfg(feature = "syntax")]
    pub(crate) fn release(&self, allowed: bool) -> Option<Self> {
        let (&w, outer) = self.weight.split_first()?;
        (w == i64::from(!allowed)).then(|| Self {
            weight: outer.to_vec(),
            ..*self
        })
    }
}

#[cfg(all(test, feature = "syntax"))]
mod tests {
    use super::*;

    #[test]
    fn discharge_matches_one_boundary_and_preserves_the_outer_signs() {
        let m = Mark {
            parent: 1,
            op: 2,
            weight: vec![-1],
        };
        let inner = m.protect(false);
        assert_eq!(inner.weight, [1, -1]);
        assert!(!inner.visible());
        assert_eq!(inner.release(true), None);
        assert_eq!(inner.release(false), Some(m.clone()));
        let open = inner.protect(true);
        assert!(!open.visible());
        assert_eq!(open.release(true), Some(inner));
        assert_eq!(m.release(false), None);
    }
}
