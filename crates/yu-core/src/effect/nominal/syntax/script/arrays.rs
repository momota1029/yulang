//! §4b.1. The edge is independent of the declaration metadata. Ordinary
//! casts with a checked body never consult this gate.
use super::{Check, Data, Node, Step, identifier, mismatch};
use crate::recursive::branch::lists::Op;
use rustc_hash::{FxHashMap, FxHashSet};

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Container {
    List,
    Array,
    Literal,
    Vector,
    Matrix,
}

pub(super) use crate::interval::variance::Variance;
#[cfg(test)]
use crate::interval::variance::{Parameter, permits};

impl Container {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::List => "list",
            Self::Array | Self::Literal => "array",
            Self::Vector => "vec",
            Self::Matrix => "mat",
        }
    }

    pub(super) fn numeric(self) -> bool {
        matches!(self, Self::Vector | Self::Matrix)
    }

    pub(super) fn head(self) -> Self {
        if self == Self::Literal {
            Self::Array
        } else {
            self
        }
    }

    pub(super) fn mode(self) -> Option<Variance> {
        match self {
            Self::Literal => None,
            Self::Array | Self::List | Self::Vector | Self::Matrix => Some(Variance::Invariant),
        }
    }

    /// Join producer heads (ArrayVariance.join_le). Math types have no
    /// sequence supertype. A concrete array discharges a literal head.
    pub(super) fn join(self, other: Self) -> Option<Self> {
        if self == other {
            Some(self)
        } else if self.numeric() || other.numeric() {
            None
        } else if self.head() == other.head() {
            Some(Self::Array)
        } else {
            Some(Self::List)
        }
    }

    // Pairwise oracle for the two directed sequence passes.
    #[cfg(test)]
    pub(super) fn accepts(self, source: Self) -> bool {
        let a = source.head();
        let b = self.head();
        permits(
            a == b || (a == Self::Array && b == Self::List),
            &[Parameter::Value(a.mode().unwrap())],
            &[Parameter::Value(b.mode().unwrap())],
        )
    }
}

#[test]
fn unknown_requires_both_directions_and_never_grants_an_edge() {
    use Parameter::{Row, Value};
    use Variance::*;
    assert!(!permits(true, &[Row(Invariant)], &[Value(Invariant)]));
    assert_eq!(Variance::directions(None), (true, true));
    assert_eq!(Variance::directions(Some(Unused)), (false, false));
    assert!(!permits(
        true,
        &[Value(Covariant), Value(Invariant)],
        &[Value(Contravariant), Value(Invariant)]
    ));
    assert!(!permits(true, &[Value(Unused)], &[]));
    assert!(!permits(false, &[Value(Invariant)], &[Value(Invariant)]));
    assert!(Container::List.accepts(Container::Literal));
    assert!(!Container::Array.accepts(Container::List));
}

/// Top-level mutable cells can have several writes outside a public
/// scheme. Check the same one-way rule on their resolved transfers.
/// A spread builds a new array, so the walk ends at Flatten.
#[derive(Default)]
pub(super) struct Uses {
    arrays: Vec<(usize, Node)>,
    lists: FxHashSet<usize>,
}

impl Uses {
    pub(super) fn is_empty(&self) -> bool {
        self.arrays.is_empty() && self.lists.is_empty()
    }

    pub(super) fn sequence_register(data: &Data) -> Option<usize> {
        match data {
            Data::Sequence(i) => Some(*i),
            Data::Columns(cols) if !cols.is_empty() => Some(cols[0]),
            _ => None,
        }
    }

    // Whole-list copies of a packet array may repack every element.
    // Its length slot still has an ordinary Set edge from the source,
    // including across a snapshot. Slices compute a new length.
    fn head_register(data: &Data) -> Option<usize> {
        match data {
            Data::Segments(parts) => Some(parts.last()?.end),
            _ => Self::sequence_register(data),
        }
    }

    pub(super) fn observe(&mut self, id: usize, site: Node, supplied_list: bool, required: bool) {
        if required {
            self.arrays.push((id, site));
        }
        if supplied_list {
            self.lists.insert(id);
        }
    }

    pub(super) fn retain_list_view(&mut self, data: &Data) {
        if let Some(id) = Self::head_register(data) {
            self.lists.insert(id);
        }
    }

    pub(super) fn annotation(&mut self, data: &Data, ty: &Node, site: &Node, binding: bool) {
        let Some(id) = Self::head_register(data) else {
            return;
        };
        match identifier(ty).as_deref() {
            Ok("array") => self.arrays.push((id, site.clone())),
            Ok("list" | "std") if binding => {
                self.lists.insert(id);
            }
            _ => (),
        }
    }

    pub(super) fn validate(&self, steps: &[Step]) -> Check<()> {
        if self.arrays.is_empty() {
            return Ok(());
        }
        let mut origins = FxHashMap::<usize, Vec<usize>>::default();
        let mut lists = self.lists.clone();
        for step in steps {
            match step {
                Step::Set { to, from } => origins.entry(*to).or_default().push(*from),
                Step::List(x) => match x.op {
                    Op::Alias(i) => origins.entry(x.to).or_default().push(i),
                    Op::Select { yes, no, .. } => {
                        origins.entry(x.to).or_default().extend([yes, no])
                    }
                    Op::Append(..) => {
                        lists.insert(x.to);
                    }
                    _ => (),
                },
                _ => (),
            }
        }
        let mut seen = FxHashSet::default();
        for &(id, ref site) in &self.arrays {
            let mut work = vec![id];
            while let Some(i) = work.pop() {
                if !seen.insert(i) {
                    continue;
                }
                if lists.contains(&i) {
                    return Err(mismatch(site));
                }
                if let Some(sources) = origins.get(&i) {
                    work.extend(sources)
                }
            }
        }
        Ok(())
    }
}
