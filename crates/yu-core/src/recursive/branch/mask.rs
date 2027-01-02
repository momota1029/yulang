//! Abstract values used by both specialization and the image verifier.
//! The scalar never mask is also the join identity of a dead branch.
use super::{Base, Entry, Union, image::Layouts, infer::Profile};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Nominal {
    pub owner: usize,
    pub columns: Vec<Union>,
}

#[derive(Clone)]
pub(super) enum Mask {
    Scalar(Union),
    Named(Nominal),
}

impl From<Union> for Mask {
    fn from(u: Union) -> Self {
        Self::Scalar(u)
    }
}

impl Mask {
    pub fn scalar(self) -> Option<Union> {
        match self {
            Self::Scalar(u) => Some(u),
            _ => None,
        }
    }

    pub fn join(&mut self, other: &Self) -> Option<()> {
        match (self, other) {
            (_, Self::Scalar(Union::NEVER)) => {}
            (slot @ Self::Scalar(Union::NEVER), _) => *slot = other.clone(),
            (Self::Scalar(a), Self::Scalar(b)) => *a = a.join(*b),
            (Self::Named(a), Self::Named(b))
                if a.owner == b.owner && a.columns.len() == b.columns.len() =>
            {
                for (x, y) in a.columns.iter_mut().zip(&b.columns) {
                    *x = x.join(*y);
                }
            }
            _ => return None,
        }
        Some(())
    }

    pub fn subset(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Scalar(Union::NEVER), _) => true,
            (Self::Scalar(x), Self::Scalar(y)) => x.subset(*y),
            (Self::Named(x), Self::Named(y)) => {
                x.owner == y.owner
                    && x.columns.len() == y.columns.len()
                    && x.columns.iter().zip(&y.columns).all(|(a, b)| a.subset(*b))
            }
            _ => false,
        }
    }

    pub fn make(layouts: &Layouts, owner: usize, tag: usize, arg: Union) -> Option<Self> {
        let layout = layouts.get(&owner)?;
        let (_, j) = layout.variants.get(tag)?;
        if *j == 0 && !arg.subset(Union::atom(Base::Bool)) {
            return None;
        }
        let mut columns = vec![Union::NEVER; layout.width()];
        *columns.get_mut(*j)? = arg;
        Some(Self::Named(Nominal { owner, columns }))
    }

    pub fn dispatch(
        &self,
        layouts: &Layouts,
        owner: usize,
        start: usize,
        count: usize,
        call: &mut impl FnMut(usize, Union) -> Option<Self>,
    ) -> Option<Self> {
        let layout = layouts.get(&owner)?;
        if count != layout.variants.len() {
            return None;
        }
        let columns = match self {
            Self::Scalar(Union::NEVER) => None,
            Self::Named(n) if n.owner == owner => Some(&n.columns),
            _ => return None,
        };
        let mut out = Self::Scalar(Union::NEVER);
        for (tag, (_, j)) in layout.variants.iter().enumerate() {
            let arg = match (j, columns) {
                (0, _) => Union::atom(Base::Bool),
                (_, None) => Union::NEVER,
                (_, Some(cols)) => *cols.get(*j)?,
            };
            out.join(&call(start.checked_add(tag)?, arg)?)?;
        }
        Some(out)
    }

    pub fn entry(self, calls: Vec<usize>) -> Entry {
        let (returns, nominal) = match self {
            Self::Scalar(x) => (x, None),
            Self::Named(x) => (Union::NEVER, Some(x)),
        };
        Entry {
            returns,
            nominal,
            calls,
        }
    }
}

impl Entry {
    pub(super) fn mask(&self) -> Mask {
        match &self.nominal {
            None => Mask::Scalar(self.returns),
            Some(n) => Mask::Named(n.clone()),
        }
    }

    pub(super) fn valid(&self, layouts: &Layouts) -> bool {
        match &self.nominal {
            None => self.returns.subset(Union::ALL),
            Some(n) => {
                self.returns == Union::NEVER
                    && layouts
                        .get(&n.owner)
                        .is_some_and(|d| n.columns.len() == d.width())
                    && n.columns[0].subset(Union::atom(Base::Bool))
                    && n.columns.iter().all(|x| x.subset(Union::ALL))
            }
        }
    }
}

impl Profile {
    pub(super) fn apply(&self, arg: Union) -> Option<Mask> {
        match self {
            Self::Named(owner, signatures) => {
                let columns = signatures
                    .iter()
                    .map(|s| s.apply(arg))
                    .collect::<Option<_>>()?;
                Some(Mask::Named(Nominal {
                    owner: *owner,
                    columns,
                }))
            }
            Self::Scalar(s) | Self::Bottom(s) => Some(Mask::Scalar(s.apply(arg)?)),
        }
    }
}
