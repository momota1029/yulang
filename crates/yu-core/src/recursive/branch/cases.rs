//! Resolve enum patterns once, specialize the interval centers at each use.
//! The case result can flow anywhere a scalar expression is accepted.
//! See Fresh.Interval.UnionFlow.Cases.Site.
use super::Expr;
use crate::effect::nominal::{Decl, Error, Key};
use serde::{Deserialize, Serialize};
use std::{collections::HashMap, sync::Arc};

/// Declaration-order parameter positions. Port zero carries the private
/// bit for nullary constructors. Names are for output only.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Layout {
    pub owner: usize,
    pub name: String,
    pub parameters: Vec<String>,
    pub variants: Vec<(String, usize)>,
}

impl Layout {
    pub(super) fn valid(&self) -> bool {
        !self.variants.is_empty()
            && self
                .variants
                .iter()
                .all(|(_, j)| *j <= self.parameters.len())
    }

    pub(super) fn width(&self) -> usize {
        1 + self.parameters.len()
    }
}

#[derive(Debug)]
pub struct Plan {
    owner: usize,
    pub(super) arity: usize,
    pub(super) first: Vec<Arm>,
    pub(super) rows: Vec<Arm>,
    pub(super) width: usize,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Arm {
    pub target: usize,
    pub slot: usize,
    pub port: usize,
    pub nullary: bool,
}

#[derive(Clone, Debug)]
pub enum Input<A> {
    Make(Key, Option<Expr<A>>),
    Value(Arc<Layout>, Expr<A>),
    Branch(Expr<A>, Box<Input<A>>, Box<Input<A>>),
}

impl Plan {
    /// The first matching row runs. All rows constrain the instance.
    /// Compact the parameter numbers to avoid allocating phantom slots.
    pub fn resolve(
        decl: &Decl,
        rows: impl IntoIterator<Item = (Key, usize)>,
    ) -> Result<Self, Error> {
        let mut first = vec![None; decl.layout.len()];
        let mut uses = Vec::new();
        let mut params = HashMap::new();
        for (key, target) in rows {
            let param = decl.field(key)?;
            if let Some(i) = param
                && i >= decl.arity
            {
                return Err(Error::InvalidParameter(i));
            }
            let next = params.len();
            let arm = Arm {
                target,
                slot: *params.entry(param).or_insert(next),
                port: param.map_or(0, |i| i + 1),
                nullary: param.is_none(),
            };
            first[key.tag].get_or_insert(arm);
            uses.push(arm);
        }
        let owner = decl.owner;
        let first = first
            .into_iter()
            .enumerate()
            .map(|(tag, arm)| arm.ok_or(Error::Missing(Key { owner, tag })))
            .collect::<Result<_, _>>()?;
        Ok(Self {
            owner,
            arity: decl.arity,
            first,
            rows: uses,
            width: params.len(),
        })
    }

    pub(super) fn select(&self, key: Key, has_value: bool) -> Result<Arm, Error> {
        let arm = self
            .first
            .get(key.tag)
            .filter(|_| self.owner == key.owner)
            .ok_or(Error::Unknown(key))?;
        if arm.nullary == has_value {
            return Err(Error::Arity(key));
        }
        Ok(*arm)
    }

    pub fn owner(&self) -> usize {
        self.owner
    }

    pub fn targets(&self) -> impl Iterator<Item = usize> + '_ {
        self.rows.iter().map(|r| r.target)
    }

    #[cfg(feature = "syntax")]
    pub(crate) fn payloads(&self) -> impl Iterator<Item = (usize, Option<usize>)> + '_ {
        // Port zero holds the private discriminant. The other ports
        // follow declaration order, unlike compact dispatch slots.
        self.rows.iter().map(|r| (r.target, r.port.checked_sub(1)))
    }
}

impl<A> Input<A> {
    pub fn try_map<B, E>(
        &self,
        convert: &mut impl FnMut(&Expr<A>) -> Result<Expr<B>, E>,
    ) -> Result<Input<B>, E> {
        Ok(match self {
            Self::Make(key, value) => Input::Make(*key, value.as_ref().map(convert).transpose()?),
            Self::Value(layout, e) => Input::Value(layout.clone(), convert(e)?),
            Self::Branch(test, yes, no) => Input::Branch(
                convert(test)?,
                Box::new(yes.try_map(convert)?),
                Box::new(no.try_map(convert)?),
            ),
        })
    }
}
