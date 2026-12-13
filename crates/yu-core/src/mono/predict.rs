//! Discover uniquely determined scalar signatures before search.
//! Only shapes justified by the typed source are propagated. The
//! final check is essential even for a fully determined route.

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

use super::{Entry, Scalar, Value, search};

/// Shape-relevant operations in client source order. Calls and applications
/// of record functions bind an unknown result, shadowing any previous one.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub enum Statement {
    Let(u64, Expression),
    Unknown(u64),
    Invoke(u64, u64, Expression),
}

/// The resolved addition operation produces Int and zero tests produce
/// Bool. Their operands are validated in the final client check.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub enum Expression {
    Literal(Value),
    Var(u64),
    Add(Box<Expression>, Box<Expression>),
    Zero(Box<Expression>),
    Bind(u64, Box<Expression>, Box<Expression>),
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
pub enum Prediction {
    Impossible,
    Fixed(Vec<Entry>),
    Ambiguous,
}

/// Probe each signature at most once per distinct callee. A positive
/// singleton answer only rules a signature in for further checking.
/// `singleton` must accept every entry of every valid route.
pub fn predict(body: &[Statement], mut singleton: impl FnMut(Entry) -> bool) -> Prediction {
    let mut profiles = HashMap::new();
    let mut facts = HashMap::new();
    let mut route = Vec::new();
    for stmt in body {
        let (name, shape) = match stmt {
            Statement::Let(name, rhs) => (name, rhs.shape(&mut facts)),
            Statement::Unknown(name) => (name, None),
            Statement::Invoke(name, callee, arg) => {
                let profile = profiles
                    .entry(*callee)
                    .or_insert_with(|| Profile::query(*callee, &mut singleton));
                let mut choices = profile.matching(*callee, arg.shape(&mut facts));
                let Some(entry) = choices.next() else {
                    return Prediction::Impossible;
                };
                if choices.next().is_some() {
                    return Prediction::Ambiguous;
                }
                route.push(entry);
                (name, Some(entry.parts().2))
            }
        };
        assign(&mut facts, *name, shape);
    }
    Prediction::Fixed(route)
}

/// Use the single candidate when all calls are forced. On ambiguity
/// fall back to [search::first], with the same solver contracts.
pub fn select<W>(
    body: &[Statement],
    singleton: impl FnMut(Entry) -> bool,
    available: impl FnMut(&[Entry]) -> bool,
    mut attempt: impl FnMut(&[Entry]) -> Option<W>,
) -> Option<(Vec<Entry>, W)> {
    match predict(body, singleton) {
        Prediction::Impossible => None,
        Prediction::Fixed(route) => attempt(&route).map(|witness| (route, witness)),
        Prediction::Ambiguous => {
            let calls: Vec<_> = body
                .iter()
                .filter_map(|s| match s {
                    Statement::Invoke(_, i, _) => Some(*i),
                    _ => None,
                })
                .collect();
            search::first(&calls, available, attempt)
        }
    }
}

pub(super) struct Profile([bool; 4]);

impl Profile {
    fn signatures(i: u64) -> [Entry; 4] {
        use Entry::{BoolBool, BoolInt, IntBool, IntInt};
        [IntInt(i), IntBool(i), BoolInt(i), BoolBool(i)]
    }

    pub(super) fn query(i: u64, singleton: impl FnMut(Entry) -> bool) -> Self {
        Self(Self::signatures(i).map(singleton))
    }

    pub(super) fn matching(&self, i: u64, input: Option<Scalar>) -> impl Iterator<Item = Entry> {
        Self::signatures(i)
            .into_iter()
            .zip(self.0)
            .filter_map(move |(s, enabled)| {
                (enabled && input.is_none_or(|kind| kind == s.parts().1)).then_some(s)
            })
    }
}

fn assign(facts: &mut HashMap<u64, Scalar>, name: u64, shape: Option<Scalar>) -> Option<Scalar> {
    match shape {
        Some(ty) => facts.insert(name, ty),
        None => facts.remove(&name),
    }
}

impl Expression {
    fn shape(&self, facts: &mut HashMap<u64, Scalar>) -> Option<Scalar> {
        match self {
            Self::Literal(v) => Some(v.scalar()),
            Self::Add(..) => Some(Scalar::Int),
            Self::Zero(_) => Some(Scalar::Bool),
            Self::Var(name) => facts.get(name).copied(),
            Self::Bind(name, rhs, body) => {
                let ty = rhs.shape(facts);
                let old = assign(facts, *name, ty);
                let result = body.shape(facts);
                assign(facts, *name, old);
                result
            }
        }
    }
}
