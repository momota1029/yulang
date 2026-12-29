//! Keep a branch payload intact until a numeric use needs the joined
//! representation. Only the checker's operand masks cross this boundary.
//! In particular, a dictionary lookup's upper bound is not such a mask.
use super::{Base, Capture, Data, Facts, Node};
use crate::recursive::branch::{Expr, Union};

type Site = (Node, u32);

#[derive(Default)]
pub(in super::super::super) struct Comparison {
    pub(in super::super::super) target: Option<Node>,
    elements: Option<[Input; 2]>,
}

impl Comparison {
    pub(in super::super::super) fn columns(&mut self, left: usize, right: usize) {
        self.elements = Some([Input::Read(left), Input::Read(right)]);
    }

    pub(in super::super::super) fn payloads(&mut self, left: &Data, right: &Data) {
        if let (Some(a), Some(b)) = (Input::from_data(left), Input::from_data(right)) {
            self.elements = Some([a, b]);
        }
    }
}

#[derive(Default)]
pub(super) struct Uses {
    // Exact calls need no such conversion in isolation. Revisit them
    // only if another instantiation uses the same source operation.
    checked: Vec<(Site, Option<usize>, Limits)>,
    pending: Vec<(Site, Option<usize>, [Input; 2], Option<Base>)>,
    collections: Vec<(Site, Option<usize>, Option<[Input; 2]>)>,
}

enum Input {
    Exact(Base),
    Read(usize),
}

impl Input {
    fn from_data(data: &Data) -> Option<Self> {
        match data {
            Data::Scalar(b, _) => Some(Self::Exact(*b)),
            Data::Inferred(Expr::Read(i), _) => Some(Self::Read(i - 1)),
            Data::Inferred(Expr::Literal(v), _) => Some(Self::Exact(v.kind())),
            _ => None,
        }
    }

    fn resolve(&self, mask: &impl Fn(usize) -> Option<Union>) -> Option<(Base, Base)> {
        let set = match *self {
            Self::Exact(b) => Union::atom(b),
            Self::Read(i) => mask(i)?,
        };
        let low = [Base::Int, Base::Rat, Base::Float]
            .into_iter()
            .find(|&b| set.contains(b))?;
        Some((low, set.canonical().sole_atom()?))
    }
}

// RegisterCalls.use_width. A use may require a floor above the
// representation guaranteed by its input values. It never permits
// a floor above the checked operation.
pub(in super::super) enum Promotion {
    Shared,
    Fixed(Base),
    Dictionary,
}

pub(super) struct Limits {
    floor: Base,
    ceiling: Base,
}

fn larger(a: Base, b: Base) -> Base {
    if a.below(b) { b } else { a }
}

impl Limits {
    fn new(guaranteed: Base, required: Base) -> Self {
        Self {
            floor: if guaranteed == required {
                Base::Int
            } else {
                required
            },
            ceiling: required,
        }
    }

    fn intersect(&mut self, other: &Self) {
        self.floor = larger(self.floor, other.floor);
        if other.ceiling.below(self.ceiling) {
            self.ceiling = other.ceiling;
        }
    }
}

impl Capture {
    pub(in super::super::super) fn collection_use(
        &mut self,
        site: (&Node, u32),
        comparison: Comparison,
    ) {
        self.uses
            .collections
            .push(((site.0.clone(), site.1), self.active, comparison.elements));
    }

    pub(in super::super::super) fn numeric_use(
        &mut self,
        site: (&Node, u32),
        left: &Data,
        right: &Data,
        selected: Option<Base>,
    ) {
        let key = || (site.0.clone(), site.1);
        if let (Data::Scalar(a, _), Data::Scalar(b, _)) = (left, right) {
            if !a.below(Base::Float) || !b.below(Base::Float) {
                return;
            }
            let actual = larger(*a, *b);
            let required = selected.map_or(actual, |w| larger(actual, w));
            self.uses
                .checked
                .push((key(), self.active, Limits::new(actual, required)));
        } else if let (Some(a), Some(b)) = (Input::from_data(left), Input::from_data(right)) {
            self.uses
                .pending
                .push((key(), self.active, [a, b], selected));
        }
    }
}

impl Uses {
    pub(super) fn resolve(mut self, mask: &impl Fn(usize) -> Option<Union>, facts: &mut Facts) {
        // Retain one interval per affected operation. Pure scalar code
        // with no deferred operands does not need the additional table.
        let sites = &mut facts.floors;
        // A single element may be narrower than the common center,
        // even when the solved column itself has a single tag. Only
        // Float changes equality of exact numbers. A different call
        // comparing integers (or a nominal member) must stay exact.
        for (site, visit, inputs) in self.collections {
            let real = inputs.is_some_and(|pair| {
                pair.iter()
                    .any(|input| input.resolve(mask).is_some_and(|(_, t)| t == Base::Float))
            });
            let required = if real { Base::Float } else { Base::Int };
            if real {
                sites.entry(site.clone()).or_insert(Limits {
                    floor: Base::Int,
                    ceiling: Base::Float,
                });
            }
            self.checked
                .push((site, visit, Limits::new(Base::Int, required)));
        }
        for (site, visit, [left, right], selected) in self.pending {
            if let (Some((a, x)), Some((b, y))) = (left.resolve(mask), right.resolve(mask)) {
                // Deferred inputs still participate in the shared demand.
                let actual = larger(x, y);
                let required = selected.map_or(actual, |w| larger(actual, w));
                let range = Limits::new(larger(a, b), required);
                sites.entry(site.clone()).or_insert(Limits {
                    floor: Base::Int,
                    ceiling: Base::Float,
                });
                self.checked.push((site, visit, range));
            }
        }
        if sites.is_empty() {
            return;
        }
        let mut split = false;
        for (site, _, range) in &self.checked {
            if let Some(prev) = sites.get_mut(site) {
                prev.intersect(range);
                split |= !prev.floor.below(prev.ceiling);
            }
        }
        if split {
            for ((node, pos), visit, range) in self.checked {
                if matches!(facts.numeric_floor(&node, pos), Promotion::Dictionary) {
                    facts.floor_calls.push(FloorUse {
                        node,
                        pos,
                        visit,
                        minimum: range.floor,
                    });
                }
            }
        }
    }
}

pub(in super::super) struct FloorUse {
    pub node: Node,
    pub pos: u32,
    pub visit: Option<usize>,
    pub minimum: Base,
}

impl Facts {
    pub(in super::super) fn numeric_floor(&self, site: &Node, pos: u32) -> Promotion {
        if self.floors.is_empty() {
            return Promotion::Shared;
        }
        let Some(range) = self.floors.get(&(site.clone(), pos)) else {
            return Promotion::Shared;
        };
        if !range.floor.below(range.ceiling) {
            return Promotion::Dictionary;
        }
        Promotion::Fixed(range.floor)
    }
}
