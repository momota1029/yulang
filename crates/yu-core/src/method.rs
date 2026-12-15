//! Resolve one dot at SCC finalization (Fresh.Effect.Dot).
//! Owners and names are interned. The input tables contain at most
//! one declaration per (owner, name) in the visible scope.

use serde::Deserialize;
use std::collections::HashMap;

pub mod block;
pub mod demand;
pub mod feedback;

/// Matches already obtained from the known receiver type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
pub enum Direct {
    Field,
    Member(u64, u64),
}

/// Keep the owner as well as the declaration. Two different acts can
/// export the same declaration without becoming a single candidate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
pub enum Target {
    Direct(Direct),
    Role(u64, u64),
    Effect(u64, u64),
    RequireField,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
pub enum Selection<T> {
    Missing,
    Unique(T),
    Ambiguous,
}

#[derive(Clone, Default)]
pub struct Scope {
    pub roles: Vec<u64>,
    pub role_methods: HashMap<(u64, u64), u64>,
    pub effect_methods: HashMap<(u64, u64), u64>,
}

impl Scope {
    /// `None` means the receiver type is still unknown after stabilization.
    /// A known type with no direct matches gives `Some(&[])`.
    /// Pass [parents] for a residual row or concrete parents from a solved
    /// block. Later substitutions for open tails do not revisit this dot.
    pub fn resolve(
        &self,
        name: u64,
        receiver: Option<&[Direct]>,
        visible: impl IntoIterator<Item = u64>,
    ) -> Selection<Target> {
        if let Some(hits) = receiver {
            let direct = select(hits.iter().copied().map(Target::Direct));
            if direct != Selection::Missing {
                return direct;
            }
        }
        let roles = select(self.roles.iter().filter_map(|&r| {
            self.role_methods
                .get(&(r, name))
                .map(|&d| Target::Role(r, d))
        }));
        if roles != Selection::Missing {
            return roles;
        }
        let effects = select(visible.into_iter().filter_map(|p| {
            self.effect_methods
                .get(&(p, name))
                .map(|&d| Target::Effect(p, d))
        }));
        match effects {
            Selection::Missing if receiver.is_none() => Selection::Unique(Target::RequireField),
            result => result,
        }
    }
}

/// One act's remaining operation positions and the lookup position for
/// that act. P represents a complete signed boundary vector. Operations
/// and type arguments are irrelevant to parent membership.
#[derive(Debug, Deserialize)]
pub struct Slot<P> {
    pub parent: u64,
    pub site: P,
    pub occurrences: Vec<P>,
}

/// The support alone may contain empty or entirely protected slots.
pub fn parents<P: Eq>(slots: &[Slot<P>]) -> impl Iterator<Item = u64> + '_ {
    slots
        .iter()
        .filter(|slot| slot.occurrences.contains(&slot.site))
        .map(|slot| slot.parent)
}

/// Yulang.Methods.select. A second distinct match settles ambiguity.
pub(crate) fn select<T: Eq>(mut hits: impl Iterator<Item = T>) -> Selection<T> {
    let Some(first) = hits.next() else {
        return Selection::Missing;
    };
    if hits.any(|other| other != first) {
        Selection::Ambiguous
    } else {
        Selection::Unique(first)
    }
}
