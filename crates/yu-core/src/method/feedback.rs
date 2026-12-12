//! Incremental counterpart of Fresh.Effect.Dot.Feedback.run.
//! Collect all hits before freezing any of them. A watch receives
//! each visible parent once, including in a recursive component.

use super::block::{Member, Propagation, Snapshot};
use super::{Direct, Scope, Selection, Target};
use std::collections::HashMap;

pub struct Watch<'a> {
    pub caller: u64,
    pub producer: u64,
    pub site: Site<'a>,
}

/// The value and role tiers are fixed for this invocation.
pub struct Site<'a> {
    pub scope: &'a Scope,
    pub name: u64,
    pub receiver: Option<&'a [Direct]>,
}

pub struct Resolution {
    pub rows: Snapshot,
    /// Indexed by input position, including duplicate occurrences.
    pub answers: Vec<Selection<Target>>,
    /// Counts batches that installed at least one call.
    pub rounds: usize,
    pub annotations_valid: bool,
}

/// A producer is observed for lookup. Any forwarding of its row
/// must be specified separately in the input block.
pub fn resolve(members: &[Member], watches: &[Watch<'_>]) -> Resolution {
    let mut graph = Propagation::new(members);
    let mut observers = HashMap::<u64, Vec<usize>>::new();
    let mut answers = Vec::with_capacity(watches.len());
    for (i, w) in watches.iter().enumerate() {
        let site = &w.site;
        let first = site.scope.resolve(site.name, site.receiver, []);
        if matches!(
            first,
            Selection::Missing | Selection::Unique(Target::RequireField)
        ) {
            observers.entry(w.producer).or_default().push(i);
        }
        answers.push(first);
    }
    let mut frozen = vec![false; watches.len()];
    let mut batch = Vec::new();
    let mut rounds = 0;
    loop {
        graph.settle(|producer, parent| {
            let Some(sites) = observers.get(&producer) else {
                return;
            };
            for &i in sites {
                if frozen[i] || answers[i] == Selection::Ambiguous {
                    continue;
                }
                let site = &watches[i].site;
                let Some(&decl) = site.scope.effect_methods.get(&(parent, site.name)) else {
                    continue;
                };
                // The second notification is necessarily a distinct
                // parent, even when it points at the same declaration.
                if matches!(answers[i], Selection::Unique(Target::Effect(..))) {
                    answers[i] = Selection::Ambiguous;
                } else {
                    answers[i] = Selection::Unique(Target::Effect(parent, decl));
                    batch.push(i);
                }
            }
        });
        let mut advanced = false;
        for i in batch.drain(..) {
            if let Selection::Unique(Target::Effect(_, target)) = answers[i] {
                frozen[i] = true;
                advanced = true;
                graph.connect(watches[i].caller, target);
            }
        }
        if !advanced {
            break;
        }
        rounds += 1;
    }
    let rows = graph.freeze();
    Resolution {
        annotations_valid: rows.valid(members),
        rows,
        answers,
        rounds,
    }
}
