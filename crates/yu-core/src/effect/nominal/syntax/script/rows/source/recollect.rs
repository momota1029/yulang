//! CollectionReplay.equivalent. Only a complete, unpublished top-level
//! declaration may spend its graph on the first selection attempt.
use super::*;

pub(super) enum Trial {
    Preserve,
    Consume,
    Failed,
    Replaying,
}

fn independent(d: &Driver<'_>, s: &Schedule) -> bool {
    // A deferred reference sets requested before adding an edge or
    // waiting before adding a discovery. Neither flag is reset inside
    // solve_component. The observation log alone can grow on success.
    !s.requested
        && !s.waiting
        && s.frozen.is_empty()
        && s.invalid.is_none()
        && s.missing.is_none()
        && s.reentry.is_none()
        && !d.missed_slot.get()
        && d.with_plans.borrow().is_empty()
}

pub(super) fn collect(
    d: &Driver<'_>,
    fs: &[&Definition],
    s: &mut Schedule,
    g: &mut Graph,
) -> Option<Check<Component>> {
    if !matches!(fs, [f] if !f.recursive.get())
        || d.selections.is_some()
        || d.evidence.is_some()
        || d.link.is_some_and(|link| link.tracing_tests())
        || s.preview.is_some()
        || s.shape_only
        || !independent(d, s)
    {
        return solve_component(d, fs, s, g, None, &mut Trial::Preserve);
    }
    let blocker = s.blocker;
    let observed = s.observed.as_ref().map_or(0, Vec::len);
    let mut trial = Trial::Consume;
    let result = solve_component(d, fs, s, g, None, &mut trial);
    if !matches!(trial, Trial::Failed) {
        return result;
    }
    debug_assert!(result.is_none() && independent(d, s));
    s.blocker = blocker;
    if let Some(log) = &mut s.observed {
        log.truncate(observed);
    }
    *g = Graph::with_casts(d, &fs[0].body);
    solve_component(d, fs, s, g, None, &mut Trial::Replaying)
}

impl Trial {
    // Earlier projections in this wave can still record a missing
    // field. Check after they run, immediately before mutating the graph.
    pub(super) fn can_consume(&self, d: &Driver<'_>, s: &Schedule) -> bool {
        matches!(self, Self::Consume) && independent(d, s)
    }
}
