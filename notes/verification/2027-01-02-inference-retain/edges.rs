// Only the direct owners and call links already visited by study_calls.
// Raw addresses are used inside the invocation and never emitted.
pub(in super::super) fn study_edges<'a>(
    outputs: impl Iterator<Item = &'a Arc<Scheme>> + Clone,
    plans: &Decisions,
    mut record: impl FnMut(&'static str, *const ()),
) {
    let bindings = outputs
        .clone()
        .filter_map(|s| s.dispatch.as_deref())
        .chain(plans.lambdas.values().map(Arc::as_ref));
    for b in bindings.clone() {
        record("dictionary", Arc::as_ptr(&b.cache).cast());
    }
    let mut weak = |w: &std::sync::Weak<Cache>| {
        if w.strong_count() > 0 {
            record("call", w.as_ptr().cast());
        }
    };
    for link in bindings
        .flat_map(|b| b.cache.calls.values())
        .chain(outputs.filter_map(|s| s.forwarding.as_deref()))
    {
        weak(&link.callee);
    }
    for args in plans.representation_calls.values() {
        weak(&args.callee);
    }
}
