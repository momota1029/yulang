//! SuppliedMethods and ReceiverSupport. Only plan a complete, ordered
//! wave using evidence from before the method's inputs are connected.
use super::*;
use graph::Collection;
use smallvec::SmallVec;

#[derive(Default)]
pub(super) struct Attempt {
    tried: bool,
}

#[derive(Clone, Copy)]
enum Method<'a> {
    Companion(&'a Scheme),
    Default(&'a Scheme),
    Fold,
}

impl Attempt {
    pub(super) fn new(tried: bool) -> Self {
        Self { tried }
    }

    pub(super) fn finish(
        &mut self,
        d: &Driver<'_>,
        g: &mut Graph,
        dots: &[Dot],
        schedule: &Schedule,
        cut: &graph::ReceiverCut,
        trial: &mut recollect::Trial,
    ) -> Option<()> {
        #[cfg(test)]
        if tests::DISABLED.get() {
            return None;
        }
        if self.tried || !d.casts.is_empty() || dots.is_empty() || !g.pending_calls.is_empty() {
            return None;
        }
        let mut methods = SmallVec::<[_; 4]>::new();
        let mut support = None;
        let mut open = false;
        for dot in dots {
            let name = dot.read_name(g, schedule)?;
            let head = if let Some(head) = g.collection(dot.value) {
                head
            } else {
                if d.fold_default(name, &dot.node).is_none()
                    && !d.attached.fold_method(name, &dot.node)
                    && !d
                        .interfaces
                        .as_ref()
                        .and_then(|all| all.loaded(text::LIST))
                        .is_some_and(|ts| ts.methods.contains_key(name))
                {
                    return None;
                }
                if support.is_none() {
                    support = Some(g.receiver_support(cut)?);
                }
                support.as_ref()?.collection(dot.value)?
            };
            let method = choose(d, head, name, &dot.node)?;
            open |= head == Collection::Open;
            methods.push((head, method));
        }
        // An ordinary companion is applied immediately. Fold waits until
        // no other projection can change the set of visible methods.
        let immediate = matches!(methods[0].1, Method::Companion(_));
        if methods
            .iter()
            .any(|(_, m)| matches!(m, Method::Companion(_)) != immediate)
            || !g.spreads.is_empty()
            || g.defaults.iter().any(|v| v.thunk || v.missing.is_some())
            || g.has_dense_operations()
        {
            return None;
        }
        self.tried = true;
        #[cfg(test)]
        let mut original = g.clone();
        // A sibling can supply an open receiver (e.g. chained folds).
        // Keep the input in that case so a changed head costs no recollection.
        if (!open || methods.len() == 1) && trial.can_consume(d, schedule) {
            #[cfg(test)]
            tests::CONSUMED.update(|n| n + 1);
            if apply(g, dots, &methods).is_none() {
                *trial = recollect::Trial::Failed;
                #[cfg(test)]
                tests::RESTARTED.update(|n| n + 1);
                return None;
            }
        } else {
            let mut proposed = g.snapshot();
            apply(&mut proposed, dots, &methods)?;
            *g = proposed;
        }
        #[cfg(test)]
        {
            // A successful full solution must have a successful earlier
            // probe. Solvers for open or unsupported graphs need not have
            // this property in general. Compare on every accepted plan.
            let mut probe = original.decision_probe();
            assert_eq!(probe.solve(), Some(true), "{:?}", dots[0].node);
            for (dot, &(head, _)) in dots.iter().zip(&methods) {
                if head == Collection::Open {
                    assert!(probe.receiver_facts().empty_receiver(dot.value));
                    tests::OPEN.update(|n| n + 1);
                } else {
                    assert_eq!(probe.collection(dot.value), Some(head));
                    if original.collection(dot.value).is_none() {
                        tests::ALIGNED.update(|n| n + 1);
                    }
                }
                assert!(!probe.is_top(dot.value));
            }
            tests::ACCEPTED.update(|n| n + dots.len());
        }
        Some(())
    }

    // With no other projection, a stalled set of reads becomes a
    // record demand in source order. A mixed wave must retain the
    // chance to discover a method after its first projections.
    pub(super) fn reads(
        &mut self,
        d: &Driver<'_>,
        g: &mut Graph,
        reads: &[(Id, Id)],
        cut: &graph::ReceiverCut,
    ) -> Option<()> {
        #[cfg(test)]
        if tests::DISABLED.get() {
            return None;
        }
        if self.tried || reads.is_empty() || !d.casts.is_empty() {
            return None;
        }
        let support = g.receiver_support(cut)?;
        let stalled = reads.iter().all(|&(s, _)| support.open(s));
        if !stalled && !reads.iter().all(|&(s, _)| support.record(g, s)) {
            return None;
        }
        self.tried = true;
        let mut proposed = g.snapshot();
        for &(s, t) in reads {
            proposed.flow(s, t);
        }
        if !finish_graph(&mut proposed, &[])?
            || !reads.iter().all(|&(s, _)| proposed.has_product(s))
        {
            return None;
        }
        #[cfg(test)]
        {
            let mut probe = g.decision_probe();
            assert_eq!(probe.solve(), Some(true));
            let mut facts = probe.receiver_facts();
            for &(s, _) in reads {
                if stalled {
                    assert!(facts.empty_receiver(s));
                } else {
                    assert!(probe.products.contains_key(&s));
                }
            }
            let mut ordinary = g.snapshot();
            let mut remaining = reads.to_vec();
            assert_eq!(
                fields::resolve(d, &mut ordinary, &mut facts, &mut remaining),
                Some(true)
            );
            assert_eq!(&remaining[..], if stalled { reads } else { &[] });
            for (source, row) in remaining {
                ordinary.flow(source, row);
            }
            let mut direct = g.snapshot();
            for &(source, row) in reads {
                direct.flow(source, row);
            }
            ordinary.assert_read_order(&direct);
            tests::READS.update(|n| n + reads.len());
        }
        *g = proposed;
        Some(())
    }
}

fn apply(proposed: &mut Graph, dots: &[Dot], methods: &[(Collection, Method<'_>)]) -> Option<()> {
    // No conversions. Still enter the original module at each site.
    for (dot, &(_, method)) in dots.iter().zip(methods) {
        proposed.enter_module(&dot.node);
        match method {
            Method::Companion(scheme) => {
                let method = scheme.receiver_target(proposed);
                dot.apply_method(proposed, method);
            }
            Method::Default(scheme) => {
                let f = scheme.receiver_target(proposed);
                let out = proposed.apply_argument(f, dot.value, None, dot.now, None);
                proposed.flow(out, dot.result);
                proposed.include(dot.action, dot.now);
            }
            Method::Fold => dot.apply_fold(proposed),
        }
    }
    if !proposed.pending_reads.is_empty()
        || !proposed.pending_calls.is_empty()
        || !proposed.positions.is_empty()
        || !proposed.pending_infix.is_empty()
        || !finish_graph(proposed, &[])?
    {
        return None;
    }
    let mut final_facts = proposed.receiver_facts();
    for (dot, &(head, _)) in dots.iter().zip(methods) {
        if head == Collection::Open {
            if !final_facts.empty_receiver(dot.value) {
                return None;
            }
        } else if proposed.collection(dot.value)? != head {
            return None;
        }
    }
    Some(())
}

// The lookup must not load a module or register a blocker on speculation.
fn choose<'a>(d: &'a Driver<'_>, head: Collection, name: &str, site: &Node) -> Option<Method<'a>> {
    if head == Collection::List
        && let Some(all) = &d.interfaces
        && let Some(method) = all.loaded(text::LIST)?.methods.get(name)
    {
        return Some(Method::Companion(method.as_deref()?));
    }
    if d.open_method(name, site).is_some() || matches!(name, "show" | "say" | "debug" | "throw") {
        return None;
    }
    if let Some(path) = d.fold_default(name, site) {
        let scheme = if let Some(value) = d.bundled.imported(path) {
            value.row_definition()?.inferred.get()?
        } else {
            let (module, method) = path.rsplit_once("::")?;
            d.interfaces
                .as_ref()?
                .loaded(module)?
                .functions
                .get(method)?
        };
        return Some(Method::Default(scheme));
    }
    d.attached.fold_method(name, site).then_some(Method::Fold)
}

#[cfg(test)]
mod tests;
