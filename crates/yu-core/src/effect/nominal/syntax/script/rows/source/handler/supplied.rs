//! SuppliedMethods. Do not infer a receiver from the method's inputs.
//! A direct range lower survives every join. A list's constructor cannot
//! change in a compatible solution. Only plan a complete, ordered wave.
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
    pub(super) fn finish(
        &mut self,
        d: &Driver<'_>,
        g: &mut Graph,
        dots: &[Dot],
        schedule: &Schedule,
    ) -> Option<()> {
        #[cfg(test)]
        if tests::DISABLED.get() {
            return None;
        }
        if self.tried || !d.casts.is_empty() || dots.is_empty() || !g.pending_calls.is_empty() {
            return None;
        }
        let mut methods = SmallVec::<[_; 4]>::new();
        for dot in dots {
            let head = g.collection(dot.value)?;
            let name = dot.read_name(g, schedule)?;
            let method = choose(d, head, name, &dot.node)?;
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
        let mut proposed = g.snapshot();
        // No conversions. Still enter the original module at each site.
        for (dot, &(_, method)) in dots.iter().zip(&methods) {
            proposed.enter_module(&dot.node);
            match method {
                Method::Companion(scheme) => {
                    let method = scheme.instantiate(&mut proposed);
                    dot.apply_method(&mut proposed, method);
                }
                Method::Default(scheme) => {
                    let f = scheme.instantiate(&mut proposed);
                    let out = proposed.call(f, dot.value, None, dot.now);
                    proposed.flow(out, dot.result);
                    proposed.include(dot.action, dot.now);
                }
                Method::Fold => dot.apply_fold(&mut proposed),
            }
        }
        if !proposed.pending_reads.is_empty()
            || !proposed.pending_calls.is_empty()
            || !proposed.positions.is_empty()
            || !proposed.pending_infix.is_empty()
            || !finish_graph(&mut proposed, &[])?
        {
            return None;
        }
        for (dot, &(head, _)) in dots.iter().zip(&methods) {
            if proposed.collection(dot.value)? != head {
                return None;
            }
        }
        #[cfg(test)]
        {
            // A successful full solution must have a successful earlier
            // probe. Solvers for open or unsupported graphs need not have
            // this property in general. Compare on every accepted plan.
            let mut probe = g.decision_probe();
            assert_eq!(probe.solve(), Some(true), "{:?}", dots[0].node);
            for (dot, &(head, _)) in dots.iter().zip(&methods) {
                assert_eq!(probe.collection(dot.value), Some(head));
                assert!(!probe.is_top(dot.value));
            }
            tests::ACCEPTED.update(|n| n + dots.len());
        }
        *g = proposed;
        Some(())
    }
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
    if let Some(path) = d.fold_default(name) {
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
    d.attached.fold_method(name).then_some(Method::Fold)
}

#[cfg(test)]
mod tests;
