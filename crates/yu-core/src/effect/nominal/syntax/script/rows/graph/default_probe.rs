//! Independent replay. Keep the open port graph and the original pair
//! of record layouts separate from the decisions we ask Lean to check.
use super::*;

const NS: &str = "Yulang.UnifiedInference.SccProjection.DefaultTuple";

pub(super) fn demanded(open: &Graph, roots: &[Id], target: Id, projected: bool) {
    attached::output_replay::observe(|log| {
        let edges = open.ports.iter().map(|p| &p.before).collect::<Vec<_>>();
        let call = format!("{NS}.check #{edges:?} {roots:?} {target}");
        log.cover("projected tuple default", projected);
        log.cover("independent tuple default", !projected);
        log.insert(format!("{call} {projected} = true"));
        log.insert(format!("{call} {} = false", !projected));
    });
}

pub(super) fn linked(g: &Graph, origin: Id, target: Id, actual: &[(Id, Id)]) {
    let Some(optional) = g.optional.get(&target) else {
        return;
    };
    attached::output_replay::observe(|log| {
        // Recode the field names by a common bijection. Preserve both
        // record layouts, including absent and unrelated keys.
        let mut ids = HashMap::new();
        for key in g.products[&origin]
            .keys()
            .chain(g.products[&target].keys())
            .chain(optional)
        {
            let next = ids.len();
            ids.entry(key).or_insert(next);
        }
        let layout = |i| {
            g.products[&i]
                .iter()
                .map(|(k, &v)| (ids[k], v))
                .collect::<Vec<_>>()
        };
        let src = layout(origin);
        let dst = layout(target);
        let required = g.required[&target]
            .iter()
            .map(|k| ids[k])
            .collect::<Vec<_>>();
        let maybe = optional.iter().map(|k| ids[k]).collect::<Vec<_>>();
        let call = format!("{NS}.links {src:?} {dst:?} {required:?} {maybe:?}");
        log.insert(format!("{call} {actual:?} = true"));
        if let Some((_, prefix)) = actual.split_last() {
            log.cover(
                "present optional payload",
                !maybe.is_empty() && required.is_empty(),
            );
            log.insert(format!("{call} {prefix:?} = false"));
        }
    });
}
