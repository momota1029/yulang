//! CheckedPrefix.edit. Restore the independently rooted program
//! declarations and rerun every component of the entry, even ones
//! whose syntax survived the edit. Never split on lexical edges alone.
use super::*;

impl Published {
    pub(super) fn restore_programs(
        &self,
        d: &mut Driver<'_>,
        group: &[Rc<Definition>],
        expected: usize,
        waits: Option<&mut LinkedWaits>,
    ) -> Option<Vec<Rc<Definition>>> {
        let link = d.link?;
        if d.cps.is_some()
            || !link.sources.is_empty()
            || self.headers.len() != group.len()
            || self.live_calls != live_calls(&self.headers, &self.plans)
        {
            return None;
        }

        let mut entry = Vec::with_capacity(expected);
        let mut kept = Vec::with_capacity(group.len());
        let mut old_root = None;
        for (h, f) in self.headers.iter().zip(group) {
            if h.position != f.position || h.entry != f.entry {
                return None;
            }
            let bundled = link.in_bundled_program(&f.body);
            if bundled {
                if h.body != f.body || h.initial != f.recursive.get() {
                    return None;
                }
            } else {
                if !matches!(link.source_of(&f.body), Some(None)) || !f.unbound_module_function() {
                    return None;
                }
                let root = h.body.ancestors().last()?;
                if old_root.get_or_insert_with(|| root.clone()) != &root {
                    return None;
                }
                entry.push(f.clone());
            }
            kept.push(bundled);
        }
        if entry.len() != expected || !self.waits.confined_to(&kept) {
            return None;
        }
        let schemes = self
            .headers
            .iter()
            .zip(&kept)
            .filter(|(_, keep)| **keep)
            .filter_map(|(h, _)| h.scheme.as_ref());
        schemes.clone().next()?;
        let plans = self.plans.without_entry(&old_root?)?;
        if !graph::representations::closed_calls(schemes.chain(local_schemes(&plans)), &plans) {
            return None;
        }

        // Nothing above this line may publish a scheme or change the
        // new driver. A miss must be indistinguishable from a fresh solve.
        for ((h, f), keep) in self.headers.iter().zip(group).zip(kept) {
            if keep {
                h.install(f);
            }
        }
        if let Some(table) = waits {
            table.restore(group, &self.waits);
        }
        d.decisions = plans;
        Some(entry)
    }
}

impl Decisions {
    fn without_entry(&self, root: &Node) -> Option<Self> {
        self.project(|site| site.ancestors().last().as_ref() != Some(root))
    }

    pub(super) fn project(&self, keep: impl Fn(&Node) -> bool) -> Option<Self> {
        // Dropping individual reference keys would renumber later ones.
        if !self.reference_keys.borrow().keys().all(&keep) {
            return None;
        }
        let mut plans = Self::default();
        plans.copy_sites(self, keep);
        Some(plans)
    }

    // Copy only the requested sites: the retained capacity must not grow
    // with the size of an unrelated entry. On installation leave the new
    // driver's literal and prelude decisions in place.
    pub(in super::super) fn copy_sites(&mut self, from: &Self, keep: impl Fn(&Node) -> bool) {
        macro_rules! transfer {
            (maps: $($map:ident),*; sets: $($set:ident),*) => {
                // Exhaustive so adding a decision requires a projection.
                let Self { $($map,)* $($set,)* float_cells, reference_keys } = self;
                // Multiple visits must agree on a float cell. Preserve
                // earlier negative evidence when applying an SCC delta.
                graph::merge_float_cells(float_cells, from.float_cells.iter()
                    .filter(|(site, _)| keep(site)).map(|(site, &value)| (site.clone(), value)));
                $($map.extend(from.$map.iter()
                    .filter(|(site, _)| keep(site))
                    .map(|(site, value)| (site.clone(), value.clone())));)*
                $($set.extend(from.$set.iter().filter(|site| keep(site)).cloned());)*
                // The delayed check validates the preceding allocation
                // count and contributes only new, disjoint binder sites.
                reference_keys.borrow_mut().extend(from.reference_keys.borrow().iter().map(|(k, v)| (k.clone(), *v)));
            };
        }
        transfer! {
            maps: construction_casts, result_members, local_groups, call_plans, enum_lists,
                top_lists, top_cells, column_plans, buffered_plans, method_plans,
                representations, fixed_roles, representation_calls, callback_inputs,
                receiver_plans, numbers, lambdas;
            sets: field_checks, reference_checks, binding_arrows, display_plans,
                keyed_plans, operand_plans
        }
    }
}
