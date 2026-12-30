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
        let outside = |site: &Node| site.ancestors().last().as_ref() != Some(root);
        // Removing individual reference keys would renumber later ones.
        if !self.reference_keys.borrow().keys().all(outside) {
            return None;
        }
        let mut plans = self.clone();
        // Keep this exhaustive. New kinds of decisions need a projection.
        let Self {
            construction_casts,
            result_members,
            local_groups,
            call_plans,
            field_checks,
            reference_checks,
            enum_lists,
            top_lists,
            top_cells,
            binding_arrows,
            float_cells,
            column_plans,
            buffered_plans,
            method_plans,
            representations,
            fixed_roles,
            representation_calls,
            display_plans,
            keyed_plans,
            operand_plans,
            callback_inputs,
            receiver_plans,
            reference_keys: _,
            numbers,
            lambdas,
        } = &mut plans;
        construction_casts.retain(|site, _| outside(site));
        result_members.retain(|site, _| outside(site));
        local_groups.retain(|site, _| outside(site));
        call_plans.retain(|site, _| outside(site));
        field_checks.retain(outside);
        reference_checks.retain(outside);
        enum_lists.retain(|site, _| outside(site));
        top_lists.retain(|site, _| outside(site));
        top_cells.retain(|site, _| outside(site));
        binding_arrows.retain(outside);
        float_cells.retain(|site, _| outside(site));
        column_plans.retain(|site, _| outside(site));
        buffered_plans.retain(|site, _| outside(site));
        method_plans.retain(|site, _| outside(site));
        representations.retain(|site, _| outside(site));
        fixed_roles.retain(|site, _| outside(site));
        representation_calls.retain(|site, _| outside(site));
        display_plans.retain(outside);
        keyed_plans.retain(outside);
        operand_plans.retain(outside);
        callback_inputs.retain(|site, _| outside(site));
        receiver_plans.retain(|site, _| outside(site));
        numbers.retain(|site, _| outside(site));
        lambdas.retain(|site, _| outside(site));
        Some(plans)
    }
}
