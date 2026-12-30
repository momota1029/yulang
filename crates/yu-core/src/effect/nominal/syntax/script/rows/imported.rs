//! ModuleInterfaceCache.Scheduled.sparse_exact. Validate the whole cache
//! entry before restoring individual independent components in solve order.
use super::*;
use crate::effect::nominal::syntax::modules::Link;
use portable::Scalar;

#[derive(serde::Serialize, serde::Deserialize)]
struct Record {
    source: usize,
    position: Option<usize>,
    offset: u32,
    scheme: Scalar,
    // Preorder index in the exact body revision, never a syntax pointer.
    numeric: Vec<(u32, Base)>,
}

// Entry declarations are always fresh. Indices are local to this group,
// while records identify the original release file and body position.
#[derive(Default)]
pub(super) enum Slot {
    #[default]
    Ordinary,
    FirstAttempt,
    Save(usize),
    Ready(Arc<Scheme>, Box<[(Node, Base)]>),
}

impl Driver<'_> {
    pub(in super::super) fn check_imported(
        &mut self,
        group: &[Rc<Definition>],
        linked_waits: Option<&mut LinkedWaits>,
        batch: &mut cache::Functions,
    ) -> Check<()> {
        let link = self.link.expect("linked header pass");
        if self.stored.active()
            || !self.casts.is_empty()
            || self.selections.is_some()
            || !self.decisions.reference_keys.borrow().is_empty()
        {
            return self.infer_linked_rows(group, linked_waits);
        }

        let candidates: Vec<_> = group
            .iter()
            .enumerate()
            .filter(|(_, f)| {
                f.unbound_module_function()
                    && !f.recursive.get()
                    && f.references.is_empty()
                    && link.source_id(&f.body) != 0
            })
            .map(|(i, _)| i)
            .collect();
        if candidates.is_empty() {
            return self.infer_linked_rows(group, linked_waits);
        }

        let mut schedule = Schedule::default();
        schedule.imported.resize_with(group.len(), Slot::default);
        let loaded = batch.load(candidates.len(), |i, record: Option<Record>| match record {
            Some(record) => record.restore(link, &group[candidates[i]]),
            None => Some(Slot::Ordinary),
        });
        if let Some(slots) = loaded {
            for (&i, slot) in candidates.iter().zip(slots) {
                schedule.imported[i] = slot;
            }
            return self.solve_with(group, &mut schedule, None, linked_waits);
        }

        for &i in &candidates {
            schedule.imported[i] = Slot::FirstAttempt;
        }
        self.solve_with(group, &mut schedule, None, linked_waits)?;
        batch.stage(candidates.into_iter().map(|i| match schedule.imported[i] {
            Slot::Save(n) => Record::capture(link, &group[i], &self.decisions, n),
            _ => None,
        }));
        Ok(())
    }
}

pub(super) enum Step {
    Restored,
    Solve(Option<Counts>),
}

pub(super) struct Counts {
    other: usize,
    numeric: usize,
}

impl Schedule {
    // Only replace a singleton when the scheduler reaches it. Installing
    // before partitioning would expose it early to other components.
    pub(super) fn imported_step(
        &mut self,
        component: &[usize],
        group: &[Rc<Definition>],
        driver: &mut Driver<'_>,
    ) -> Step {
        let &[i] = component else {
            return Step::Solve(None);
        };
        if !self.edges[i].is_empty() || group[i].recursive.get() {
            return Step::Solve(None);
        }
        match std::mem::take(&mut self.imported[i]) {
            Slot::Ready(s, numeric) => {
                driver.decisions.representations.extend(Vec::from(numeric));
                assert!(group[i].inferred.set(s).is_ok());
                Step::Restored
            }
            Slot::FirstAttempt => {
                self.observed = Some(Vec::new());
                Step::Solve(Some(driver.decisions.counts()))
            }
            _ => Step::Solve(None),
        }
    }

    // A failed first attempt may have emitted local plans already. Never
    // issue a record on a retry, even if that attempt emits no more plans.
    pub(super) fn record_imported(
        &mut self,
        i: usize,
        before: Counts,
        driver: &Driver<'_>,
        f: &Definition,
    ) {
        if self.observed.take().is_some_and(|seen| seen.is_empty())
            && self.edges[i].is_empty()
            && self.missing.is_none()
            && self.invalid.is_none()
            && !self.requested
            && f.inferred.get().is_some()
            && !driver.stored.active()
            && driver.arrays.is_empty()
        {
            let after = driver.decisions.counts();
            if after.other == before.other
                && let Some(n) = after.numeric.checked_sub(before.numeric)
            {
                self.imported[i] = Slot::Save(n);
            }
        }
    }
}

impl Record {
    fn capture(link: &Link, f: &Definition, decisions: &Decisions, count: usize) -> Option<Self> {
        if f.recursive.get() || f.lifted.get().is_some() {
            return None;
        }
        let mut numeric = Vec::with_capacity(count);
        for (i, node) in f.body.descendants().enumerate() {
            if matches!(
                node.kind(),
                K::FieldTail
                    | K::IndexTail
                    | K::CallTail
                    | K::MlArgument
                    | K::ColonApplicationTail
                    | K::PathTail
                    | K::LambdaExpression
                    | K::CatchExpression
                    | K::BindingStatement
            ) {
                return None;
            }
            if count != 0
                && let Some(&base) = decisions.representations.get(&node)
            {
                if !matches!(base, Base::Float | Base::Rat) {
                    return None;
                }
                numeric.push((u32::try_from(i).ok()?, base));
            }
        }
        // A new decision outside the body (e.g. a parameter site) needs
        // its own locator. Never save an incomplete set of decisions.
        if numeric.len() != count {
            return None;
        }
        let source = link.source_id(&f.body);
        let file = &link.sources.get(source.checked_sub(1)?)?.1;
        Some(Self {
            source,
            position: f.position,
            offset: f.body.text_range().start().into(),
            numeric,
            scheme: Scalar::capture(f.inferred.get()?, Some(file))?,
        })
    }

    fn restore(self, link: &Link, f: &Definition) -> Option<Slot> {
        if self.source != link.source_id(&f.body)
            || self.position != f.position
            || self.offset != u32::from(f.body.text_range().start())
        {
            return None;
        }
        let file = &link.sources.get(self.source.checked_sub(1)?)?.1;
        let mut body = f.body.descendants().enumerate();
        let mut sites = Vec::with_capacity(self.numeric.len());
        for (index, base) in self.numeric {
            if !matches!(base, Base::Float | Base::Rat) {
                return None;
            }
            let (_, node) = body.find(|(i, _)| *i == index as usize)?;
            sites.push((node, base));
        }
        Some(Slot::Ready(
            Arc::new(self.scheme.restore(Some(file))?),
            sites.into_boxed_slice(),
        ))
    }
}

impl Decisions {
    // All imported definitions have fresh syntax. Any new site grows
    // one of the tables. Keep this exhaustive as decisions are added.
    fn counts(&self) -> Counts {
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
            reference_keys,
            numbers,
            lambdas,
        } = self;
        let other = construction_casts.len()
            + result_members.len()
            + local_groups.len()
            + call_plans.len()
            + field_checks.len()
            + reference_checks.len()
            + enum_lists.len()
            + top_lists.len()
            + top_cells.len()
            + binding_arrows.len()
            + float_cells.len()
            + column_plans.len()
            + buffered_plans.len()
            + method_plans.len()
            + fixed_roles.len()
            + representation_calls.len()
            + display_plans.len()
            + keyed_plans.len()
            + operand_plans.len()
            + callback_inputs.len()
            + receiver_plans.len()
            + reference_keys.borrow().len()
            + numbers.len()
            + lambdas.len();
        Counts {
            other,
            numeric: representations.len(),
        }
    }
}
