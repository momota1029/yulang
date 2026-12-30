//! ModuleInterfaceCache.Scheduled.dependent_exact. Decode into private
//! slots in producer order. Only the current schedule can publish them.
use super::*;
use crate::effect::nominal::syntax::modules::Link;
use graph::representations::portable::Targets;
use portable::Function;
use sites::{Counts, Plans, Sites};

mod sites;
#[cfg(test)]
mod tests;

#[derive(serde::Serialize, serde::Deserialize)]
struct Record {
    candidate: usize,
    source: usize,
    position: Option<usize>,
    offset: u32,
    dependencies: Vec<usize>,
    scheme: Function,
    sites: Sites,
}

// Edges in a Record are candidate numbers, independent of control
// flow and declarations in the client. Ready uses current group IDs.
struct Ready {
    dependencies: Candidates,
    scheme: Arc<Scheme>,
    plans: Plans,
}

#[derive(Default)]
enum Slot {
    #[default]
    Ordinary,
    FirstAttempt(usize),
    Saved(usize),
    Ready(Box<Ready>),
    Restored,
}

pub(super) struct Batch {
    slots: Vec<Slot>,
    writer: Option<cache::FunctionWriter>,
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
                f.unbound_module_function() && !f.recursive.get() && link.source_id(&f.body) != 0
            })
            .map(|(i, _)| i)
            .collect();
        if candidates.is_empty() {
            return self.infer_linked_rows(group, linked_waits);
        }

        let mut slots: Vec<_> = (0..group.len()).map(|_| Slot::Ordinary).collect();
        let hit = batch
            .load(candidates.len(), |record: Record| {
                let i = *candidates.get(record.candidate)?;
                if !matches!(slots[i], Slot::Ordinary) {
                    return None;
                }
                slots[i] = Slot::Ready(Box::new(record.restore(
                    link,
                    &group[i],
                    &candidates,
                    &slots,
                )?));
                Some(())
            })
            .is_some();
        let writer = if hit {
            None
        } else {
            let Some(writer) = batch.writer(candidates.len()) else {
                return self.infer_linked_rows(group, linked_waits);
            };
            // Also removes every partially decoded record.
            for (ordinal, &i) in candidates.iter().enumerate() {
                slots[i] = Slot::FirstAttempt(ordinal);
            }
            Some(writer)
        };
        let mut schedule = Schedule {
            imported: Some(Box::new(Batch { slots, writer })),
            ..Schedule::default()
        };
        self.solve_with(group, &mut schedule, None, linked_waits)?;
        #[cfg(test)]
        {
            let slots = &schedule.imported.as_ref().unwrap().slots;
            batch.restored = candidates
                .iter()
                .filter_map(|&j| {
                    matches!(slots[j], Slot::Restored).then(|| group[j].body.text().to_string())
                })
                .collect();
        }
        if let Some(writer) = schedule.imported.unwrap().writer {
            batch.stage(writer);
        }
        Ok(())
    }
}

pub(super) enum Step {
    Restored,
    Solve(Option<(usize, Counts)>),
}

impl Schedule {
    pub(super) fn imported_step(
        &mut self,
        component: &[usize],
        group: &[Rc<Definition>],
        driver: &mut Driver<'_>,
    ) -> Step {
        let &[i] = component else {
            return Step::Solve(None);
        };
        let batch = self.imported.as_mut().unwrap();
        let slots = &mut batch.slots;
        let slot = std::mem::take(&mut slots[i]);
        let edges = &self.edges[i];
        let f = &group[i];
        // The scheduler omits non-functions, unresolved names and targets
        // outside this group. Each token must have produced exactly one edge.
        if matches!(slot, Slot::Ordinary) || f.recursive.get() || edges.len() != f.references.len()
        {
            return Step::Solve(None);
        }
        match slot {
            Slot::Ready(ready)
                if &ready.dependencies == edges
                    && edges.iter().all(|&j| matches!(slots[j], Slot::Restored)) =>
            {
                ready.plans.install(&mut driver.decisions);
                assert!(f.inferred.set(ready.scheme).is_ok());
                slots[i] = Slot::Restored;
                Step::Restored
            }
            Slot::FirstAttempt(id)
                if batch.writer.is_some()
                    && edges.iter().all(|&j| matches!(slots[j], Slot::Saved(_))) =>
            {
                self.observed = Some(Vec::new());
                Step::Solve(Some((id, driver.decisions.counts())))
            }
            _ => Step::Solve(None),
        }
    }

    // Never publish a retry. A failed attempt may have emitted plans
    // already, so its successor cannot account for every changed site.
    pub(super) fn record_imported(
        &mut self,
        i: usize,
        (id, before): (usize, Counts),
        driver: &Driver<'_>,
        group: &[Rc<Definition>],
    ) {
        let observed = self.observed.take().unwrap();
        if observed != self.edges[i].as_slice()
            || self.missing.is_some()
            || self.invalid.is_some()
            || self.requested
            || driver.stored.active()
            || !driver.arrays.is_empty()
        {
            return;
        }
        let batch = self.imported.as_mut().unwrap();
        if let Some(record) = Record::capture(
            id,
            &group[i],
            driver,
            before,
            observed.iter().map(|&j| {
                let Slot::Saved(ordinal) = batch.slots[j] else {
                    return None;
                };
                Some((ordinal, group[j].inferred.get()?.as_ref()))
            }),
        ) {
            batch.writer = batch.writer.take().and_then(|w| w.append(&record));
            if batch.writer.is_some() {
                batch.slots[i] = Slot::Saved(id);
            }
        }
    }
}

impl Record {
    fn capture<'a>(
        candidate: usize,
        f: &Definition,
        driver: &Driver<'_>,
        before: Counts,
        edges: impl Iterator<Item = Option<(usize, &'a Scheme)>>,
    ) -> Option<Self> {
        if f.recursive.get() || f.lifted.get().is_some() {
            return None;
        }
        let s = f.inferred.get()?;
        let link = driver.link?;
        let source = link.source_id(&f.body);
        let file = &link.sources.get(source.checked_sub(1)?)?.1;
        let mut dependencies = Vec::with_capacity(f.references.len());
        let mut targets = Targets::default();
        for (token, edge) in f.references.iter().zip(edges) {
            let (ordinal, target) = edge?;
            dependencies.push(ordinal);
            targets.insert(head_position(token)?, target);
        }
        Some(Self {
            candidate,
            source,
            position: f.position,
            offset: f.body.text_range().start().into(),
            dependencies,
            sites: Sites::capture(f, &driver.decisions, before, &targets)?,
            scheme: Function::capture_with(s, Some(file), &targets)?,
        })
    }

    fn restore(
        self,
        link: &Link,
        f: &Definition,
        candidates: &[usize],
        slots: &[Slot],
    ) -> Option<Ready> {
        if self.source != link.source_id(&f.body)
            || self.position != f.position
            || self.offset != u32::from(f.body.text_range().start())
            || self.dependencies.len() != f.references.len()
        {
            return None;
        }
        let file = &link.sources.get(self.source.checked_sub(1)?)?.1;
        let mut dependencies = Candidates::new();
        let mut targets = Targets::default();
        for (token, ordinal) in f.references.iter().zip(self.dependencies) {
            let j = *candidates.get(ordinal)?;
            let Slot::Ready(target) = &slots[j] else {
                return None;
            };
            dependencies.push(j);
            targets.insert(head_position(token)?, target.scheme.as_ref());
        }
        Some(Ready {
            dependencies,
            scheme: Arc::new(self.scheme.restore_with(Some(file), &targets)?),
            plans: self.sites.restore(f, &targets)?,
        })
    }
}

// global_call and the representation graph key the expression node.
// In an infix right operand that node can include leading whitespace.
fn head_position(token: &yu_syntax::SyntaxToken) -> Option<u32> {
    Some(token.parent()?.text_range().start().into())
}
