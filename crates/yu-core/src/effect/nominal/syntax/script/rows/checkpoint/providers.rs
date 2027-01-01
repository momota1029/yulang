//! SharedProviders.partition_iff. Only live within a single run.
//! Keep the new driver's declarations and code indices. Match original
//! syntax and every dependency before installing the first scheme.
use super::*;
use rustc_hash::FxHashSet;
use std::cell::Cell;

#[derive(Default)]
pub(super) struct Shared {
    items: FxHashSet<Node>,
    saved: Cell<Option<Box<Transfer>>>,
}

struct Transfer {
    heads: Published,
    reads: Vec<Option<Node>>,
}

impl RunHeaders {
    pub fn new(items: &[Node]) -> Self {
        let mut run = Self::default();
        run.providers.items.extend(items.iter().cloned());
        run
    }

    pub fn sharing(&self) -> bool {
        !self.providers.items.is_empty()
    }

    pub fn solve_providers(
        &self,
        d: &mut Driver<'_>,
        group: &[Rc<Definition>],
        waits: Option<&mut LinkedWaits>,
    ) -> Check<()> {
        let Some(shared) = self.providers.select(d, group) else {
            return d.infer_linked_rows(group, waits);
        };
        let inputs = initial_flags(&shared);
        let mut schedule = Schedule {
            transferring: true,
            ..Schedule::default()
        };
        d.solve_with(group, &mut schedule, None, waits)?;
        if schedule.transferring
            && let Some(saved) = self.providers.capture(d, &shared, inputs)
        {
            self.providers.saved.set(Some(Box::new(saved)));
        }
        Ok(())
    }

    pub fn restore_providers(&self, d: &mut Driver<'_>, group: &[Rc<Definition>]) -> bool {
        let Some(saved) = self.providers.saved.take() else {
            return false;
        };
        let Some(shared) = self.providers.select(d, group) else {
            return false;
        };
        let heads = saved.heads;
        // Statement positions and recursive program indices are local to
        // each view. The source body and reference targets are not.
        if !heads
            .headers
            .iter()
            .zip(&shared)
            .all(|(h, f)| h.body == f.body && h.initial == f.recursive.get())
            || reads(d, &shared).as_ref() != Some(&saved.reads)
            || heads.live_calls != live_calls(&heads.headers, &heads.plans)
            || !graph::representations::closed_calls(
                heads.headers.iter().filter_map(|h| h.scheme.as_ref()),
                &heads.plans,
            )
        {
            return false;
        }
        heads.install(&shared, None);
        d.decisions.copy_sites(&heads.plans, |_| true);
        #[cfg(test)]
        RESTORED.update(|n| n + shared.len());
        true
    }
}

impl Shared {
    fn contains(&self, site: &Node) -> bool {
        site.ancestors()
            .any(|n| n.kind() == K::BindingStatement && self.items.contains(&n))
    }

    fn select(&self, d: &Driver<'_>, group: &[Rc<Definition>]) -> Option<Vec<Rc<Definition>>> {
        if !Published::eligible(d, group) || !d.arrays.is_empty() {
            return None;
        }
        let shared: Vec<_> = group
            .iter()
            .filter(|f| self.contains(&f.body))
            .cloned()
            .collect();
        (shared.len() == self.items.len()
            && shared
                .iter()
                .all(|f| f.receiver.is_none() && f.lifted.get().is_none()))
        .then_some(shared)
    }

    fn capture(
        &self,
        d: &Driver<'_>,
        shared: &[Rc<Definition>],
        inputs: Vec<bool>,
    ) -> Option<Transfer> {
        if d.stored.active()
            || !d.arrays.is_empty()
            || !d.decisions.reference_keys.borrow().is_empty()
            || shared
                .iter()
                .any(|f| f.inferred.get().is_none() || f.lifted.get().is_some())
        {
            return None;
        }
        let reads = reads(d, shared)?;
        let plans = d.decisions.project(|site| self.contains(site))?;
        if !plans.local_groups.is_empty() {
            return None;
        }
        let heads = Published::freeze(shared, inputs, None, std::borrow::Cow::Owned(plans))?;
        Some(Transfer { heads, reads })
    }
}

// Every resolved read of a shared declaration stays within the shared
// set. Keep negative lookups too. The bodies identify the same ordered
// tokens on both sides, including shadowing and repeated occurrences.
fn reads(d: &Driver<'_>, shared: &[Rc<Definition>]) -> Option<Vec<Option<Node>>> {
    let ids: FxHashSet<_> = shared.iter().map(Rc::as_ptr).collect();
    let mut reads = Vec::new();
    for f in shared {
        for (_, value) in d.declaration_reads(f) {
            reads.push(match value {
                None => None,
                Some(v) => {
                    let target = v.row_definition()?;
                    if !ids.contains(&Rc::as_ptr(target)) {
                        return None;
                    }
                    Some(target.body.clone())
                }
            });
        }
    }
    Some(reads)
}

#[cfg(test)]
thread_local! {
    static RESTORED: Cell<usize> = const { Cell::new(0) };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::effect::nominal::syntax::script::{Host, ScriptError};

    #[test]
    fn shared_providers_keep_original_declarations_in_both_orders() {
        let lib = Prelude::standard().unwrap();
        for source in [
            "my a x = x+1\nmy b x = a x+1\nsay: b 39\nmy later x = b x",
            "my later x = b x\nmy a x = x+1\nmy b x = a x+1\nsay: b 39",
            "my other x = x+1\nmy a x = x+1\nmy b x = a x+1\nsay: b (other 38)\nmy later x = b x",
        ] {
            RESTORED.take();
            let mut output = Vec::new();
            lib.run_at(source.into(), None, &mut output, 4096, Host::Native, &[])
                .unwrap();
            assert_eq!(output, b"41\n");
            assert_eq!(RESTORED.take(), 2, "{source}");
        }
    }

    #[test]
    fn shared_providers_preserve_the_late_consumers_diagnostic() {
        let lib = Prelude::standard().unwrap();
        let source = "my later x = a (1 2)\nmy a x = x+1\nsay: a 40";
        let check = lib.check_at(source.into(), None, false).err().unwrap();
        RESTORED.take();
        let mut output = Vec::new();
        let result = lib.run_at(source.into(), None, &mut output, 4096, Host::Native, &[]);
        let Err(ScriptError::AfterRun(error)) = result else {
            panic!("{result:?}")
        };
        assert_eq!(output, b"41\n");
        assert_eq!(error.range, check.range);
        assert_eq!(error.cause, check.cause);
        assert_eq!(RESTORED.take(), 1);
    }
}
