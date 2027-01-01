//! CheckedPrefix.Bundled.Delayed.replay_exact. The current driver still
//! executes initializers, computes ready groups and partitions every SCC.
//! Only successful, independent publications can replace a solve.
use super::*;
use std::collections::VecDeque;

#[derive(Default)]
pub(in super::super) enum Delayed {
    #[default]
    Ordinary,
    Recording {
        verified: usize,
    },
    Replay(Rc<Replay>, usize),
}

#[derive(Serialize, Deserialize)]
pub(in super::super) struct Stage {
    cut: Option<usize>,
    group: Vec<usize>,
    restricted: bool,
    tracking: bool,
    visits: usize,
    records: Vec<Record<Stored>>,
}

#[derive(Serialize, Deserialize)]
struct Record<T, B = Site> {
    // Allocations made by ordinary solves since the previous record.
    prior: Vec<B>,
    visit: usize,
    references: usize,
    changes: T,
}

pub(in super::super::super::super) struct Pass {
    visits: usize,
    mode: Mode,
}

enum Mode {
    Build {
        references: usize,
        plans: Option<Box<Decisions>>,
        records: Vec<Record<Published>>,
    },
    Read(VecDeque<Record<Published, Node>>),
    Miss,
}

impl Delayed {
    pub(in super::super) fn check(
        &mut self,
        key: &Context,
        d: &mut Driver<'_>,
        group: &[Rc<Definition>],
        waits: Option<&mut LinkedWaits>,
        cut: Option<usize>,
    ) -> Check<()> {
        if matches!(self, Self::Ordinary) {
            return d.infer_linked_rows(group, waits);
        }
        // A delayed entry function can join the same queue. Do not
        // split it off or change the order of inference diagnostics.
        let link = d.link.expect("linked programs");
        let slots = group
            .iter()
            .map(|f| link.in_bundled_program(&f.body).then_some(f.position)?)
            .collect::<Option<Vec<_>>>();
        let Some(slots) = slots else {
            *self = Self::Ordinary;
            return d.infer_linked_rows(group, waits);
        };
        let restricted = d.stored.active();
        let tracking = waits.is_some() && !restricted;
        let mut expected = 0;
        let mode = match self {
            Self::Ordinary => unreachable!(),
            Self::Recording { .. } => Mode::Build {
                references: 0,
                plans: None,
                records: Vec::new(),
            },
            Self::Replay(replay, next) => {
                let Some(step) = replay.steps.get(*next).filter(|s| {
                    s.cut == cut
                        && s.group == slots
                        && s.restricted == restricted
                        && s.tracking == tracking
                }) else {
                    *self = Self::Ordinary;
                    return d.infer_linked_rows(group, waits);
                };
                *next += 1;
                expected = step.visits;
                let records = step
                    .records
                    .iter()
                    .map(|r| {
                        Some(Record {
                            prior: r
                                .prior
                                .iter()
                                .map(|site| site.read(key))
                                .collect::<Option<_>>()?,
                            visit: r.visit,
                            references: r.references,
                            // Waits belong to the initial prefix. A delayed
                            // component is frozen and installed without them.
                            changes: r.changes.read(d, key, Default::default())?,
                        })
                    })
                    .collect::<Option<_>>();
                records.map_or(Mode::Miss, Mode::Read)
            }
        };
        let mut schedule = Schedule {
            delayed: Some(Box::new(Pass { visits: 0, mode })),
            ..Schedule::default()
        };
        d.solve_with(group, &mut schedule, None, waits.filter(|_| !restricted))?;
        let Pass { visits, mode } = *schedule.delayed.unwrap();
        match mode {
            Mode::Build { records, .. } => {
                // Reference identities count down from MAX. Store each
                // intervening binder once, in allocation order. Matching
                // lengths alone cannot distinguish reordered allocations.
                let Self::Recording { verified } = self else {
                    unreachable!()
                };
                let keys = d.decisions.reference_keys.borrow();
                let mut order: Vec<_> = keys.iter().collect();
                order.sort_unstable_by_key(|(_, id)| u64::MAX - **id);
                let records = records
                    .into_iter()
                    .filter_map(|r| {
                        let prior = order
                            .get(*verified..r.references)?
                            .iter()
                            .map(|(node, _)| Site::save(key, node))
                            .collect::<Option<_>>()?;
                        let added = r.changes.plans.reference_keys.borrow().len();
                        let changes = Stored::save(key, &r.changes)?;
                        *verified = r.references + added;
                        Some(Record {
                            prior,
                            visit: r.visit,
                            references: r.references,
                            changes,
                        })
                    })
                    .collect();
                generate::STAGES.with_borrow_mut(|steps| {
                    steps.push(Stage {
                        cut,
                        group: slots,
                        restricted,
                        tracking,
                        visits,
                        records,
                    })
                });
            }
            Mode::Read(rest) if rest.is_empty() && visits == expected => (),
            _ => *self = Self::Ordinary,
        }
        Ok(())
    }
}

impl Schedule {
    // A preceding ordinary solve may have discovered a new edge,
    // suspended a read or frozen a handler. Check the same boundary on
    // both sides, before publishing a recording and before reusing it.
    pub(in super::super::super::super) fn independent(&self) -> bool {
        !self.requested
            && !self.changed
            && !self.waiting
            && self.invalid.is_none()
            && self.missing.is_none()
            && self.frozen.is_empty()
            && self.reentry.is_none()
    }

    pub(in super::super::super::super) fn restore_delayed(
        &mut self,
        component: &[usize],
        group: &[Rc<Definition>],
        d: &mut Driver<'_>,
    ) -> bool {
        let independent = self.independent();
        self.delayed
            .as_mut()
            .is_some_and(|pass| pass.restore(component, group, d, independent))
    }
}

impl Pass {
    pub(in super::super::super::super) fn recording(&self) -> bool {
        matches!(self.mode, Mode::Build { .. })
    }

    pub(in super::super::super::super) fn published(&mut self, decisions: Decisions) {
        if let Mode::Build { plans, .. } = &mut self.mode {
            *plans = Some(Box::new(decisions));
        }
    }

    fn restore(
        &mut self,
        component: &[usize],
        group: &[Rc<Definition>],
        d: &mut Driver<'_>,
        independent: bool,
    ) -> bool {
        self.visits += 1;
        let records = match &mut self.mode {
            Mode::Build { references, .. } => {
                *references = d.decisions.reference_keys.borrow().len();
                return false;
            }
            Mode::Miss => return false,
            Mode::Read(records) => records,
        };
        let Some(next) = records.front() else {
            return false;
        };
        if next.visit > self.visits {
            return false;
        }
        let record = records.pop_front().unwrap();
        let changes = record.changes;
        let members: smallvec::SmallVec<[_; 2]> =
            component.iter().map(|&i| group[i].clone()).collect();
        let keys = d.decisions.reference_keys.borrow();
        if !independent
            || record.visit != self.visits
            || record.references != keys.len()
            || record.prior.len() > keys.len()
            || record.prior.iter().rev().enumerate().any(|(i, node)| {
                keys.get(node).copied() != Some(u64::MAX - (keys.len() - 1 - i) as u64)
            })
            || changes
                .plans
                .reference_keys
                .borrow()
                .keys()
                .any(|k| keys.contains_key(k))
            || members.iter().any(|f| f.inferred.get().is_some())
            || !changes.matches(&members)
        {
            self.mode = Mode::Miss;
            return false;
        }
        drop(keys);
        // The shared dispatch image binds every live call to a retained
        // owner. Unlike the single warm snapshot, no lookup of all globals
        // is needed for every component.
        changes.install(&members, None);
        d.decisions.copy_sites(&changes.plans, |_| true);
        #[cfg(test)]
        REPLAYED.update(|(n, k)| (n + 1, k + members.len()));
        true
    }

    pub(in super::super::super::super) fn record(
        &mut self,
        component: &[usize],
        group: &[Rc<Definition>],
        d: &Driver<'_>,
    ) {
        let Mode::Build {
            references,
            plans,
            records,
        } = &mut self.mode
        else {
            return;
        };
        let Some(mut plans) = plans.take() else {
            return;
        };
        let keys = d.decisions.reference_keys.borrow();
        if keys.len() > *references {
            plans.reference_keys.get_mut().extend(
                keys.iter()
                    .filter(|(_, v)| u64::MAX - **v >= *references as u64)
                    .map(|(k, v)| (k.clone(), *v)),
            );
        }
        let members: smallvec::SmallVec<[_; 2]> =
            component.iter().map(|&i| group[i].clone()).collect();
        if let Some(changes) = Published::freeze(
            &members,
            initial_flags(&members),
            None,
            std::borrow::Cow::Owned(*plans),
        ) {
            records.push(Record {
                prior: Vec::new(),
                visit: self.visits,
                references: *references,
                changes,
            });
        }
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static REPLAYED: std::cell::Cell<(usize,usize)> = const { std::cell::Cell::new((0,0)) };
}
