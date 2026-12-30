//! ModuleInterfaceCache.Demand.sleeping_exact. Between partitions of
//! one group, published schemes and initialized slots are immutable.
//! A new group needs the original request and a fresh edge lookup.
use super::*;

#[derive(Clone, Copy, Default)]
pub(super) enum Missing {
    #[default]
    None,
    Blocked(usize),
    Retry,
}

impl Missing {
    pub(super) fn wait(&mut self, target: usize) {
        match self {
            Self::None => *self = Self::Blocked(target),
            Self::Blocked(i) if *i == target => (),
            _ => *self = Self::Retry,
        }
    }
}

impl Driver<'_> {
    pub(in super::super) fn suspendable(&self) -> bool {
        matches!(
            self.selections,
            None | Some(editor::Members::Inspect { .. })
        )
    }
}

impl Schedule {
    // An optional lookup can change the path to a later blocking read.
    // Do not infer a dependency edge from a method that wasn't selected.
    pub(super) fn published<'a>(&mut self, f: &'a Definition) -> Option<&'a Arc<Scheme>> {
        let s = f.inferred.get();
        if s.is_none() {
            match self.ids.get(&std::ptr::from_ref(f)) {
                Some(&target) => self.blocker.wait(target),
                None => self.blocker = Missing::Retry,
            }
        }
        s
    }

    pub(super) fn candidate<'a>(&'a mut self, f: &'a Definition) -> Option<&'a Arc<Scheme>> {
        self.published(f)
            .or_else(|| self.preview.as_ref()?.get(&std::ptr::from_ref(f)))
    }
}

// Only the linked header pass and its initializer cuts share this
// table. Immutable slots keep all recorded definitions alive. A group
// index is not stable between cuts, so retain the actual declaration.
#[derive(Default)]
pub(in super::super) struct LinkedWaits {
    definitions: rustc_hash::FxHashMap<*const Definition, Held<Rc<Definition>>>,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
struct Held<T> {
    recursive: bool,
    missing: Option<T>,
    requested: bool,
}

// Header positions are meaningful only after Checked::matches has
// verified the complete group. Never retain an old Definition or
// interpret a missing target outside the group as no dependency.
#[derive(Default)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(super) struct SavedWaits(Vec<(usize, Held<usize>)>);

impl SavedWaits {
    pub(super) fn confined_to(&self, kept: &[bool]) -> bool {
        self.0
            .iter()
            .all(|(i, h)| kept[*i] && h.missing.is_none_or(|j| kept[j]))
    }
}

impl LinkedWaits {
    pub(super) fn save(&self, group: &[Rc<Definition>]) -> SavedWaits {
        if self.definitions.is_empty() {
            return SavedWaits::default();
        }
        let ids: rustc_hash::FxHashMap<_, _> = group
            .iter()
            .enumerate()
            .map(|(i, f)| (Rc::as_ptr(f), i))
            .collect();
        SavedWaits(
            self.definitions
                .iter()
                .filter_map(|(f, held)| {
                    let missing = match &held.missing {
                        Some(target) => Some(*ids.get(&Rc::as_ptr(target))?),
                        None => None,
                    };
                    Some((
                        *ids.get(f)?,
                        Held {
                            missing,
                            recursive: held.recursive,
                            requested: held.requested,
                        },
                    ))
                })
                .collect(),
        )
    }

    pub(super) fn restore(&mut self, group: &[Rc<Definition>], saved: &SavedWaits) {
        debug_assert!(self.definitions.is_empty());
        self.definitions.extend(saved.0.iter().map(|(i, held)| {
            (
                Rc::as_ptr(&group[*i]),
                Held {
                    missing: held.missing.map(|j| group[j].clone()),
                    recursive: held.recursive,
                    requested: held.requested,
                },
            )
        }));
    }
}

pub(super) struct Suspensions<'a> {
    targets: Vec<(Missing, bool)>,
    linked: Option<&'a mut LinkedWaits>,
}

impl<'a> Suspensions<'a> {
    pub(super) fn new(linked: Option<&'a mut LinkedWaits>) -> Self {
        Self {
            targets: Vec::new(),
            linked,
        }
    }

    pub(super) fn waiting(
        &self,
        component: &[usize],
        group: &[Rc<Definition>],
        schedule: &mut Schedule,
    ) -> bool {
        let [i] = component else { return false };
        let f = &group[*i];
        let recursive = f.recursive.get();
        let waiting = match self.targets.get(*i) {
            Some((Missing::Blocked(target), was)) if *was == recursive => {
                group[*target].inferred.get().is_none()
            }
            Some((Missing::None, was)) if *was == recursive => true,
            _ => {
                let Some(held) = self
                    .linked
                    .as_ref()
                    .and_then(|s| s.definitions.get(&Rc::as_ptr(f)))
                else {
                    return false;
                };
                if held.recursive != recursive {
                    return false;
                }
                if let Some(target) = &held.missing {
                    if target.inferred.get().is_some() {
                        return false;
                    }
                    // Replay a required read in this group's numbering.
                    // It may close a cycle and wake both components.
                    if held.requested {
                        schedule.defer(*i, Rc::as_ptr(target));
                    }
                }
                true
            }
        };
        #[cfg(test)]
        if waiting {
            tests::SKIPPED.update(|n| n + 1);
        }
        waiting
    }

    pub(super) fn record(
        &mut self,
        component: &[usize],
        group: &[Rc<Definition>],
        schedule: &Schedule,
        missed_slot: bool,
    ) {
        let [i] = component else { return };
        let f = &group[*i];
        let recursive = f.recursive.get();
        if self.targets.is_empty() {
            if matches!(schedule.blocker, Missing::Retry) {
                return;
            }
            self.targets.resize(group.len(), (Missing::Retry, false));
        }
        self.targets[*i] = (schedule.blocker, recursive);
        if !missed_slot
            && f.module_binding
            && let Some(set) = &mut self.linked
        {
            let missing = match schedule.blocker {
                Missing::None => None,
                Missing::Blocked(target) => Some(group[target].clone()),
                Missing::Retry => return,
            };
            set.definitions.insert(
                Rc::as_ptr(f),
                Held {
                    recursive,
                    missing,
                    requested: schedule.requested,
                },
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    thread_local! {
        pub(super) static SKIPPED: Cell<usize> = const { Cell::new(0) };
    }

    #[test]
    fn publishing_a_method_wakes_its_client_but_not_an_unrelated_capture() {
        let lib = Prelude::standard().unwrap();
        let src = r#"struct shift {n:int} with:
    our s.add y = s.n+y
    our s.step = s.add 1
my seed = {say "seed"; 1+2}
my inner x = x+seed
our demand x = inner x
say (demand 5,(shift {n:7}).step)"#;
        SKIPPED.take();
        let script = lib.compile_script(src.into()).unwrap();
        assert!(SKIPPED.take() > 0);
        let mut out = Vec::new();
        script.run(&mut out, 100).unwrap();
        assert_eq!(out, b"seed\n(8, 8)\n");
    }

    #[test]
    fn a_new_cycle_must_reopen_both_methods() {
        let lib = Prelude::standard().unwrap();
        let src = r#"struct shift {n:int} with:
    our s.left k = if k == 0: s.n else: s.right (k-1)
    our s.right k = if k == 0: s.n+1 else: s.left (k-1)
my v = shift {n:7}
say (v.left 2,v.right 2)"#;
        let script = lib.compile_script(src.into()).unwrap();
        let mut out = Vec::new();
        script.run(&mut out, 100).unwrap();
        assert_eq!(out, b"(7, 8)\n");
    }

    #[test]
    fn a_new_cut_replays_only_required_edges_in_the_new_numbering() {
        let lib = Prelude::standard().unwrap();
        let mut d = lib.driver().unwrap();
        let root = lib.surface("pub a x=x\npub b x=x".into()).unwrap().root;
        let mut group = root
            .descendants()
            .filter(|n| n.kind() == K::BindingStatement)
            .enumerate()
            .map(|(i, n)| {
                let (_, value) = d.binding(&mut Env::at(Some(i)), &n, None).unwrap();
                value.row_definition().unwrap().clone()
            })
            .collect::<Vec<_>>();
        assert_eq!(group.len(), 2);
        let schedule = |fs: &[Rc<Definition>]| Schedule {
            ids: fs
                .iter()
                .enumerate()
                .map(|(i, f)| (Rc::as_ptr(f), i))
                .collect(),
            edges: Rc::new(vec![Candidates::new(); fs.len()]),
            ..Schedule::default()
        };
        for requested in [false, true] {
            let mut waits = LinkedWaits::default();
            let mut first = schedule(&group);
            assert!(first.published(&group[1]).is_none());
            if requested {
                first.defer(0, Rc::as_ptr(&group[1]));
            }
            Suspensions::new(Some(&mut waits)).record(&[0], &group, &first, false);
            group.swap(0, 1);
            let mut next = schedule(&group);
            let suspended = Suspensions::new(Some(&mut waits));
            assert!(suspended.waiting(&[1], &group, &mut next));
            assert_eq!(next.changed, requested);
            assert_eq!(
                next.edges[1].as_slice(),
                if requested { &[0][..] } else { &[] }
            );
            assert!(!suspended.waiting(&[1, 0], &group, &mut next));
            group[1].recursive.set(true);
            assert!(!suspended.waiting(&[1], &group, &mut next));
            group[1].recursive.set(false);
        }
    }

    #[test]
    fn a_header_hit_rebinds_both_ends_and_drops_external_targets() {
        let lib = Prelude::standard().unwrap();
        let mut d = lib.driver().unwrap();
        let root = lib
            .surface("pub a x=x\npub b x=x\npub c x=x".into())
            .unwrap()
            .root;
        let mut allocate = || {
            root.descendants()
                .filter(|n| n.kind() == K::BindingStatement)
                .enumerate()
                .map(|(i, n)| {
                    let (_, value) = d.binding(&mut Env::at(Some(i)), &n, None).unwrap();
                    value.row_definition().unwrap().clone()
                })
                .collect::<Vec<_>>()
        };
        let first = allocate();
        let again = allocate();
        let mut waits = LinkedWaits::default();
        for (i, j) in [(0, 1), (1, 2)] {
            waits.definitions.insert(
                Rc::as_ptr(&first[i]),
                Held {
                    recursive: false,
                    missing: Some(first[j].clone()),
                    requested: true,
                },
            );
        }
        let saved = waits.save(&first[..2]);
        let mut restored = LinkedWaits::default();
        restored.restore(&again[..2], &saved);
        assert_eq!(restored.definitions.len(), 1);
        let held = &restored.definitions[&Rc::as_ptr(&again[0])];
        assert!(held.requested);
        assert!(Rc::ptr_eq(held.missing.as_ref().unwrap(), &again[1]));
    }

    #[test]
    fn more_than_one_missing_interface_invalidates_the_shortcut() {
        let mut probe = Missing::None;
        probe.wait(3);
        probe.wait(3);
        assert!(matches!(probe, Missing::Blocked(3)));
        probe.wait(4);
        probe.wait(3);
        assert!(matches!(probe, Missing::Retry));
    }
}
