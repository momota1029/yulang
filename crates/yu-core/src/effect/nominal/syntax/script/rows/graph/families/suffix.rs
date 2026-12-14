//! §5.3. A continuation starts strictly after the triggering request.
//! Suppress only value edges, retaining the signed row upper bound.
use super::*;

impl Resume {
    fn targets(cuts: &HashMap<Id, Self>) -> Arc<[Key]> {
        let mut keys = Vec::new();
        for cut in cuts.values() {
            match cut {
                Self::Arm(k) | Self::Projected(k, None) => keys.push(*k),
                Self::Projected(_, Some(group)) => keys.extend_from_slice(group),
            }
        }
        keys.sort_unstable();
        keys.dedup();
        keys.into()
    }

    // For a matching arm, a second occurrence of the same key is
    // required. For a different arm, count both the trigger and the
    // new key. A projected cut only applies to its own result key.
    fn blocks(&self, key: Key, single: bool, joint: bool) -> bool {
        match self {
            Self::Arm(k) => {
                if *k == key {
                    single
                } else {
                    joint
                }
            }
            Self::Projected(k, group) => *k == key && if group.is_some() { joint } else { single },
        }
    }
}

impl Graph {
    pub(in super::super) fn has_suffixes(&self) -> bool {
        self.families
            .as_ref()
            .is_some_and(|f| !f.suffixes.is_empty())
    }

    pub(in super::super::super) fn suffix(&mut self, action: Id, cut: Resume) -> Id {
        let raw = self.row();
        self.include(action, raw);
        self.families
            .get_or_insert_default()
            .suffixes
            .insert(raw, cut);
        raw
    }

    pub(super) fn empty_suffixes(&self, cuts: &HashMap<Id, Resume>) -> HashSet<(Id, Key)> {
        let mut empty = HashSet::new();
        if cuts.is_empty() {
            return empty;
        }
        let keys = Resume::targets(cuts);
        let joint = (keys.len() > 1).then(|| self.occurrence_counts(&keys, None));
        for &key in &*keys {
            let count = self.occurrence_counts(&[key], None);
            for (&row, cut) in cuts {
                if cut.blocks(
                    key,
                    count.values[row] < 2,
                    joint.as_ref().is_some_and(|c| c.values[row] < 2),
                ) {
                    empty.insert((row, key));
                }
            }
        }
        empty
    }

    pub(in super::super) fn project_suffixes(&self, to: Id, atoms: &[Atom]) -> Box<[(Id, Resume)]> {
        let Some(f) = &self.families else {
            return Box::default();
        };
        if f.suffixes.is_empty() {
            return Box::default();
        }
        let keys = Resume::targets(&f.suffixes);
        let mut paths = Vec::new();
        let mut seen = HashSet::new();
        for atom in atoms {
            let Atom::Return(from, Transport::Call, removed, None) = atom else {
                continue;
            };
            let Some(grant) = self.contract(*from) else {
                continue;
            };
            let joint = std::cell::OnceCell::new();
            for &key in &*keys {
                if !grant.permission.allows(key.0) || removed.contains(&key) {
                    continue;
                }
                let count = self.occurrence_counts(&[key], Some(*from));
                // Prefer a bound on just this operation. Use the
                // stronger premise only if another arm can bypass it.
                for grouped in [false, true] {
                    if grouped && keys.len() == 1 {
                        break;
                    }
                    seen.clear();
                    let bypass = self.filtered(
                        *from,
                        key,
                        &mut seen,
                        |i| {
                            f.suffixes.get(&i).is_some_and(|cut| {
                                cut.blocks(
                                    key,
                                    count.values[i] < 2,
                                    grouped
                                        && joint
                                            .get_or_init(|| {
                                                self.occurrence_counts(&keys, Some(*from))
                                            })
                                            .values[i]
                                            < 2,
                                )
                            })
                        },
                        |i| i == to,
                    );
                    if !bypass {
                        paths.push((*from, Resume::Projected(key, grouped.then(|| keys.clone()))));
                        break;
                    }
                }
            }
        }
        paths.sort_unstable();
        paths.dedup();
        paths.into()
    }
}
