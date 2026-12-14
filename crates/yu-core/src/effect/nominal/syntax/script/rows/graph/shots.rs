//! §§5.2–5.4, ScriptShots. A raw continuation and the residual are
//! two routes for the same action. Keep every route for visibility,
//! while counting the action once plus any repeated suffix.
use super::*;

#[derive(Clone, Default)]
pub(super) struct Shots {
    handlers: Vec<Scope>,
    // Edges omitted only from the multiplicity recurrence.
    duplicate: HashSet<(Id, Id)>,
    contracts: HashMap<Id, (Id, Arc<[Key]>)>,
    self_calls: HashSet<Id>,
    pending: Vec<(Id, Id, Arc<[Key]>)>,
    aliases: HashSet<Id>,
}

#[derive(Clone)]
struct Scope {
    action: Id,
    residual: Id,
    out: Id,
    arms: Vec<(Id, Key)>,
}

impl Graph {
    pub(in super::super) fn shots(
        &mut self,
        action: Id,
        residual: Id,
        out: Id,
        arms: Vec<(Id, Key)>,
    ) {
        if !arms.is_empty() {
            self.shots.get_or_insert_default().handlers.push(Scope {
                action,
                residual,
                out,
                arms,
            });
        }
    }

    pub(super) fn self_call(&mut self, at: Id) {
        self.shots.get_or_insert_default().self_calls.insert(at);
    }

    pub(super) fn forwarded_slot(&mut self, slot: Id) {
        if let Some(s) = &mut self.shots {
            s.aliases.insert(slot);
        }
    }

    pub(super) fn duplicate_shot(&self, from: Id, to: Id) -> bool {
        self.shots
            .as_ref()
            .is_some_and(|s| s.duplicate.contains(&(from, to)))
    }

    pub(super) fn replay_contract(&self, latent: Id, atoms: &[Atom]) -> Option<Arc<[Key]>> {
        let (from, keys) = self.shots.as_ref()?.contracts.get(&latent)?;
        let [Atom::Return(id, _, _, None)] = atoms else {
            return None;
        };
        (from == id).then(|| keys.clone())
    }

    pub(in super::super) fn replay_after(&mut self, action: Id, out: Id, keys: Arc<[Key]>) {
        self.shots
            .get_or_insert_default()
            .pending
            .push((action, out, keys));
    }

    pub(super) fn resolve_shots(&mut self) {
        let Some(mut shots) = self.shots.take() else {
            return;
        };
        let local: HashSet<_> = self.operations.iter().map(|(r, _)| *r).collect();
        for scope in std::mem::take(&mut shots.handlers) {
            scope.resolve(self, &local, &mut shots);
        }
        for (action, out, keys) in std::mem::take(&mut shots.pending) {
            if let Some(formal) = self.forwarded_action(action, &local) {
                self.repeated.insert(action);
                shots.contracts.insert(out, (formal, keys));
            } else if !self.rows[action].is_empty()
                && !local.contains(&action)
                && self.rows[action]
                    .iter()
                    .all(|id| shots.aliases.contains(id) && !self.exits.contains_key(id))
            {
                // Each forwarding slot represents separate applications,
                // never two adjacent parts of the same continuation.
                for i in 0..self.rows[action].len() {
                    let alias = self.rows[action][i];
                    for j in 0..self.rows[alias].len() {
                        self.replay_user(self.rows[alias][j], &keys, &local);
                    }
                }
            } else {
                self.replay_user(action, &keys, &local);
            }
        }
        // Keep the contract across aliases before SCC compression drops
        // the intervening edges. A second producer breaks this proof.
        let mut pending: Vec<_> = shots.contracts.keys().copied().collect();
        while let Some(at) = pending.pop() {
            for &to in self.next.get(at).into_iter().flatten() {
                if self.rows[to] == [at]
                    && !self.repeated.contains(&to)
                    && !local.contains(&to)
                    && self.contract(to).is_none()
                    && !shots.contracts.contains_key(&to)
                {
                    shots.contracts.insert(to, shots.contracts[&at].clone());
                    pending.push(to);
                }
            }
        }
        self.shots = Some(shots);
    }

    fn forwarded_action(&self, mut row: Id, local: &HashSet<Id>) -> Option<Id> {
        for _ in 0..self.rows.len() {
            if local.contains(&row)
                || self.repeated.contains(&row)
                || self.handled.contains_key(&row)
            {
                break;
            }
            if self.grants.contains_key(&row) {
                return self.rows[row].is_empty().then_some(row);
            }
            let [from] = self.rows[row].as_slice() else {
                break;
            };
            row = *from;
        }
        None
    }
}

impl Scope {
    fn resolve(self, g: &mut Graph, local: &HashSet<Id>, shots: &mut Shots) {
        // An inline catch of a formal computation can have an extra
        // input edge. Reinstallation feeds the formal, not this alias.
        let input = match g.rows[self.action].as_slice() {
            [r] if g.grants.contains_key(r)
                && g.contract(self.action).is_none()
                && !local.contains(&self.action)
                && !g.handled.contains_key(&self.action)
                && !g.repeated.contains(&self.action) =>
            {
                *r
            }
            _ => self.action,
        };
        if input == self.out || self.action == self.out {
            return;
        }
        let mut paths = Vec::new();
        let mut hits = HashMap::<Id, Key>::new();
        let mut multi = Vec::new();
        let mut back = false;
        let mut again = false;
        let mut pure =
            !local.contains(&self.out) && !local.contains(&input) && g.contract(self.out).is_none();
        for end in [input, self.out] {
            for &from in &g.rows[end] {
                if end == self.out && from == self.residual {
                    continue;
                }
                let wire = self.wire(g, local, from);
                if end == self.out && wire == Some(self.out) {
                    back = true;
                } else if let Some((raw, key)) = self.arms.iter().find(|(r, _)| Some(*r) == wire) {
                    again |= end == input;
                    if hits.insert(*raw, *key).is_some() {
                        multi.push(*key);
                    }
                } else {
                    // No subtraction from an opaque path. Such paths
                    // can also carry independent requests from the arm.
                    pure = false;
                    continue;
                }
                paths.push((from, end));
            }
        }
        let recursive = shots.self_calls.contains(&self.out) || back || again;
        if recursive && (!pure || !again) {
            return;
        }
        if g.repeated.contains(&self.out) && !shots.self_calls.contains(&self.out) {
            return;
        }
        if recursive {
            g.repeated.remove(&self.out);
        }
        shots.duplicate.extend(paths);
        if multi.is_empty() {
            return;
        }
        multi.sort_unstable();
        multi.dedup();
        if pure && let Some(grant) = g.grants.get(&input) {
            // Any use in this component sees the conservative bound.
            // A fresh instance will know where these operations occur.
            multi.retain(|k| grant.permission.allows(k.0));
            if !multi.is_empty() {
                g.repeated.insert(self.residual);
                shots.contracts.insert(self.out, (input, multi.into()));
            }
        } else {
            g.replay_user(self.action, &multi, local);
        }
    }

    // Only one branch of a choice is taken. It is a single use if
    // every incoming path leads to the same continuation exactly once.
    fn wire(&self, g: &Graph, local: &HashSet<Id>, start: Id) -> Option<Id> {
        let mut more = Vec::new();
        let mut target = None;
        let mut row = start;
        for _ in 0..g.rows.len() {
            if row == self.out || self.arms.iter().any(|(r, _)| *r == row) {
                if row != self.out
                    && (g.rows[row] != [self.action]
                        || local.contains(&row)
                        || g.contract(row).is_some()
                        || g.repeated.contains(&row))
                {
                    return None;
                }
                if target.is_some_and(|r| r != row) {
                    return None;
                }
                target = Some(row);
                let Some(next) = more.pop() else {
                    return target;
                };
                row = next;
                continue;
            }
            if local.contains(&row)
                || g.contract(row).is_some()
                || g.repeated.contains(&row)
                || g.handled.contains_key(&row)
                || row == self.action
            {
                return None;
            }
            let (source, rest) = g.rows[row].split_first()?;
            if !rest.is_empty() {
                if !g.choices.contains(&row) {
                    return None;
                }
                more.extend_from_slice(rest);
            }
            row = *source;
        }
        None
    }
}
