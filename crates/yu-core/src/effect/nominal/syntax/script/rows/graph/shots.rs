//! §§5.2–5.4, ScriptShots. A raw continuation and the residual are
//! two routes for the same action. Keep every route for visibility,
//! while counting the action once plus any repeated suffix.
use super::*;

mod dispatch;
mod scope;
pub(in super::super) use dispatch::ClausePath;
use dispatch::Dispatch;

#[derive(Clone, Default)]
pub(super) struct Shots {
    handlers: Vec<Scope>,
    // Edges omitted only from the multiplicity recurrence.
    duplicate: HashSet<(Id, Id)>,
    contracts: HashMap<Id, Contract>,
    self_calls: HashSet<Id>,
    pending: Vec<Pending>,
    visits: Vec<Visit>,
    aliases: HashSet<Id>,
}

#[derive(Clone)]
pub(super) struct Contract {
    source: Id,
    pub(super) plan: Arc<Replay>,
    // Before the join and any repetition due to reinstallation.
    pub(super) arms: Arc<[Id]>,
}

#[derive(Clone)]
struct Pending {
    action: Id,
    out: Id,
    plan: Arc<Replay>,
    body: Id,
    gate: Id,
}

#[derive(Clone)]
struct Visit {
    action: Id,
    gate: Id,
    plan: Arc<Replay>,
}

#[derive(Clone)]
struct Scope {
    action: Id,
    residual: Id,
    out: Id,
    queued: bool,
    dispatch: Dispatch,
}

impl Graph {
    pub(in super::super) fn shots(
        &mut self,
        action: Id,
        residual: Id,
        out: Id,
        queued: bool,
        clauses: Vec<ClausePath>,
    ) {
        if let Some(dispatch) = Dispatch::compile(self, out, clauses) {
            self.shots.get_or_insert_default().handlers.push(Scope {
                action,
                residual,
                out,
                queued,
                dispatch,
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

    pub(super) fn replay_contract(&self, latent: Id, atoms: &[Atom]) -> Option<&Contract> {
        let c = self.shots.as_ref()?.contracts.get(&latent)?;
        if self.repeated.contains(&latent) {
            return None;
        }
        let mut found = false;
        for a in atoms {
            match a {
                Atom::Return(id, _, _, None) if !found && c.source == *id => found = true,
                Atom::Op(..) if !c.arms.is_empty() => (),
                _ => return None,
            }
        }
        found.then_some(c)
    }

    pub(in super::super) fn replay_after(&mut self, action: Id, out: Id, plan: Arc<Replay>) -> Id {
        let (body, gate) = if plan.enter.is_empty() {
            (out, out)
        } else {
            let body = self.row();
            let gate = self.row();
            self.include(body, gate);
            self.include(gate, out);
            (body, gate)
        };
        self.shots.get_or_insert_default().pending.push(Pending {
            action,
            out,
            plan,
            body,
            gate,
        });
        body
    }

    pub(super) fn resolve_shots(&mut self) {
        let Some(mut shots) = self.shots.take() else {
            return;
        };
        let local: HashSet<_> = self.operations.iter().map(|(r, _)| *r).collect();
        for scope in std::mem::take(&mut shots.handlers) {
            scope.resolve(self, &local, &mut shots);
        }
        for p in std::mem::take(&mut shots.pending) {
            let action = p.action;
            let keys = p.plan.multi.as_slice();
            if let Some(formal) = self.forwarded_action(action, &local) {
                if !keys.is_empty() {
                    self.repeated.insert(action);
                }
                if !p.plan.enter.is_empty() {
                    self.repeated.insert(p.gate);
                }
                shots.contracts.insert(
                    p.out,
                    Contract {
                        source: formal,
                        plan: p.plan,
                        arms: Arc::from([p.body]),
                    },
                );
                continue;
            }
            if !keys.is_empty() {
                if !self.rows[action].is_empty()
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
                            self.replay_user(self.rows[alias][j], keys, &local);
                        }
                    }
                } else {
                    self.replay_user(action, keys, &local);
                }
            }
            if !p.plan.enter.is_empty() {
                shots.visits.push(Visit {
                    action,
                    gate: p.gate,
                    plan: p.plan,
                });
            }
        }
        // Keep the contract across aliases before SCC compression drops
        // the intervening edges. A second producer breaks this proof.
        let mut pending: Vec<_> = shots.contracts.keys().copied().collect();
        while let Some(at) = pending.pop() {
            for &to in self.next.get(at).into_iter().flatten() {
                if self.rows[to].as_slice() == [at]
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

    #[cfg(test)]
    pub(super) fn visit_witness(&self) -> Option<(Id, Id, families::count::Counts)> {
        let shots = self.shots.as_ref()?;
        let [p] = shots.visits.as_slice() else {
            return None;
        };
        Some((
            p.action,
            p.gate,
            self.visit_counts(&p.plan.enter, &shots.aliases),
        ))
    }

    // A repeated arm may itself supply a second trigger to an outer
    // handler. Each gate can be added at most once in this component.
    pub(super) fn resolve_visits(&mut self) {
        let Some(shots) = self.shots.as_ref() else {
            return;
        };
        if shots.visits.is_empty() {
            return;
        }
        let mut groups = HashMap::<&[Key], Vec<(Id, Id)>>::new();
        for p in &shots.visits {
            groups
                .entry(&p.plan.enter)
                .or_default()
                .push((p.action, p.gate));
        }
        loop {
            let mut changed = false;
            for (keys, sites) in &groups {
                if sites.iter().all(|(_, gate)| self.repeated.contains(gate)) {
                    continue;
                }
                let counts = self.visit_counts(keys, &shots.aliases);
                for &(action, gate) in sites {
                    if counts.values[action] == 2 {
                        changed |= self.repeated.insert(gate);
                    }
                }
            }
            if !changed {
                break;
            }
        }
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
