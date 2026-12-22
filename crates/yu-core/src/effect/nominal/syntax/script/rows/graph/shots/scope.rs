//! §§5.2–5.4, ScriptArmEffects. Separate the handler's own work
//! from paths that only resume or reinstall the same computation.
use super::*;

impl Scope {
    pub(super) fn resolve(self, g: &mut Graph, local: &HashSet<Id>, shots: &mut Shots) {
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
        let mut hits = HashSet::new();
        let mut multi = Vec::new();
        let mut back = false;
        let mut again = false;
        let mut separate =
            !local.contains(&self.out) && !local.contains(&input) && g.contract(self.out).is_none();
        let mut emissions = false;
        let mut repeat_test = false;
        let mut ends = vec![(input, false, false), (self.out, false, false)];
        let d = &self.dispatch;
        for c in &d.clauses {
            if let Some(test) = c.attempt {
                // After a complete miss the outside resumption
                // reinstates this search. A total fallback ends it.
                let forward = !g.handled[&self.residual].contains(&c.key);
                let guard = g.guard_source(test, local);
                g.stages(guard.unwrap_or(test), local, |part| {
                    ends.push((part, forward, guard.is_some()))
                });
            }
            g.stages(c.body, local, |part| ends.push((part, false, false)));
        }
        for (end, forward, guard) in ends {
            let body = end != input && end != self.out;
            let repeated = body && g.repeated.contains(&end);
            if repeated && !guard {
                return;
            }
            emissions |= body && local.contains(&end);
            repeat_test |= forward && local.contains(&end);
            for &from in &g.rows[end] {
                if end == self.out && (from == self.residual || from == d.join) {
                    continue;
                }
                let wire = self.wire(g, local, from);
                if end != input && wire == Some(self.out) {
                    if repeated {
                        return;
                    }
                    back = true;
                } else if let Some(raw) = wire
                    && let Some(key) = d.key(raw)
                {
                    again |= end == input;
                    // Each retry of a guard containing k can replay
                    // the suffix of this operation, never its prefix.
                    if !hits.insert(raw) || repeated {
                        multi.push(key);
                    }
                } else if body && self.independent(g, input, from) {
                    emissions = true;
                    repeat_test |= forward;
                    continue;
                } else {
                    // No subtraction from an opaque path. Such paths
                    // can also carry independent requests from the arm.
                    separate = false;
                    repeat_test |= forward;
                    continue;
                }
                paths.push((from, end));
            }
        }
        d.multiple(&hits, &mut multi);
        let recursive = shots.self_calls.contains(&self.out) || back || again;
        let revisit = (recursive && emissions) || repeat_test;
        // On recursive queue steps the next shot can have been
        // saved by a different request. Keep every route in that case.
        if self.queued && recursive {
            g.repeated.insert(self.out);
            return;
        }
        if recursive && (!separate || !again) {
            g.repeated.insert(d.join);
            return;
        }
        if g.repeated.contains(&self.out) && !shots.self_calls.contains(&self.out) {
            return;
        }
        if recursive {
            g.repeated.remove(&self.out);
        }
        shots.duplicate.extend(paths);
        if multi.is_empty() && !revisit {
            return;
        }
        multi.sort_unstable();
        multi.dedup();
        if separate && let Some(grant) = g.grants.get(&input) {
            // Any use in this component sees the conservative bound.
            // A fresh instance will know where these operations occur.
            multi.retain(|k| grant.permission.allows(k.0));
            let mut enter = Vec::new();
            let mut arms = Vec::new();
            for &(key, row) in &d.entries {
                arms.push(row);
                if revisit && grant.permission.allows(key.0) {
                    enter.push(key);
                }
            }
            if !enter.is_empty() {
                g.repeated.insert(d.join);
            }
            if !multi.is_empty() {
                g.repeated.insert(self.residual);
            }
            if !multi.is_empty() || !enter.is_empty() {
                shots.contracts.insert(
                    self.out,
                    Contract {
                        source: input,
                        plan: Arc::new(Replay { multi, enter }),
                        arms: arms.into(),
                    },
                );
            }
        } else {
            if revisit {
                let enter = d.entries.iter().map(|&(key, _)| key).collect();
                shots.visits.push(Visit {
                    action: self.action,
                    gate: d.join,
                    plan: Arc::new(Replay {
                        multi: Vec::new(),
                        enter,
                    }),
                });
            }
            if !multi.is_empty() {
                g.replay_user(self.action, &multi, local);
            }
        }
    }

    // A row with a hidden use of the action cannot be charged as
    // ordinary arm work. This also rules out open callback parameters.
    fn independent(&self, g: &Graph, input: Id, start: Id) -> bool {
        let mut seen = HashSet::new();
        let mut pending = vec![start];
        while let Some(i) = pending.pop() {
            if !seen.insert(i) {
                continue;
            }
            if i == input
                || i == self.action
                || i == self.out
                || g.grants.contains_key(&i)
                || g.exits.contains_key(&i)
                || self.dispatch.key(i).is_some()
            {
                return false;
            }
            pending.extend(&g.rows[i]);
        }
        true
    }

    // Only one branch of a choice is taken. It is a single use if
    // every incoming path leads to the same continuation exactly once.
    fn wire(&self, g: &Graph, local: &HashSet<Id>, start: Id) -> Option<Id> {
        let mut more = Vec::new();
        let mut target = None;
        let mut row = start;
        for _ in 0..g.rows.len() {
            if row == self.out || self.dispatch.key(row).is_some() {
                if row != self.out
                    && (g.rows[row].as_slice() != [self.action]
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
