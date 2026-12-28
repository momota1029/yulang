//! §5.9, ScriptSuffix.Multiplicity.Replay. Order belongs to the
//! expression, not to the order in which delayed calls add row edges.
use super::super::super::junction;
use super::*;

#[derive(Clone)]
pub(super) struct Conditions {
    offers: Option<[Key; 2]>,
    roots: Vec<(Id, Id)>,
    // Index by the parent row only. Keep its ordered inputs inline
    // for the common one- and two-stage expressions, as in Graph::rows.
    parts: PortMap<Predecessors>,
}

impl Graph {
    fn order(&mut self, offers: Option<[Key; 2]>) -> &mut Conditions {
        self.conditions.get_or_insert_with(|| {
            Box::new(Conditions {
                offers,
                roots: vec![],
                parts: PortMap::default(),
            })
        })
    }

    // The stage is a fresh sink. Marking it as repeated must never
    // change the callback itself, which can have other callers.
    pub(in super::super) fn stage(&mut self, parent: Id, stage: Id, offers: Option<[Key; 2]>) {
        self.order(offers)
            .parts
            .entry(parent)
            .or_default()
            .push(stage);
        self.include(stage, parent);
    }

    pub(in super::super) fn close_condition(
        &mut self,
        action: Id,
        family: &junction::Family,
        to: Id,
    ) {
        let filter = self.residual(action, family.keys.to_vec(), to);
        self.order(Some(family.offers)).roots.push((filter, action));
    }

    // Only unwrap a guard's own delimiter. Pattern defaults or other
    // work on the same row must still be accounted for separately.
    pub(super) fn guard_source(&self, test: Id, local: &HashSet<Id>) -> Option<Id> {
        let [filter] = self.rows[test].as_slice() else {
            return None;
        };
        let roots = &self.conditions.as_ref()?.roots;
        // Residual rows are allocated in increasing order.
        let i = roots.binary_search_by_key(filter, |&(f, _)| f).ok()?;
        let (_, action) = roots[i];
        (!local.contains(&test)
            && !self.repeated.contains(&test)
            && self.rows[*filter].as_slice() == [action])
        .then_some(action)
    }

    pub(super) fn replay_user(&mut self, mut action: Id, keys: &[Key], local: &HashSet<Id>) {
        // The opened computation is a fresh sink. Descend to the actual
        // expression only if this is its only predecessor.
        let visible = self.triggers(keys);
        if !self.can_offer(action, keys, &visible) {
            return;
        }
        if self.opened.contains_key(&action)
            && !self.grants.contains_key(&action)
            && !local.contains(&action)
            && let [arg] = self.rows[action].as_slice()
        {
            action = *arg;
        }
        let mut after = false;
        let mut repeated = Vec::new();
        self.stages(action, local, |stage| {
            let trigger = self.can_offer(stage, keys, &visible);
            let last = !visible.contains(&stage) && self.trigger_last(stage, keys, local);
            if after || (trigger && !last) {
                repeated.push(stage)
            }
            after |= trigger;
        });
        self.repeated.extend(repeated);
    }

    fn trigger_last(&self, stage: Id, keys: &[Key], local: &HashSet<Id>) -> bool {
        // A lone request is the trigger itself. No shot can perform
        // that request again by resuming the continuation it supplied.
        let lone = |r: Id| {
            self.rows[r].is_empty() && self.contract(r).is_none() && self.visible(r).len() == 1
        };
        if lone(stage) {
            return true;
        }
        let [from] = self.rows[stage].as_slice() else {
            return false;
        };
        if local.contains(&stage) {
            return false;
        }
        // A choice of single requests has no suffix to copy either.
        // Inspect the arms separately, before visible union merges them.
        if self.choices.contains(from) {
            return self.rows[*from].iter().all(|&arm| {
                lone(arm)
                    || (!local.contains(&arm)
                        && matches!(self.rows[arm].as_slice(), [source] if lone(*source)))
            });
        }
        if !self.rows[*from].is_empty() {
            return false;
        }
        if lone(*from) {
            return true;
        }
        let Some(Last::Operation(last)) = self.last.get(from) else {
            return false;
        };
        self.visible(stage).iter().all(|op| {
            let key = (op.parent, op.op);
            key == *last || !keys.contains(&key)
        })
    }

    // A sealed helper can be passed to a handler whose keys are not
    // known yet. Retain a final key only if it never appeared earlier.
    fn last_key(&self, root: Id, local: &HashSet<Id>) -> Option<Key> {
        if self.visible(root).len() < 2 {
            return None;
        }
        let mut seen = HashSet::new();
        let mut last = None;
        self.stages(root, local, |stage| {
            let ops = self.visible(stage);
            if let [op] = ops {
                let key = (op.parent, op.op);
                last = seen.insert(key).then_some(key);
            } else if !ops.is_empty() {
                last = None;
                seen.extend(ops.iter().map(|op| (op.parent, op.op)));
            }
        });
        last
    }

    pub(super) fn stages(&self, root: Id, local: &HashSet<Id>, mut emit: impl FnMut(Id)) {
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            if !local.contains(&id)
                && let Some(parts) = self.conditions.as_ref().and_then(|c| c.parts.get(&id))
                && self.rows[id].as_slice() == parts.as_slice()
            {
                pending.extend(parts.iter().rev());
            } else {
                emit(id);
            }
        }
    }

    fn triggers(&self, keys: &[Key]) -> HashSet<Id> {
        // Concrete operations already obey shadowing and hygiene.
        // An open parameter contributes only through an allowed path.
        let mut may_offer = HashSet::new();
        let mut seen = HashSet::new();
        for (&from, grant) in &self.grants {
            for &key in keys {
                if grant.permission.allows(key.0) {
                    self.walk(from, key, &mut seen, |row| {
                        may_offer.insert(row);
                        false
                    });
                }
            }
        }
        may_offer
    }

    fn can_offer(&self, id: Id, keys: &[Key], open: &HashSet<Id>) -> bool {
        open.contains(&id)
            || self
                .visible(id)
                .iter()
                .any(|op| keys.contains(&(op.parent, op.op)))
    }

    pub(super) fn replay_conditions(&mut self) {
        let Some(c) = &self.conditions else { return };
        let keys = c.offers.as_ref().map_or(&[][..], |xs| xs.as_slice());
        let may_offer = self.triggers(keys);
        let offers = |id| self.can_offer(id, keys, &may_offer);
        let has_helpers = self.families.is_some() && self.operations.len() > 1;
        if !has_helpers
            && may_offer.is_empty()
            && !self
                .operations
                .iter()
                .any(|(_, op)| keys.contains(&(op.parent, op.op)))
        {
            return;
        }

        let locals: HashSet<_> = self.operations.iter().map(|(id, _)| *id).collect();

        let mut repeat = Vec::new();
        let mut ordered = Vec::new();
        // Generalization can forget order once a handler has run.
        // For a closed helper passed into a later condition, preserve
        // evidence that no external operation follows an offer.
        let mut helpers = Vec::new();
        if has_helpers {
            self.interface(self.members.iter().copied(), |i, pos| {
                if pos && let Some(a) = self.ports[i].arrow {
                    helpers.push(a.latent);
                }
            });
        }
        for (root, close) in c
            .roots
            .iter()
            .map(|&(_, i)| (i, true))
            .chain(helpers.into_iter().map(|i| (i, false)))
        {
            if !close && let Some(key) = self.last_key(root, &locals) {
                ordered.push((root, Last::Operation(key)));
            }
            if !offers(root) {
                continue;
            }
            let mut again = false;
            let mut last = true;
            self.stages(root, &locals, |id| {
                let offer = offers(id);
                let helper = !locals.contains(&id)
                    && matches!(self.rows[id].as_slice(), [from]
                    if matches!(self.last.get(from), Some(Last::Junction)) && self.rows[*from].is_empty());
                // Unordered subexpressions are one opaque stage.
                if again || (offer && !helper) {
                    if close {
                        repeat.push(id);
                    } else if self.visible(id).iter().any(|op| !keys.iter().any(|k| k.0==op.parent)) {
                        last = false;
                    }
                }
                again |= offer;
            });
            if last && !close && again {
                ordered.push((root, Last::Junction));
            }
        }
        self.repeated.extend(repeat);
        self.last.extend(ordered);
    }
}

#[cfg(test)]
#[test]
fn a_probe_can_extend_an_ordered_row_without_reordering_or_changing_its_source() {
    let mut g = Graph::default();
    let [root, nested, a, b, c, d] = std::array::from_fn(|_| g.row());
    g.stage(root, nested, None);
    g.stage(root, c, None);
    g.stage(nested, a, None);
    g.stage(nested, b, None);
    let order = |graph: &Graph| {
        let mut seen = Vec::new();
        graph.stages(root, &HashSet::new(), |i| seen.push(i));
        seen
    };
    let mut probe = g.snapshot();
    probe.stage(root, d, None);
    assert_eq!(order(&probe), [a, b, c, d]);
    assert_eq!(order(&g), [a, b, c]);

    // An edge from a delayed call invalidates the subexpression's order.
    let other = probe.row();
    probe.include(other, nested);
    assert_eq!(order(&probe), [nested, c, d]);
}
