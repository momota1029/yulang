//! §5.9, ScriptSuffix.Multiplicity.Replay. Order belongs to the
//! expression, not to the order in which delayed calls add row edges.
use super::super::super::junction;
use super::*;

#[derive(Clone)]
pub(super) struct Conditions {
    offers: [Key; 2],
    roots: Vec<Id>,
    parts: HashMap<Id, Vec<Id>>,
}

impl Graph {
    fn order(&mut self, offers: [Key; 2]) -> &mut Conditions {
        self.conditions.get_or_insert_with(|| {
            Box::new(Conditions {
                offers,
                roots: vec![],
                parts: HashMap::new(),
            })
        })
    }

    // The stage is a fresh sink. Marking it as repeated must never
    // change the callback itself, which can have other callers.
    pub(in super::super) fn stage(&mut self, parent: Id, stage: Id, offers: [Key; 2]) {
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
        self.order(family.offers).roots.push(action);
        self.residual(action, family.keys.to_vec(), to);
    }

    pub(super) fn replay_conditions(&mut self) {
        let Some(c) = &self.conditions else { return };
        // Concrete operations already obey shadowing and hygiene.
        // An open parameter contributes only through an allowed path.
        let mut may_offer = HashSet::new();
        let mut seen = HashSet::new();
        for (&from, grant) in &self.grants {
            for key in c.offers {
                if grant.permission.allows(key.0) {
                    self.walk(from, key, &mut seen, |row| {
                        may_offer.insert(row);
                        false
                    });
                }
            }
        }
        let offers = |id| {
            may_offer.contains(&id)
                || self
                    .visible(id)
                    .iter()
                    .any(|op| c.offers.contains(&(op.parent, op.op)))
        };
        if may_offer.is_empty()
            && !self
                .operations
                .iter()
                .any(|(_, op)| c.offers.contains(&(op.parent, op.op)))
        {
            return;
        }

        let locals: HashSet<_> = self.operations.iter().map(|(id, _)| *id).collect();
        let mut pending = Vec::new();
        let mut repeat = Vec::new();
        let mut ordered = Vec::new();
        // Generalization can forget order once a handler has run.
        // For a closed helper passed into a later condition, preserve
        // evidence that no external operation follows an offer.
        let mut helpers = Vec::new();
        if self.families.is_some() {
            self.interface(self.members.iter().copied(), |i, pos| {
                if pos && let Some(a) = self.ports[i].arrow {
                    helpers.push(a.latent);
                }
            });
        }
        for (root, close) in c
            .roots
            .iter()
            .map(|&i| (i, true))
            .chain(helpers.into_iter().map(|i| (i, false)))
        {
            if !offers(root) {
                continue;
            }
            let mut again = false;
            let mut last = true;
            pending.push(root);
            while let Some(id) = pending.pop() {
                if !locals.contains(&id)
                    && let Some(parts) = c.parts.get(&id)
                    && self.rows[id] == *parts
                {
                    pending.extend(parts.iter().rev());
                    continue;
                }
                let offer = offers(id);
                let helper = !locals.contains(&id)
                    && matches!(self.rows[id].as_slice(), [from]
                    if self.offers_last.contains(from) && self.rows[*from].is_empty());
                // Unordered subexpressions are one opaque stage.
                if again || (offer && !helper) {
                    if close {
                        repeat.push(id);
                    } else if self.visible(id).iter().any(|op| op.parent != c.offers[0].0) {
                        last = false;
                    }
                }
                again |= offer;
            }
            if last && !close && again {
                ordered.push(root);
            }
        }
        self.repeated.extend(repeat);
        self.offers_last.extend(ordered);
    }
}
