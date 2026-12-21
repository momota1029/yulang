//! §6.5. A conversion checks a source and produces a distinct result.
//! Only expected types introduce these boundaries, never ordinary flow.
use super::*;

#[derive(Clone)]
pub(super) struct Boundaries {
    rules: Rc<Casts>,
    pending: Vec<(Id, Id)>,
}

enum Domain {
    Scalar(Base),
    Struct(Head),
}

impl Graph {
    pub(in super::super) fn with_casts(d: &Driver<'_>) -> Self {
        Self {
            evidence: d.evidence.clone(),
            casts: (!d.casts.is_empty()).then(|| {
                Box::new(Boundaries {
                    rules: d.casts.clone(),
                    pending: Vec::new(),
                })
            }),
            ..Self::with_outputs(&d.attached)
        }
    }

    fn ground_name(&self, id: Id, input: bool) -> Option<&str> {
        if let Some((head, _)) = self.variants.get(&id) {
            return (head.layout.as_ref()?.arity == 0).then_some(&head.name);
        }
        // An opened input contributes only its upper bound. Reading a
        // previous argument's lower bound here would pick a cast by order.
        let b = if input {
            self.ports[id].upper?
        } else {
            self.receiver_bound(id)
        };
        let atom = b.scalars.sole_atom()?;
        (b == Bound::scalar(atom)).then_some(atom.name())
    }

    pub(in super::super) fn expected(&mut self, value: Id, target: Id) -> Id {
        let Some(casts) = &self.casts else {
            return value;
        };
        let Some(to) = self.ground_name(target, true) else {
            return value;
        };
        if !casts.rules.contains_key(to) {
            return value;
        }
        let Some(from) = self.ground_name(value, false) else {
            self.casts.as_mut().unwrap().pending.push((value, target));
            return target;
        };
        if let Some(domain) = self.direct_cast(value, from, to) {
            self.check_domain(value, domain);
            target
        } else {
            value
        }
    }

    fn direct_cast(&self, value: Id, from: &str, to: &str) -> Option<Domain> {
        let scalar = Base::from_name(from);
        if from == to
            || scalar
                .zip(Base::from_name(to))
                .is_some_and(|(x, y)| x.below(y))
            || !self.casts.as_ref()?.rules.get(to)?.contains_key(from)
        {
            return None;
        }
        Some(match scalar {
            Some(atom) => Domain::Scalar(atom),
            None => Domain::Struct(self.variants.get(&value)?.0.clone()),
        })
    }

    fn check_domain(&mut self, value: Id, domain: Domain) {
        match domain {
            Domain::Scalar(atom) => self.require(value, Bound::scalar(atom)),
            Domain::Struct(head) => {
                let args = self.port();
                self.product(args, Product::new(), false);
                let domain = self.variant(head, args, false);
                self.flow(value, domain);
            }
        }
    }

    // Solve the producers independently of their consuming boundaries.
    // A single snapshot serves all delayed sites, including nested calls.
    pub(super) fn resolve_casts(&mut self) {
        let pending = std::mem::take(&mut self.casts.as_mut().unwrap().pending);
        if pending.is_empty() {
            return;
        }
        let mut evidence = self.snapshot();
        if evidence.solve_constraints(None) != Some(true) {
            for (value, target) in pending {
                self.flow(value, target);
            }
            return;
        }
        let mut open = HashSet::new();
        evidence.mark_interface(
            evidence
                .members
                .iter()
                .chain(&evidence.projections)
                .copied(),
            |i, pos| {
                if !pos && !evidence.ports[i].annotated && evidence.leaf(i) {
                    open.insert(i);
                }
            },
        );
        open.extend(evidence.operators.iter().map(|&(_, out, _)| out));
        open.extend(evidence.elements.iter().map(|&(_, _, out)| out));
        open.extend(evidence.rigid.iter().map(|&(id, _)| id));
        for (value, target) in pending {
            if let (Some(from), Some(to)) = (
                evidence.ground_name(value, false),
                self.ground_name(target, true),
            ) && let Some(domain) = evidence.direct_cast(value, from, to)
                && !evidence.has_open_source(value, &open)
            {
                self.check_domain(value, domain);
            } else {
                self.flow(value, target);
            }
        }
    }

    fn has_open_source(&self, value: Id, open: &HashSet<Id>) -> bool {
        let mut found = false;
        if !open.is_empty() {
            visit(
                value,
                |i| &self.ports[i].before,
                |i| found |= open.contains(&i),
            );
        }
        found
    }
}
