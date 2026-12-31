//! WeakKeys.decision. Only the final use graph may close a stored
//! unary dictionary. Each negative slot in its predecessor cone must
//! feed a shared input with its own concrete evidence, even when a
//! literal has already reached the receiver on a different path.
use super::*;

mod fields;
#[cfg(test)]
mod observations;

type Key = (u64, Id);

#[derive(Clone, Default)]
pub(in super::super) struct Bindings {
    pub(in super::super) keys: HashMap<Key, Option<Base>>,
    declared: HashSet<Id>,
    #[cfg(test)]
    traces: Vec<String>,
}

struct Choice {
    base: Base,
    pins: Vec<(Id, Bound)>,
    used: bool,
}

#[derive(Default)]
pub(super) struct Plan(HashMap<Key, Option<Choice>>);

struct Wave<'a> {
    graph: &'a Graph,
    formal: HashSet<Id>,
    shared: HashSet<Id>,
    blocked: HashSet<Id>,
    lower: Vec<Bound>,
}

impl Wave<'_> {
    #[cfg(test)]
    fn observe(&self, source: Id, base: Base, pins: &[(Id, Bound)], ok: bool) {
        use super::routes::observations::scc::lower;

        attached::output_replay::observe(|log| {
            let g = self.graph;
            let edges: Vec<_> = g.before.rows(g.ports.len());
            let seed = g
                .ports
                .iter()
                .map(|p| lower(p.lower))
                .collect::<Vec<_>>()
                .join(",");
            let ids = |set: &HashSet<Id>| {
                let mut xs: Vec<_> = set.iter().copied().collect();
                xs.sort_unstable();
                xs
            };
            let formal = ids(&self.formal);
            let shared = ids(&self.shared);
            let blocked = ids(&self.blocked);
            let input =
                format!("⟨#{edges:?},#[{seed}],{formal:?},{shared:?},{blocked:?},{source}⟩");
            let verify = format!(
                "Yulang.UnifiedInference.SccProjection.WeakKeys.check {input} .{}",
                base.name()
            );
            let mut caps = pins.to_vec();
            caps.sort_unstable_by_key(|x| x.0);
            let caps = caps
                .into_iter()
                .map(|(i, b)| format!("({i},{})", lower(b)))
                .collect::<Vec<_>>()
                .join(",");
            if ok {
                log.cover("supplied weak role", !pins.is_empty());
                log.insert(format!("{verify} (some [{caps}]) = true"));
                if !pins.is_empty() {
                    log.insert(format!("{verify} (some []) = false"));
                }
            } else {
                log.cover("unsupplied weak role", true);
                log.insert(format!("{verify} none = true"));
                log.insert(format!("{verify} (some [{caps}]) = false"));
            }
        });
    }

    fn choose(&self, source: Id) -> Option<Choice> {
        let lo = self.lower[source];
        let base = lo.scalars.sole_atom().filter(|_| !lo.unit && !lo.range)?;
        let mut need = HashSet::new();
        let mut blocked = false;
        let mut pins = Vec::new();
        let before = |i: Id| &self.graph.before[i];
        visit(source, before, |i| {
            blocked |= self.blocked.contains(&i);
            if self.formal.contains(&i) {
                need.insert(i);
                if self.shared.contains(&i) && self.lower[i] != Bound::NEVER {
                    pins.push((i, self.lower[i]));
                }
            }
        });
        let mut seen = HashSet::new();
        let mut stack: Vec<_> = pins.iter().map(|&(i, _)| i).collect();
        while let Some(i) = stack.pop() {
            if seen.insert(i) {
                need.remove(&i);
                stack.extend_from_slice(before(i));
            }
        }
        let ok = !blocked && need.is_empty();
        #[cfg(test)]
        self.observe(source, base, &pins, ok);
        Some(Choice {
            base,
            pins,
            used: false,
        })
        .filter(|_| ok)
    }
}

impl Graph {
    // A unary demand reads its receiver. With a fixed scalar receiver,
    // a binary demand instead reads the still-shared argument.
    pub(in super::super) fn weak_input(&self, source: Id, selector: &Selector) -> Option<Id> {
        if selector.unary().is_some() {
            Some(source)
        } else if self.scalar_methods.enabled()
            && self.fixed_receiver(self.receiver_bound(source), Some(selector))
        {
            Some(selector.port)
        } else {
            None
        }
    }
}

impl Plan {
    pub(super) fn new(g: &Graph, open: &HashSet<Id>) -> Self {
        let Some(targets) = &g.weak_unary else {
            return Self::default();
        };
        if g.probing || g.has_assumptions() {
            return Self::default();
        }
        let mut sources = g
            .elements
            .iter()
            .filter_map(|(s, k, v)| {
                let k = k.as_ref()?;
                let key = (k.role_id(), *v);
                let port = g.weak_input(*s, k)?;
                (targets.keys.contains_key(&key) && g.leaf(port)).then_some((key, port))
            })
            .peekable();
        if sources.peek().is_none() {
            return Self::default();
        }

        let formal = targets.inputs(g, open);
        let shared = shared::Ports::new(g).leaves.into_iter().collect();
        let blocked = g
            .elements
            .iter()
            .map(|d| d.2)
            .chain(g.ports.iter().enumerate().filter_map(|(i, p)| {
                (p.dividing()
                    || g.rigid_source(i)
                    || g.product_bounds.contains_key(&i)
                    || !g.leaf(i))
                .then_some(i)
            }))
            .collect();
        // WeakDisplays.supply_iff. The table is a bitwise union. Only
        // the normalized result identifies an actual scalar key.
        let mut lower = weak_displays::lower(g);
        for word in &mut lower {
            *word = word.join(Bound::NEVER);
        }
        let wave = Wave {
            graph: g,
            formal,
            shared,
            blocked,
            lower,
        };
        let mut answers = HashMap::new();
        // WeakKeys.shared_iff. A stored member can be re-exported by a
        // wrapper. Do not use one concrete use to silence another.
        for (key, source) in sources {
            let next = wave.choose(source);
            answers
                .entry(key)
                .and_modify(
                    |old: &mut Option<Choice>| match (old.as_mut(), next.as_ref()) {
                        (Some(x), Some(y)) if x.base == y.base => x.pins.extend_from_slice(&y.pins),
                        _ => *old = None,
                    },
                )
                .or_insert(next);
        }
        Self(answers)
    }

    pub(super) fn read(&self, role: u64, item: Id) -> Option<Result<Base, attached::Selection>> {
        self.0.get(&(role, item)).map(|result| {
            result
                .as_ref()
                .map(|r| r.base)
                .ok_or(attached::Selection::Open)
        })
    }

    pub(super) fn selected(&mut self, role: u64, item: Id) {
        if let Some(Some(choice)) = self.0.get_mut(&(role, item)) {
            choice.used = true;
        }
    }

    // Rejected choices have no consequences. The whole wave reads
    // the same original bounds, independent of declaration order.
    pub(super) fn commit(self, g: &mut Graph) {
        for (key, choice) in self.0 {
            let Some(choice) = choice.filter(|c| c.used) else {
                continue;
            };
            if let Some(table) = g.weak_unary.as_mut() {
                table.keys.insert(key, Some(choice.base));
            }
            for (id, upper) in choice.pins {
                g.require(id, upper);
            }
        }
    }
}
