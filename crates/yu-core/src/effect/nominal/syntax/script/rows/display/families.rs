//! §5.1a. One public entry per parent. Keep operation, origin and
//! direction in the scheme even when both positions have one spelling.
use super::*;

#[derive(Default)]
struct Interval<'a> {
    vars: Vec<Id>,
    lower: Bound,
    upper: Option<Bound>,
    other: Vec<&'a Ty>,
    rows: Vec<Id>,
}

impl<'a> Interval<'a> {
    fn add(&mut self, ty: &'a Ty) {
        match ty {
            Ty::Input(i, upper) => {
                self.vars.push(*i);
                if let Some(b) = upper {
                    self.upper = Some(self.upper.map_or(*b, |a| a.meet(*b)));
                }
            }
            Ty::Output(vars, b) => {
                self.vars.extend(vars);
                self.lower = self.lower.join(*b);
            }
            _ => self.other.push(ty),
        }
    }

    fn render(mut self, names: &mut Names) -> String {
        self.vars.sort_unstable();
        self.vars.dedup();
        let mut parts = Vec::new();
        for v in self.vars {
            let label = names.value(v);
            if !parts.contains(&label) {
                parts.push(label);
            }
        }
        if self.lower != Bound::NEVER {
            parts.push(self.lower.to_string());
        }
        for ty in self.other {
            let text = names.ty(ty);
            if !parts.contains(&text) {
                parts.push(text);
            }
        }
        if parts.is_empty() {
            return " _".into();
        }
        let mut text = parts.join(" | ");
        if let Some(b) = self.upper {
            text += &format!(" & {b}");
        }
        if parts.len() > 1 || self.upper.is_some() || text.contains(" | ") {
            format!("({text})")
        } else if text.contains(' ') {
            format!(" ({text})")
        } else {
            format!(" {text}")
        }
    }
}

impl Names {
    pub(super) fn observe_families(&mut self, sites: &[Exchange<Ty>]) {
        self.multiple_replies |= sites.len() > 1
            && sites
                .iter()
                .filter_map(Exchange::free_reply)
                .nth(1)
                .is_some();
        // Every arm receiving a given slot of the same input reads
        // the same family parameter (§5.1a). Keep its name on uses.
        let mut parameters = HashMap::new();
        for site in sites {
            if let Some(action) = site.action {
                for &(slot, id) in &site.callbacks {
                    let source = parameters.entry((action, site.key.0, slot)).or_insert(id);
                    if id != *source {
                        self.cooccur.insert(id, *source);
                    }
                }
            }
            for (_, ty) in site.payload.iter().chain(&site.reply) {
                self.observe(ty);
            }
            // A lone unconstrained response at the same parameter
            // already includes its payload's variable (§5.1a).
            if site.action.is_none()
                && let (Some((i, Ty::Output(xs, b))), Some((j, Ty::Input(y, None)))) =
                    (&site.payload, &site.reply)
                && i == j
                && *b == Bound::NEVER
                && let [x] = xs.as_slice()
                && x != y
            {
                self.aliases.insert(*y, *x);
            }
        }
    }

    pub(super) fn families<'a>(
        &mut self,
        id: Id,
        grant: &Grant,
        sites: impl Iterator<Item = &'a Exchange<Ty>> + Clone,
    ) -> String {
        if sites.clone().next().is_none() {
            return grant.names.join(", ");
        }
        grant
            .names
            .iter()
            .map(|name| {
                let (mut text, slots) = family(
                    name,
                    sites.clone().filter(|s| {
                        s.action == Some(id)
                            && name.split_whitespace().next() == Some(s.family.name.as_str())
                    }),
                );
                for slot in slots {
                    if let Some(&id) = slot.rows.first() {
                        text.push(' ');
                        text.push_str(&self.tail(id));
                    } else {
                        text.push_str(&slot.render(self));
                    }
                }
                text
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    // §5.1a, §7.3b. A callback argument is the union of the packets
    // in this parent slot. An explicit stack lets us follow deep finite
    // chains. Repeated packet sets introduce a binder only when they
    // are on the active path, so siblings can still share a child.
    pub(super) fn row_items(
        &mut self,
        row: &ArrowRows,
        bind_root: bool,
    ) -> (Vec<String>, Option<String>) {
        let mut current = self.row_parts(row.result.iter(), row.families.iter());
        let packets: HashMap<_, _> = row.packets.iter().map(|p| (p.id, p)).collect();
        let mut stack: Vec<(Row, usize)> = Vec::new();
        loop {
            let Some((index, slot)) = current.slots.pop_front() else {
                let (items, binder) = current.finish();
                let Some((mut parent, index)) = stack.pop() else {
                    return (items, binder);
                };
                let text = &mut parent.concrete[index];
                match (items.as_slice(), binder) {
                    (_, Some(name)) => {
                        text.push_str(&format!("([{}] as {name})", items.join(", ")))
                    }
                    ([v], None) if v.starts_with('\'') && !v.ends_with('?') => {
                        text.push(' ');
                        text.push_str(v);
                    }
                    _ => text.push_str(&format!(" '[{}]", items.join(", "))),
                }
                current = parent;
                continue;
            };
            if slot.rows.is_empty() {
                current.concrete[index].push_str(&slot.render(self));
                continue;
            }
            let mut ids = slot.rows;
            ids.sort_unstable();
            ids.dedup();
            if let Some(active) = stack
                .iter_mut()
                .map(|(parent, _)| parent)
                .chain(std::iter::once(&mut current))
                .find(|r| r.ids == ids)
            {
                let name = active.bind(self, &ids);
                current.concrete[index].push_str(&format!(" {name}"));
                continue;
            }
            if self.packet_visits >= TREE_LIMIT {
                current.concrete[index].push_str(" …");
                continue;
            }
            self.packet_visits += 1;
            let selected = ids.iter().filter_map(|id| packets.get(id).copied());
            if selected.clone().next().is_none() {
                current.concrete[index].push_str(" _");
                continue;
            }
            let mut atoms: Vec<_> = selected.clone().flat_map(|p| &p.atoms).collect();
            atoms.sort_unstable();
            atoms.dedup();
            let sites = selected.flat_map(|p| &p.sites);
            if bind_root && row.same_row(&atoms, sites.clone()) {
                let root = stack.first_mut().map_or(&mut current, |(r, _)| r);
                let name = root.bind(self, &ids);
                current.concrete[index].push_str(&format!(" {name}"));
                continue;
            }
            stack.push((current, index));
            current = self.row_parts(atoms.into_iter(), sites);
            current.ids = ids;
        }
    }
}

#[derive(Default)]
pub(super) struct Row<'a> {
    pub(super) variables: Vec<String>,
    concrete: Vec<String>,
    slots: std::collections::VecDeque<(usize, Interval<'a>)>,
    ids: Vec<Id>,
    binder: Option<String>,
}

impl<'a> Row<'a> {
    pub(super) fn family(&mut self, fallback: &str, sites: impl Iterator<Item = &'a Exchange<Ty>>) {
        let (name, slots) = family(fallback, sites);
        let index = self.concrete.len();
        self.concrete.push(name);
        self.slots.extend(slots.into_iter().map(|s| (index, s)));
    }

    fn bind(&mut self, names: &mut Names, ids: &[Id]) -> String {
        self.binder
            .get_or_insert_with(|| match ids {
                [id] => names.tail(*id),
                // A merged row does not stand for any individual source.
                _ => Names::tail_name(&mut names.next, 0),
            })
            .clone()
    }

    fn finish(mut self) -> (Vec<String>, Option<String>) {
        self.variables
            .sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
        self.variables.dedup();
        self.concrete.sort();
        self.concrete.dedup();
        self.variables.extend(self.concrete);
        (self.variables, self.binder)
    }
}

fn family<'a>(
    fallback: &str,
    mut sites: impl Iterator<Item = &'a Exchange<Ty>>,
) -> (String, Vec<Interval<'a>>) {
    let Some(first) = sites.next() else {
        return (fallback.to_owned(), Vec::new());
    };
    let mut slots: Vec<_> = (0..first.family.arity)
        .map(|_| Interval::default())
        .collect();
    for s in std::iter::once(first).chain(sites) {
        for (i, ty) in s.payload.iter().chain(&s.reply) {
            slots[*i].add(ty);
        }
        for &(slot, id) in &s.callbacks {
            slots[slot].rows.push(id);
        }
    }
    (first.family.name.clone(), slots)
}

impl ArrowRows {
    // The enclosing arrow has no packet ID. Only bind it when both
    // its operations and its outgoing parameter edges match the union.
    fn same_row<'a>(&self, atoms: &[&Atom], sites: impl Iterator<Item = &'a Exchange<Ty>>) -> bool {
        if !self.result.iter().eq(atoms.iter().copied()) {
            return false;
        }
        fn edges<'a>(
            sites: impl Iterator<Item = &'a Exchange<Ty>>,
        ) -> Option<Vec<(Key, &'a [(usize, Id)])>> {
            let mut edges = Vec::new();
            for site in sites {
                if site.consumed
                    || site.action.is_some()
                    || site.payload.is_some()
                    || site.reply.is_some()
                {
                    return None;
                }
                edges.push((site.key, &*site.callbacks));
            }
            edges.sort_unstable();
            edges.dedup();
            Some(edges)
        }
        edges(self.families.iter()).is_some_and(|outer| edges(sites) == Some(outer))
    }
}
