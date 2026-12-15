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
            return "_".into();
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
                self.family(
                    name,
                    sites.clone().filter(|s| {
                        s.action == Some(id)
                            && name.split_whitespace().next() == Some(s.family.name.as_str())
                    }),
                    &[],
                    0,
                )
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    pub(super) fn family<'a>(
        &mut self,
        fallback: &str,
        mut sites: impl Iterator<Item = &'a Exchange<Ty>>,
        packets: &[LatentPacket],
        depth: usize,
    ) -> String {
        let Some(first) = sites.next() else {
            return fallback.to_owned();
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
        let mut text = first.family.name.clone();
        for slot in slots {
            if let Some(&id) = slot.rows.first() {
                if first.action.is_some() {
                    text.push(' ');
                    text.push_str(&self.tail(id));
                } else {
                    text.push_str(&self.row_argument(&slot.rows, packets, depth));
                }
                continue;
            }
            let arg = slot.render(self);
            if arg == "_" {
                text.push(' ');
            }
            text.push_str(&arg);
        }
        text
    }

    // Merge the exposed rows before rendering, so two sends carrying
    // the same nested parent also contribute just one entry. The packet
    // graph can be cyclic; bound expansion as for large types (§7.4).
    fn row_argument(&mut self, ids: &[Id], packets: &[LatentPacket], depth: usize) -> String {
        if let Some(id) = self.recursive_row
            && ids.iter().all(|&i| i == id)
        {
            return format!(" {}", self.tail(id));
        }
        if depth >= 10 || self.packet_visits >= TREE_LIMIT {
            return " …".into();
        }
        self.packet_visits += 1;
        let selected = packets.iter().filter(|packet| ids.contains(&packet.id));
        if selected.clone().next().is_none() {
            return " _".into();
        }
        // §7.3b. The row inside an argument can be recursive even
        // when its surrounding row contains different operations.
        let binder = selected
            .clone()
            .next()
            .filter(|packet| {
                ids.iter().all(|&id| id == packet.id)
                    && packet
                        .sites
                        .iter()
                        .any(|site| site.callbacks.iter().any(|&(_, id)| id == packet.id))
            })
            .map(|packet| packet.id);
        let outer = std::mem::replace(&mut self.recursive_row, binder);
        let atoms = selected.clone().flat_map(|packet| &packet.atoms);
        let sites = selected.flat_map(|packet| &packet.sites);
        let mut items = self.row_items(atoms, sites, packets, depth + 1);
        self.recursive_row = outer;
        if let Some(id) = binder {
            return format!("([{}] as {})", items.join(", "), self.tail(id));
        }
        if items.len() == 1 && items[0].starts_with('\'') && !items[0].ends_with('?') {
            return format!(" {}", items.pop().unwrap());
        }
        format!(" '[{}]", items.join(", "))
    }
}

impl ArrowRows {
    // §7.3b. A direct self-reference must have the same operations
    // *and* the same outgoing parameter edges. An equal list of
    // operation names alone would identify distinct nested rows.
    pub(super) fn self_reference(&self) -> Option<Id> {
        let [packet] = &*self.packets else {
            return None;
        };
        if self.result != packet.atoms || self.families.len() != packet.sites.len() {
            return None;
        }
        let same = self.families.iter().zip(&packet.sites).all(|(a, b)| {
            a.key == b.key
                && a.callbacks == b.callbacks
                && [a, b].iter().all(|s| {
                    !s.consumed && s.action.is_none() && s.payload.is_none() && s.reply.is_none()
                })
        });
        same.then_some(packet.id)
    }
}
