//! §5.1a–b. The row identifies a parent and an operation. Keep the
//! sender's payload and the continuation's demand as separate positions.
//! Fresh.Interval.UnionFlow.FamilyRows.links and .reopen.
use super::*;
pub(super) mod count;
mod suffix;

impl Payload {
    pub(in super::super) fn position(self) -> Option<usize> {
        match self {
            Self::Parameter(i) => Some(i),
            _ => None,
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct Routes {
    pub(super) requests: Vec<(Id, Exchange<Id>)>,
    pub(super) arms: Vec<Exchange<Id>>,
    // Indices into requests and arms. A row occurrence with two
    // producers must keep both, even when its visible key is unique.
    outgoing: HashMap<Id, Vec<(usize, bool)>>,
    incoming: HashMap<Id, Vec<usize>>,
    // The parent remains in the row, but the arm already answered
    // this operation. Its payload must not flow to an outer listener.
    pub(super) caught: HashSet<(Id, Key)>,
    suffixes: HashMap<Id, Resume>,
}

#[cfg(test)]
impl Routes {
    pub(super) fn outgoing(&self) -> &HashMap<Id, Vec<(usize, bool)>> {
        &self.outgoing
    }

    pub(super) fn incoming(&self) -> &HashMap<Id, Vec<usize>> {
        &self.incoming
    }
}

impl Graph {
    pub(in super::super) fn exchange(&mut self, row: Id, site: Exchange<Id>) {
        if site.action.is_some() {
            self.families.get_or_insert_default().arms.push(site);
        } else {
            // One request of type 'a -> 'a has a local bound. Other
            // operations are related only through actual value flow.
            if let (Some((i, x)), Some((j, y))) = (site.payload, site.reply)
                && i == j
                && !site.consumed
            {
                self.flow(x, y);
            }
            self.families
                .get_or_insert_default()
                .requests
                .push((row, site));
        }
    }

    pub(super) fn family_shapes(&self) -> bool {
        self.families
            .as_ref()
            .is_some_and(|f| !f.arms.is_empty() && !f.requests.is_empty())
            && (!self.list_heads.is_empty()
                || !self.products.is_empty()
                || !self.variants.is_empty())
    }

    // A listener on the input of a generalized function must be
    // reinstated at each call, even if its result row is empty.
    pub(super) fn route_families(&mut self) -> Vec<(Id, Id)> {
        // Forcing a callback can itself deliver a request. Add only
        // previously absent edges between existing signature slots.
        loop {
            let mut rows = Vec::new();
            let links = self.route_once(&mut rows);
            let mut changed = false;
            for (from, to) in rows {
                if from != to && !self.rows[to].contains(&from) {
                    self.include(from, to);
                    changed = true;
                }
            }
            if !changed {
                return links;
            }
            self.propagate();
        }
    }

    fn route_once(&mut self, rows: &mut Vec<(Id, Id)>) -> Vec<(Id, Id)> {
        let Some(mut family) = self.families.take() else {
            return Vec::new();
        };
        family.outgoing.clear();
        family.incoming.clear();
        let mut seen = HashSet::new();
        let mut links = Vec::new();
        let mut listeners = HashMap::<(Id, Key), Vec<usize>>::new();
        for (i, arm) in family.arms.iter().enumerate() {
            listeners
                .entry((arm.action.unwrap(), arm.key))
                .or_default()
                .push(i);
        }
        let mut empty = self.empty_suffixes(&family.suffixes);
        empty.extend(family.caught.iter().copied());
        let mut live = HashSet::new();
        for (i, (source, q)) in family.requests.iter().enumerate() {
            seen.clear();
            live.clear();
            self.filtered(
                *source,
                q.key,
                &mut seen,
                |row| empty.contains(&(row, q.key)),
                |row| {
                    family
                        .outgoing
                        .entry(row)
                        .or_default()
                        .push((i, q.consumed));
                    if !empty.is_empty() {
                        live.insert(row);
                    }
                    if q.consumed {
                        return false;
                    }
                    if let Some(hits) = listeners.get(&(row, q.key)) {
                        for &idx in hits {
                            let h = &family.arms[idx];
                            for &(slot, from) in &q.callbacks {
                                for &(index, to) in &h.callbacks {
                                    if slot == index {
                                        rows.push((from, to));
                                    }
                                }
                            }
                            if let (Some((_, x)), Some((_, y))) = (q.payload, h.payload) {
                                links.push((x, y));
                            }
                            if let (Some((_, x)), Some((_, y))) = (h.reply, q.reply) {
                                links.push((x, y));
                            }
                        }
                    }
                    false
                },
            );
            if !empty.is_empty() {
                seen.clear();
                self.walk(*source, q.key, &mut seen, |row| {
                    if !live.contains(&row) {
                        family.outgoing.entry(row).or_default().push((i, true));
                    }
                    false
                });
            }
        }
        if !listeners.is_empty() {
            let mut keys: Vec<_> = family.arms.iter().map(|h| h.key).collect();
            keys.sort_unstable();
            keys.dedup();
            for (&row, grant) in self.grants.iter().chain(&self.opened) {
                for &key in &keys {
                    if !grant.permission.allows(key.0) {
                        continue;
                    }
                    seen.clear();
                    self.filtered(
                        row,
                        key,
                        &mut seen,
                        |at| empty.contains(&(at, key)),
                        |at| {
                            if let Some(hits) = listeners.get(&(at, key)) {
                                family
                                    .incoming
                                    .entry(row)
                                    .or_default()
                                    .extend_from_slice(hits);
                            }
                            false
                        },
                    );
                }
            }
        }
        #[cfg(test)]
        {
            self.family_graph = self.family_evidence(&family, &links, &empty);
        }
        self.families = Some(family);
        links
    }

    // Only these negative endpoints can supply new values when a
    // scheme is reopened. A caught request gets its answer from the arm.
    pub(super) fn family_sites(&self, a: Arrow, pos: bool) -> Vec<Exchange<Id>> {
        let Some(f) = &self.families else {
            return vec![];
        };
        let mut sites = Vec::new();
        if pos && let Some(indices) = f.outgoing.get(&a.latent) {
            sites.extend(indices.iter().map(|&(i, consumed)| {
                let mut site = f.requests[i].1.clone();
                site.consumed = consumed;
                site
            }));
        }
        let actions = if pos {
            self.computations
                .get(&a.input)
                .map_or(&[][..], |r| self.paths(r))
        } else {
            std::slice::from_ref(&a.latent)
        };
        for &action in actions {
            if let Some(hits) = f.incoming.get(&action) {
                for &idx in hits {
                    let mut h = f.arms[idx].clone();
                    h.action = Some(action);
                    sites.push(h);
                }
            }
        }
        sites
    }

    // Follow sends reachable only when a payload is invoked. Each
    // original row is visited once, including back edges in the SCC.
    pub(super) fn latent_packets(&self, sites: &[Exchange<Id>]) -> Vec<(Id, Vec<Exchange<Id>>)> {
        let mut work = Vec::new();
        let Some(routes) = &self.families else {
            return work;
        };
        let mut seen = HashSet::new();
        let mut pending = Vec::new();
        let enqueue = |sites: &[Exchange<Id>], pending: &mut Vec<Id>| {
            for site in sites {
                if site.action.is_none() && !site.consumed {
                    pending.extend(site.callbacks.iter().map(|&(_, id)| id));
                }
            }
        };
        enqueue(sites, &mut pending);
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            let mut nested = Vec::new();
            if let Some(outgoing) = routes.outgoing.get(&id) {
                for &(i, consumed) in outgoing {
                    let mut site = routes.requests[i].1.clone();
                    site.consumed = consumed;
                    nested.push(site);
                }
            }
            enqueue(&nested, &mut pending);
            work.push((id, nested));
        }
        work
    }

    // A visible request carries its row arguments out of the arm,
    // even when this code never invokes the functions it passes on.
    pub(super) fn exposed_packets(&self, sinks: &mut Vec<Id>) {
        let Some(f) = &self.families else { return };
        let mut seen = HashSet::new();
        let mut index = 0;
        while let Some(&row) = sinks.get(index) {
            index += 1;
            if !seen.insert(row) {
                continue;
            }
            if let Some(outgoing) = f.outgoing.get(&row) {
                for &(request, consumed) in outgoing {
                    if !consumed {
                        sinks.extend(f.requests[request].1.callbacks.iter().map(|&(_, id)| id));
                    }
                }
            }
        }
    }

    pub(super) fn family_roots(&self, mut each: impl FnMut(Id)) {
        let Some(f) = &self.families else { return };
        for (_, q) in &f.requests {
            if let Some((_, value)) = q.reply {
                each(value);
            }
        }
        for h in &f.arms {
            if let Some((_, value)) = h.payload {
                each(value);
            }
        }
    }

    // Only script families have an associated branch image. Prelude
    // delimiters use the same solver but preserve value diagnostics.
    pub(in super::super) fn has_script_family(&self, prelude_acts: usize) -> bool {
        self.families.as_ref().is_some_and(|routes| {
            !routes.suffixes.is_empty()
                || routes
                    .requests
                    .iter()
                    .map(|(_, q)| q)
                    .chain(&routes.arms)
                    .any(|q| q.key.0 >= prelude_acts as u64 && q.family.arity > 0)
        })
    }
}

impl project::Boundary {
    pub(super) fn read_families(&self, g: &Graph, sites: Vec<Exchange<Id>>) -> Box<[Exchange<Ty>]> {
        sites
            .into_iter()
            .map(|site| {
                let send = site.action.is_none();
                Exchange {
                    family: site.family,
                    key: site.key,
                    action: site.action,
                    consumed: site.consumed,
                    callbacks: site.callbacks,
                    payload: site.payload.map(|(i, x)| (i, self.read(g, x, send))),
                    reply: site
                        .reply
                        .map(|(i, y)| (i, self.read(g, y, !send || site.consumed))),
                }
            })
            .collect()
    }
}

impl Instance<'_> {
    pub(in super::super) fn open_exchange(
        &mut self,
        g: &mut Graph,
        site: &Exchange<Ty>,
        latent: Id,
    ) {
        let action = site.action.map(|r| self.tail(g, r));
        let send = action.is_none();
        let payload = site
            .payload
            .as_ref()
            .map(|(i, x)| (*i, self.open(g, x, send)));
        let reply = site
            .reply
            .as_ref()
            .map(|(i, y)| (*i, self.open(g, y, !send || site.consumed)));
        let callbacks = site
            .callbacks
            .iter()
            .map(|&(slot, id)| (slot, self.tail(g, id)))
            .collect();
        g.exchange(
            action.unwrap_or(latent),
            Exchange {
                callbacks,
                family: site.family.clone(),
                key: site.key,
                action,
                consumed: site.consumed,
                payload,
                reply,
            },
        );
    }
}
