//! GroupedDispatch. A role gets one key across all its field sites.
//! Forwarding a key to a named callee leaves the argument value intact.
use super::*;
mod hidden;

#[derive(Clone, Default)]
pub(in super::super) struct RoleSlots {
    // Output + method position -> (first formal port, dictionary slot).
    // Distinct methods can share an associated value port.
    outgoing: HashMap<(Id, usize), (Id, usize)>,
    // A reference can be passed to a combinator before invocation.
    names: HashMap<Node, Id>,
    // GroundedDispatch.direct and GroupedDispatch.Route.capture_at.
    // Discharged slots no longer occur in the groups of the caller.
    // Keep their keys at the opening, in the callee's original numbering.
    fixed: HashMap<Id, Rc<HashMap<usize, Base>>>,
    // Only allocated when a hidden request witnesses a visible one at
    // another site. These spans affect diagnostics, never slot routing.
    projected: Option<Box<HashMap<Id, Arc<attached::MemberSite>>>>,
    deferred: Vec<(std::ops::Range<usize>, Id)>,
}

impl Graph {
    pub(in super::super::super) fn open_role_slots(
        &mut self,
        root: CallTarget,
        first: usize,
        count: usize,
        site: Option<&Node>,
        visible: Option<&Arc<attached::MemberSite>>,
    ) {
        // Stored products use the value port as their address. Their
        // individual method slots are resolved at projection, not by
        // dispatching on the enclosing record.
        let formal = match root {
            CallTarget::Value(i) => self.arrow_at(i).map_or(i, |a| a.input),
            CallTarget::Direct(i) => self.direct.stages[i].1.input,
        };
        for (slot, (_, key, item)) in self.elements[first..first + count].iter().enumerate() {
            if let Some(m) = key.as_ref().and_then(|k| k.member.as_ref()) {
                let slots = self.role_slots.get_or_insert_default();
                if let Some(origin) = visible
                    && origin != m
                {
                    slots
                        .projected
                        .get_or_insert_default()
                        .insert(*item, origin.clone());
                }
                slots
                    .outgoing
                    .insert((*item, m.range.start), (formal, slot));
                if let Some(node) = site {
                    slots.names.insert(node.clone(), formal);
                }
            }
        }
    }
}

impl Graph {
    pub(in super::super) fn retain_role_key(&mut self, item: Id, selector: &Selector, key: Base) {
        if let Some(member) = &selector.member
            && let Some(roles) = &mut self.role_slots
            && let Some(&(formal, slot)) = roles.outgoing.get(&(item, member.range.start))
        {
            Rc::make_mut(roles.fixed.entry(formal).or_default()).insert(slot, key);
        }
    }

    pub(super) fn collect_role_keys(&mut self) {
        if let Some(roles) = &self.role_slots
            && !roles.fixed.is_empty()
        {
            self.inner_fixed_roles
                .extend(roles.names.iter().filter_map(|(node, formal)| {
                    Some((node.clone(), roles.fixed.get(formal)?.clone()))
                }));
        }
    }

    // A hidden sibling can be visited first, also in grouping. Keep
    // both immediate and deferred diagnostics at the visible request.
    pub(in super::super) fn visible_member(
        &self,
        item: Id,
        selector: &Selector,
    ) -> Option<Arc<attached::MemberSite>> {
        self.role_slots
            .as_ref()
            .and_then(|slots| slots.projected.as_ref()?.get(&item))
            .or(selector.member.as_ref())
            .cloned()
    }

    // StoredDispatch.index. Retain the old number even after solving
    // earlier siblings removes them from the public scheme.
    pub(in super::super::super) fn stored_slots(
        &self,
        groups: &[Vec<usize>],
    ) -> HashMap<usize, Vec<(usize, usize)>> {
        let Some(slots) = self.role_slots.as_ref() else {
            return HashMap::new();
        };
        let mut edges: HashMap<Id, Vec<_>> = HashMap::new();
        for (current, group) in groups.iter().enumerate() {
            for &i in group {
                let (_, key, item) = &self.elements[i];
                let Some(member) = key.as_ref().and_then(|k| k.member.as_ref()) else {
                    continue;
                };
                if let Some(&(formal, old)) = slots.outgoing.get(&(*item, member.range.start)) {
                    edges.entry(formal).or_default().push((old, current));
                }
            }
        }
        slots
            .names
            .iter()
            .filter_map(|(node, formal)| {
                Some((
                    usize::from(node.text_range().start()),
                    edges.get(formal)?.clone(),
                ))
            })
            .collect()
    }
}

#[derive(Debug)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
struct Request {
    source: Id,
    field: Option<Site>,
    keyed: bool,
    call: Option<(Id, usize)>,
}

#[derive(Debug)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(super) struct Requests {
    slots: Box<[Request]>,
    pub(super) calls: HashMap<Site, Id>,
}

// Preserve source ports before SCC compression. calls_at names the
// invocation's first formal, even for a delayed C-style application.
pub(super) fn requests(g: &Graph, sites: &[(Occurrence, Node)]) -> Option<Box<Requests>> {
    if !g
        .elements
        .iter()
        .any(|(_, k, _)| k.as_ref().is_some_and(|k| k.member.is_some()))
    {
        return None;
    }
    let fields: HashMap<_, _> = sites
        .iter()
        .filter(|(_, n)| matches!(n.kind(), K::FieldTail | K::IndexTail))
        .filter_map(|(i, n)| {
            Some((
                (i.port(), attached::MemberSite::read(n)?.range.start),
                Site::new(n, 0),
            ))
        })
        .collect();
    // Multiple calls can share a formal. Store the destination slot
    // list once per formal, then resolve each site independently.
    let calls = if let Some(roles) = &g.role_slots {
        g.origins
            .calls_at
            .iter()
            .map(|(_, input, n)| (Site::new(n, 0), *input))
            .chain(roles.names.iter().map(|(n, &port)| (Site::new(n, 0), port)))
            .collect()
    } else {
        HashMap::new()
    };
    let slots = g
        .elements
        .iter()
        .map(|(id, key, item)| {
            let start = key
                .as_ref()
                .and_then(|k| k.member.as_ref())
                .map(|m| m.range.start);
            let field = start.and_then(|pos| fields.get(&(*id, pos))).copied();
            let call = start
                .and_then(|pos| g.role_slots.as_ref()?.outgoing.get(&(*item, pos)))
                .copied();
            let argument = key.as_ref().filter(|k| k.unary().is_none()).map(|k| k.port);
            Request {
                source: argument.unwrap_or(*id),
                field,
                keyed: argument.is_some(),
                call,
            }
        })
        .collect();
    Some(Box::new(Requests { slots, calls }))
}

#[derive(Debug, Default)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
struct Routes {
    fields: HashMap<Site, usize>,
    arguments: HashMap<Site, usize>,
    calls: HashMap<Id, Vec<(usize, usize)>>,
}

#[derive(Debug)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(super) struct Shared {
    routes: Arc<Routes>,
    sources: Box<[Vec<Id>]>,
}

pub(super) fn bind(requests: Option<&Requests>, groups: &[Vec<usize>]) -> Option<Arc<Shared>> {
    let requests = &requests?.slots;
    if groups.is_empty() {
        return None;
    }
    let mut routes = Routes::default();
    let mut sources = Vec::with_capacity(groups.len());
    for (slot, group) in groups.iter().enumerate() {
        for &i in group {
            if let Some(site) = requests[i].field {
                if requests[i].keyed {
                    routes.arguments.insert(site, slot);
                } else {
                    routes.fields.insert(site, slot);
                }
            }
            if let Some((formal, target)) = requests[i].call {
                routes.calls.entry(formal).or_default().push((target, slot));
            }
        }
        sources.push(group.iter().map(|&i| requests[i].source).collect());
    }
    Some(Arc::new(Shared {
        routes: Arc::new(routes),
        sources: sources.into_boxed_slice(),
    }))
}

pub(super) struct Choices {
    routes: Arc<Routes>,
    keys: Box<[Option<Base>]>,
}

impl Choices {
    pub(super) fn get(&self, site: &Site) -> Option<Option<Base>> {
        Some(self.keys[*self.routes.fields.get(site)?])
    }

    pub(super) fn argument(&self, site: &Site) -> Option<Base> {
        self.keys[*self.routes.arguments.get(site)?]
    }

    pub(super) fn for_call(&self, formal: Id) -> Option<Rc<HashMap<usize, Base>>> {
        let routes = self.routes.calls.get(&formal)?;
        let mut keys = HashMap::new();
        for &(dst, src) in routes {
            if let Some(b) = self.keys[src] {
                // Every reopened slot occurs once (GroupedDispatch.delivered).
                let previous = keys.insert(dst, b);
                debug_assert!(previous.is_none());
            }
        }
        (!keys.is_empty()).then(|| Rc::new(keys))
    }
}

impl Shared {
    pub(super) fn select(
        &self,
        base: &Table,
        incoming: &Incoming,
        sent: Option<&HashMap<usize, Base>>,
    ) -> Box<Choices> {
        let keys = self
            .sources
            .iter()
            .enumerate()
            .map(|(slot, ids)| {
                // GroupedDispatch.Route.preserves
                if let Some(&b) = sent.and_then(|t| t.get(&slot)) {
                    return Some(b);
                }
                // PackedDispatch.group_iff. Evidence and exclusions may
                // come from different uses of the same dictionary.
                ids.iter()
                    .fold(Flags::default(), |word, &i| {
                        word.add(base.flags(i)).add(incoming.flags(i))
                    })
                    .key()
            })
            .collect();
        Box::new(Choices {
            routes: self.routes.clone(),
            keys,
        })
    }
}
