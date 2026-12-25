//! §6.5. Record where named values go while a graph is built, and read
//! the answer from the solved graph.
use super::*;
use ambiguity::{Name, Union, Uses, binder};

#[derive(Clone, Default)]
pub(super) struct Trace {
    names: Vec<(Name, Node, Id)>,
    globals: Vec<(Name, Id)>,
    reads: Vec<Node>,
    /// Values at an expected type and values that leave the graph.
    settled: Vec<Id>,
    /// Ports of local names bound to the value of another name.
    aliases: HashSet<Id>,
    /// Reports of graphs whose plans this graph took over.
    inner: Vec<Uses>,
}

impl Graph {
    fn trace(&mut self) -> Option<&mut Trace> {
        self.casts.as_mut().map(|casts| &mut casts.trace)
    }

    /// The uses of `value` end here or continue where this graph cannot
    /// follow them.
    pub(in super::super::super) fn settle(&mut self, value: Id) {
        if let Some(trace) = self.trace() {
            trace.settled.push(value);
        }
    }

    /// Record the names that `pattern` binds in `ports`.
    pub(in super::super::super) fn name_values(
        &mut self,
        pattern: &Node,
        ports: &HashMap<String, Id>,
        name: impl Fn(&str, &Node) -> Option<Name>,
    ) {
        let Some(trace) = self.trace() else { return };
        for head in pattern
            .descendants()
            .filter(|n| n.kind() == K::IdentifierPattern)
        {
            if let Some(token) = binder(&head)
                && let Some(&port) = ports.get(token.text())
                && let Some(name) = name(token.text(), &head)
            {
                trace.names.push((name, head, port));
            }
        }
    }

    pub(in super::super::super) fn read_local(&mut self, site: &Node) {
        if let Some(trace) = self.trace() {
            trace.reads.push(site.clone());
        }
    }

    pub(in super::super::super) fn read_global(&mut self, key: String, site: &Node, value: Id) {
        if let Some(trace) = self.trace() {
            trace.reads.push(site.clone());
            trace.globals.push((Name::Global(key), value));
        }
    }

    /// The port for a local name bound to the value of another name. Two
    /// names of one join are used separately, so each has its own port.
    pub(in super::super::super) fn alias(&mut self, value: Id) -> Id {
        let Some(casts) = &self.casts else {
            return value;
        };
        let named = casts.trace.names.iter().any(|&(_, _, id)| id == value);
        let join = casts.branches.contains_key(&value)
            || casts.trace.aliases.contains(&value)
            || self.ports[value].before.len() > 1
            || self.joined(value);
        if !named || !join || self.ports[value].arrow.is_some() {
            return value;
        }
        let port = self.port();
        self.flow(value, port);
        self.trace().unwrap().aliases.insert(port);
        port
    }

    pub(in super::super::super) fn take_uses(&mut self, inner: &mut Self) {
        let found = inner.uses();
        if let Some(trace) = self.trace() {
            trace.inner.extend(found);
        }
    }

    pub(in super::super::super) fn uses(&mut self) -> Vec<Uses> {
        self.close_uses();
        self.trace()
            .map(|trace| std::mem::take(&mut trace.inner))
            .unwrap_or_default()
    }

    /// Read the names of the solved graph before its ports are merged.
    pub(in super::super::super) fn close_uses(&mut self) {
        let Some(trace) = self.trace().map(std::mem::take) else {
            return;
        };
        let mut inner = trace.inner.clone();
        if !trace.reads.is_empty() || !trace.names.is_empty() {
            inner.push(self.read_uses(&trace));
        }
        self.trace().unwrap().inner = inner;
    }

    fn read_uses(&self, trace: &Trace) -> Uses {
        let stored = self
            .products
            .iter()
            .filter(|(id, _)| self.provided.contains(id))
            .flat_map(|(_, fields)| fields.values().copied());
        let payloads = self.variants.values().map(|&(_, item)| item);
        // The contents of a structure can be taken out by any later use.
        let settled = self.behind(
            trace
                .settled
                .iter()
                .copied()
                .chain(stored)
                .chain(payloads)
                .chain(self.lists.values().copied())
                .chain(self.sent.iter().copied()),
        );
        let named = |ports: &HashSet<Id>| {
            let locals = trace.names.iter().map(|(name, _, id)| (name, id));
            let globals = trace.globals.iter().map(|(name, id)| (name, id));
            locals
                .chain(globals)
                .filter(|(_, id)| ports.contains(id))
                .map(|(name, _)| name.clone())
                .collect::<Vec<_>>()
        };
        let open = self.open_sources();
        let unions = trace.names.iter().filter_map(|(name, head, id)| {
            let types = self.convertible_types(*id, head, &open)?;
            let mut sources = named(&self.behind([*id].into_iter()));
            sources.retain(|source| source != name);
            Some(Union {
                name: name.clone(),
                head: head.clone(),
                types,
                sources,
            })
        });
        Uses {
            unions: unions.collect(),
            settled: named(&settled),
            reads: trace.reads.clone(),
        }
    }

    // The types of a union, if a rule converts one of them to another.
    fn convertible_types(&self, id: Id, head: &Node, open: &HashSet<Id>) -> Option<Vec<String>> {
        let module = self.casts.as_ref()?.rules.module(head);
        let types = self.receiver_types(id, open)?;
        types
            .iter()
            .any(|from| types.iter().any(|to| self.rule_in(module, from, to)))
            .then_some(types)
    }

    // Every port whose value can arrive at one of `roots`.
    fn behind(&self, roots: impl Iterator<Item = Id>) -> HashSet<Id> {
        let mut work: Vec<_> = roots.collect();
        let mut seen: HashSet<_> = work.iter().copied().collect();
        while let Some(id) = work.pop() {
            work.extend(self.arrivals(id).filter(|&from| seen.insert(from)));
        }
        seen
    }
}
