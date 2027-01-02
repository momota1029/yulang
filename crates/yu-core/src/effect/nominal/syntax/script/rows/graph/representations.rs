//! DispatchMap.{get_iff,faithful,work}. Attach a representation to a
//! scalar occurrence after solving. The selected branch supplies the data,
//! while the common type supplies the key used by later dictionaries.
use super::*;

mod arguments;
#[cfg(test)]
mod cells;
mod groups;
#[cfg(not(target_family = "wasm"))]
pub(in super::super) mod image;
pub(super) use groups::RoleSlots;
#[cfg(test)]
mod observations;
mod packed;
#[cfg(not(target_family = "wasm"))]
pub(in super::super) mod portable;
mod scalars;
mod symbolic;
mod transport;
use packed::Flags;
use symbolic::Incoming;
pub(in super::super::super) use transport::Arguments;
pub(in super::super) use transport::{Links, closed_calls};

// Probes can open a delayed argument. Detach its sites on the first
// write, without copying every source node on each read-only solve.
#[derive(Clone, Default)]
pub(super) struct Sites {
    occurrences: Vec<(Occurrence, Node)>,
    links: Vec<(Node, Links)>,
}

// Every expression already has a dispatch site. Remember its eligibility
// as a diagnostic witness at collection time, before lower bounds change.
// Each port occupies at least eight bytes in a Vec. Use one bit for
// the witness and two for single-child steps from an immutable chain
// or ML argument. Each step spans the same byte range.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Occurrence(usize);

impl Occurrence {
    fn new(port: Id, producer: bool) -> Self {
        Self::below(port, producer, 0)
    }

    fn below(port: Id, producer: bool, depth: usize) -> Self {
        const { assert!(size_of::<Port>() >= 8) }
        debug_assert!(depth <= 2);
        Self(port * 8 + depth * 2 + usize::from(producer))
    }

    fn port(self) -> Id {
        self.0 / 8
    }

    fn depth(self) -> usize {
        self.0 / 2 % 4
    }

    fn node(self, root: &Node) -> Node {
        let mut n = root.clone();
        for _ in 0..self.depth() {
            n = n.first_child().expect("validated singleton operand");
        }
        n
    }

    fn site(self, root: &Node) -> Site {
        use rowan::Language;
        let mut site = Site::new(root, 0);
        if self.depth() != 0 {
            let green = root.green();
            let mut n = &*green;
            for _ in 0..self.depth() {
                n = n.children().next().unwrap().into_node().unwrap();
            }
            site.2 = yu_syntax::YulangLanguage::kind_from_raw(n.kind());
        }
        site
    }
}

impl Sites {
    // Only the first conflict needs a witness. Look up the first eligible
    // occurrence before a successful solve consumes the dispatch sites.
    pub(super) fn producer(&self, id: Id) -> Option<Node> {
        self.occurrences
            .iter()
            .find_map(|(k, n)| (k.port() == id && k.0 & 1 != 0).then(|| k.node(n)))
    }
}

// DispatchRepresentation.get_iff and InstantiatedDispatch.read_iff.
// A producer in the body and a producer provided by the caller each
// supply independent lower and upper bits. A missing hit does not imply
// that it is safe to discard the exclusion bit for future calls.
#[derive(Debug)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
struct Table(Vec<Flags>);

// CSR.Rust.exact preserves the order and multiplicity of outgoing
// edges, including empty rows. One sentinel terminates the last row.
#[derive(Debug)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(super) struct Successors {
    offsets: Vec<usize>,
    edges: Vec<Id>,
}

impl Successors {
    pub(super) fn len(&self) -> usize {
        self.offsets.len() - 1
    }
}

impl std::ops::Index<Id> for Successors {
    type Output = [Id];

    fn index(&self, i: Id) -> &[Id] {
        &self.edges[self.offsets[i]..self.offsets[i + 1]]
    }
}

pub(super) fn transpose(g: &Graph) -> Successors {
    let (offsets, edges) = crate::recursive::graph::transpose_by(g.ports.len(), |i| &g.before[i]);
    Successors { offsets, edges }
}

impl Table {
    fn build(g: &Graph, after: &Successors) -> Self {
        Self::propagate(after, |i| Self::seed(g, i))
    }

    fn seed(g: &Graph, i: Id) -> Flags {
        let cap = g.ports[i].lower;
        let least = g
            .assumed
            .alternatives
            .get(i)
            .copied()
            .flatten()
            .unwrap_or(cap);
        Flags::encode(least, cap)
    }

    fn flags(&self, i: Id) -> Flags {
        self.0[i]
    }

    fn get(&self, i: Id) -> Option<Base> {
        self.flags(i).key()
    }

    fn read(&self, incoming: &Incoming, i: Id) -> Option<Base> {
        self.flags(i).add(incoming.flags(i)).key()
    }
}

#[cfg(test)]
pub(in super::super) fn recording() -> bool {
    observations::recording()
}

impl Graph {
    pub(in super::super) fn direct_input(&mut self, ports: (Id, Id, Id), site: &Node) {
        self.direct_inputs.insert(ports, site.clone());
    }

    // GroundedDispatch.delivered_iff. Retain the selected key both
    // at the direct site and through reopened dictionary slots. The
    // packed pass already carries widening keys on scalars. A list
    // needs its element key even when the element widens.
    pub(super) fn retain_input(&mut self, source: Id, selector: &Selector, item: Id, key: Base) {
        let list = selector.unary().is_some() && self.has_list(source);
        if !list && !matches!(key, Base::Int | Base::Str | Base::Bool) {
            return;
        }
        let ports = (source, selector.port, item);
        if let Some(site) = self.direct_inputs.remove(&ports) {
            #[cfg(test)]
            if !list {
                attached::output_replay::grounded::emit(&site, ports);
            }
            self.inner_representations.push((site, key));
        }
        self.retain_role_key(item, selector, key);
    }

    // The formal port, not just the particular value that arrived,
    // determines which instance of a shared callback must be entered.
    pub(in super::super) fn argument_site(&mut self, callee: CallTarget, argument: &Node) {
        if let Some(arrow) = callee.arrow(self) {
            self.representation_site(arrow.input, argument);
        }
    }

    pub(in super::super) fn representation_site(&mut self, i: Id, n: &Node) {
        self.dispatch
            .edit()
            .occurrences
            .push((Occurrence::new(i, false), n.clone()));
    }

    pub(in super::super) fn expression_site(&mut self, id: Id, node: &Node) {
        let producer = self.ports[id].lower != Bound::NEVER || node.kind() == K::OperatorChain;
        self.empty_site(id, node);
        self.dispatch
            .edit()
            .occurrences
            .push((Occurrence::new(id, producer), node.clone()));
    }

    // The argument head and its chain remain distinct ordered occurrences.
    // Empty columns, unlike dispatch sites, require the exact nodes now.
    pub(in super::super) fn singleton_head(&mut self, id: Id, root: &Node) {
        let argument = root.kind() == K::MlArgument;
        let head = Occurrence::below(
            id,
            self.ports[id].lower != Bound::NEVER,
            1 + usize::from(argument),
        );
        if self.ports[id].result == lists::ResultKind::Empty {
            self.empty_site(id, &head.node(root));
            if argument {
                self.empty_site(id, &root.first_child().unwrap());
            }
        }
        let sites = &mut self.dispatch.edit().occurrences;
        sites.push((head, root.clone()));
        if argument {
            sites.push((Occurrence::below(id, true, 1), root.clone()));
        }
    }

    pub(in super::super) fn singleton_input(&mut self, callee: CallTarget, tail: &Node) {
        if let Some(arrow) = callee.arrow(self) {
            self.dispatch
                .edit()
                .occurrences
                .push((Occurrence::below(arrow.input, false, 1), tail.clone()));
        }
    }

    pub(in super::super) fn prepare_dispatch(&mut self, open: bool) -> Option<Arc<Cache>> {
        let Sites {
            occurrences: sites,
            links,
        } = std::mem::take(self.dispatch.edit());
        if !open && !self.reference_centers.is_empty() {
            self.plan_float_references();
        }
        if sites.is_empty() && links.is_empty() {
            return None;
        }
        let has_wide = self
            .ports
            .iter()
            .any(|p| p.lower.scalars.contains(Base::Rat) || p.lower.scalars.contains(Base::Float));
        // DispatchTransport.Cold.skip is local. Keep exclusion bits
        // when a later body can add a hit of its own.
        let active = has_wide || links.iter().any(|(_, l)| l.downstream());
        if !open && !active {
            #[cfg(test)]
            observations::record(self, None);
            return None;
        }
        let after = transpose(self);
        let base = Table::build(self, &after);
        #[cfg(test)]
        let snapshot = observations::record(self, Some(&base));
        self.finish_dispatch(
            open,
            Sites {
                occurrences: sites,
                links,
            },
            after,
            base,
            has_wide,
            active,
            #[cfg(test)]
            snapshot,
        )
    }

    // The only producers in a projected definition are its input slots
    // and the local constants. The incidence relation is already in
    // dependency order. No assumptions, cells or dictionary requests.
    pub(in super::super) fn direct_dispatch<'a>(
        &mut self,
        size: usize,
        term: impl Fn(Id) -> (Bound, &'a [Id]),
    ) -> Arc<Cache> {
        let sites = std::mem::take(self.dispatch.edit());
        let (offsets, edges) = crate::recursive::graph::transpose_by(size, |i| term(i).1);
        let after = Successors { offsets, edges };
        let mut flags = Vec::with_capacity(size);
        let mut wide = false;
        for i in 0..size {
            let (b, sources) = term(i);
            let seed = Flags::encode(b, b);
            wide |= seed.has_hit();
            flags.push(sources.iter().fold(seed, |f, &j| f.add(flags[j])));
        }
        let active = wide || sites.links.iter().any(|(_, link)| link.downstream());
        self.finish_dispatch(
            true,
            sites,
            after,
            Table(flags),
            wide,
            active,
            #[cfg(test)]
            None,
        )
        .expect("an open definition always retains its dispatch")
    }

    fn finish_dispatch(
        &mut self,
        open: bool,
        Sites {
            occurrences: sites,
            links,
        }: Sites,
        after: Successors,
        base: Table,
        has_wide: bool,
        active: bool,
        #[cfg(test)] snapshot: Option<String>,
    ) -> Option<Arc<Cache>> {
        if has_wide {
            self.inner_representations.extend(
                sites
                    .iter()
                    .filter_map(|(i, n)| base.get(i.port()).map(|key| (i.node(n), key))),
            );
        }
        if active && !links.is_empty() {
            #[cfg(test)]
            let path = snapshot.as_ref().map(|s| format!("⟨{s}, [], []⟩"));
            self.inner_calls.extend(links.iter().filter_map(|(n, l)| {
                Some((
                    n.clone(),
                    l.send(
                        &base,
                        None,
                        #[cfg(test)]
                        path.as_deref(),
                    )?,
                ))
            }));
        }
        open.then(|| {
            Arc::new(Cache {
                columns: symbolic::Columns::fresh(),
                after,
                #[cfg(test)]
                snapshot,
                base,
                has_wide: active,
                calls: links
                    .into_iter()
                    .map(|(n, link)| (Site::new(&n, 0), link))
                    .collect(),
                requests: groups::requests(self, &sites),
                sites: sites
                    .into_iter()
                    .map(|(i, n)| (i.site(&n), i.port()))
                    .collect(),
            })
        })
    }

    // A solved function can have published all its dispatch sites already.
    // Follow only the suppliers of its cells, even after SCC remapping.
    fn plan_float_references(&mut self) {
        let float = Bound::scalar(Base::Float);
        if !self.ports.iter().any(|p| p.lower == float) {
            merge_float_cells(
                &mut self.float_cells,
                self.reference_centers
                    .iter()
                    .map(|site| (site.node.clone(), false)),
            );
            return;
        }

        let mut open = vec![false; self.ports.len()];
        self.mark_interface(
            self.members.iter().chain(&self.projections).copied(),
            |i, pos| {
                if !pos && !self.ports[i].annotated() {
                    open[i] = true;
                }
            },
        );
        #[derive(Clone, Copy, Default)]
        struct Supply {
            blocked: bool,
            actual: bool,
            flags: Flags,
        }
        let mut cones = Cones::default();
        let mut supply = |id| {
            cones.read(
                id,
                |i| &self.before[i],
                |i| Supply {
                    blocked: open[i]
                        || !self.leaf(i)
                        || self.product_bounds.contains_key(&i)
                        || (self.before[i].is_empty() && self.ports[i].lower == Bound::NEVER),
                    actual: self.ports[i].lower == float,
                    flags: Table::seed(self, i),
                },
                |a, b| {
                    a.blocked |= b.blocked;
                    a.actual |= b.actual;
                    a.flags = a.flags.add(b.flags);
                },
            )
        };

        // A blocker on any path also reaches its endpoint. At an unblocked
        // center every real float path is clear. A dispatch hit alone can
        // come from an assumption, and the original input can differ.
        let plans = self
            .reference_centers
            .iter()
            .map(|site| {
                let i = site.input;
                let center = self.value_root(i);
                let at = supply(center);
                let ok = !at.blocked
                    && at.actual
                    && at.flags.key() == Some(Base::Float)
                    && (center == i || !supply(i).blocked);
                (site.node.clone(), ok)
            })
            .collect::<Vec<_>>();
        merge_float_cells(&mut self.float_cells, plans);
    }

    pub(in super::super) fn take_representations(&mut self) -> Vec<(Node, Base)> {
        self.prepare_dispatch(false);
        self.collect_role_keys();
        // The solved element type distinguishes masks even when the
        // expression produces no values or no physical list tag.
        for ((_, key, _), site) in &self.direct_inputs {
            if site.kind() == K::IndexTail
                && let Some(center) = self.list_center(*key)
            {
                let port = &self.ports[center];
                let bit = Bound::scalar(Base::Bool);
                if self.receiver_bound(center) == bit || port.upper == Some(bit) {
                    self.inner_representations.push((site.clone(), Base::Bool));
                }
            }
        }
        std::mem::take(&mut self.inner_representations)
    }
}

// Use offsets relative to the definition when a cached scheme is moved.
// Different nested postfix tails can have the same head position.
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
struct Site(i64, u32, K);

fn offset(n: &Node) -> i64 {
    i64::from(u32::from(n.text_range().start()))
}

impl Site {
    fn new(n: &Node, delta: i64) -> Self {
        Site(offset(n) + delta, n.text_range().len().into(), n.kind())
    }
}

#[derive(Debug)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(in super::super) struct Cache {
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    columns: symbolic::Columns,
    after: Successors,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    snapshot: Option<String>,
    base: Table,
    has_wide: bool,
    requests: Option<Box<groups::Requests>>,
    sites: rustc_hash::FxHashMap<Site, Id>,
    calls: rustc_hash::FxHashMap<Site, Links>,
}

#[derive(Debug, Clone)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(in super::super) struct Bindings {
    #[cfg_attr(not(target_family = "wasm"), serde(with = "image::owner"))]
    cache: Arc<Cache>,
    body: i64,
    inputs: Box<[(String, Id)]>,
    shared: Option<Arc<groups::Shared>>,
}

pub(in super::super::super) struct Instance {
    cache: Arc<Cache>,
    delta: i64,
    incoming: Incoming,
    #[cfg(test)]
    path: Option<String>,
    shared: Option<Box<groups::Choices>>,
}

impl Cache {
    pub(in super::super) fn tracks_roles(&self) -> bool {
        self.requests.is_some()
    }

    pub(in super::super) fn bind(
        self: &Arc<Self>,
        body: &Node,
        params: &LexicalPorts,
        shared: &[Vec<usize>],
    ) -> Option<Box<Bindings>> {
        (!params.is_empty() || self.tracks_roles()).then(|| {
            Box::new(Bindings {
                cache: self.clone(),
                body: offset(body),
                shared: groups::bind(self.requests.as_deref(), shared),
                inputs: params.iter().map(|(n, &i)| (n.to_owned(), i)).collect(),
            })
        })
    }
}

impl Scheme {
    // A recursive frame reuses its scalar dictionary keys on the back
    // edges. Read the solved formal port at the entry and at every jump.
    // A literal supplied at the first call may have a narrower tag.
    pub(in super::super::super) fn frame_inputs(
        &self,
        f: &Definition,
        local: &mut Env,
    ) -> HashSet<String> {
        let keys: HashSet<_> = self.dictionary_inputs(f).into_iter().collect();
        if !keys.is_empty()
            && let (Some(plan), Some(instance)) = (&self.dispatch, &local.representations)
            && Arc::ptr_eq(&plan.cache, &instance.cache)
        {
            for (name, port) in &plan.inputs {
                if keys.contains(name)
                    && let Some(b) = plan.cache.base.read(&instance.incoming, *port)
                    && let Some(arg) = local.names.get_mut(name)
                {
                    arg.recover_representation(|| Some(b));
                }
            }
        }
        keys
    }

    pub(in super::super::super) fn specialize_dispatch(&self, f: &Definition, local: &mut Env) {
        if let Some(s) = &self.dispatch {
            s.specialize(s.body - offset(&f.body), local);
        }
    }
}

impl Bindings {
    pub(in super::super) fn specialize(&self, delta: i64, local: &mut Env) {
        let s = self;
        let roles = local.role_slots.take();
        let entries = || {
            s.inputs
                .iter()
                .filter_map(|(name, i)| Some((*i, local.get(name)?.upper_tag()?)))
        };
        let supplied = local.numeric.as_ref().and_then(|s| s.received.as_ref());
        let transferred = || supplied.into_iter().flat_map(|xs| xs.iter());
        // Without a wide source no new widening can be selected.
        if roles.is_none()
            && !s.cache.has_wide
            && !transferred().any(|(_, v)| v.has_hit())
            && !entries().any(|(_, b)| matches!(b, Base::Float | Base::Rat))
        {
            #[cfg(test)]
            observations::instance(&s.cache, entries(), supplied, None);
            return;
        }
        let facts = entries()
            .map(|(i, b)| (i, Flags::concrete(b)))
            .chain(transferred());
        let dense = || Table::receive(&s.cache.after, entries(), transferred());
        let incoming = s
            .cache
            .columns
            .interpret(&s.cache.after, &s.cache.base, facts)
            .unwrap_or_else(|| Incoming::Dense(dense()));
        #[cfg(test)]
        {
            let full = dense();
            for i in 0..s.cache.after.len() {
                let base = s.cache.base.flags(i);
                assert_eq!(base.add(incoming.flags(i)), base.add(full.flags(i)));
            }
        }
        #[cfg(test)]
        let path = observations::instance(&s.cache, entries(), supplied, Some(&incoming));
        local.representations = Some(Rc::new(Instance {
            cache: s.cache.clone(),
            shared: s
                .shared
                .as_ref()
                .map(|groups| groups.select(&s.cache.base, &incoming, roles.as_deref())),
            incoming,
            #[cfg(test)]
            path,
            delta,
        }));
    }
}

impl Instance {
    pub(in super::super::super) fn for_call(
        &self,
        node: &Node,
    ) -> Option<Rc<HashMap<usize, Base>>> {
        let formal = self
            .cache
            .requests
            .as_ref()?
            .calls
            .get(&Site::new(node, self.delta))?;
        self.shared.as_ref()?.for_call(*formal)
    }

    pub(in super::super::super) fn index_key(&self, node: &Node) -> Option<Base> {
        self.shared.as_ref()?.argument(&Site::new(node, self.delta))
    }

    // At a binary method the field tail also has a receiver site.
    // Its dictionary key belongs to the argument at application time.
    pub(in super::super::super) fn apply_method_argument(&self, node: &Node, value: &mut Data) {
        value.recover_representation(|| {
            self.shared.as_ref()?.argument(&Site::new(node, self.delta))
        });
    }

    fn lookup(&self, node: &Node) -> Option<Option<Base>> {
        let site = Site::new(node, self.delta);
        if let Some(key) = self.shared.as_ref().and_then(|g| g.get(&site)) {
            return Some(key);
        }
        let i = *self.cache.sites.get(&site)?;
        Some(self.cache.base.read(&self.incoming, i))
    }
}

impl Driver<'_> {
    // A partially solved call can have both locally discharged slots
    // and slots forwarded by the caller's own specialization.
    pub(in super::super::super) fn role_choices(
        &self,
        env: &Env,
        site: &Node,
    ) -> Option<Rc<HashMap<usize, Base>>> {
        let forwarded = env.representations.as_ref().and_then(|p| p.for_call(site));
        let Some(fixed) = self.decisions.fixed_roles.get(site) else {
            return forwarded;
        };
        let Some(mut keys) = forwarded else {
            return Some(fixed.clone());
        };
        Rc::make_mut(&mut keys).extend(fixed.iter());
        Some(keys)
    }

    pub(in super::super::super) fn list_receiver_base(
        &self,
        env: &Env,
        site: &Node,
    ) -> Option<Base> {
        if site.kind() != K::FieldTail {
            return None;
        }
        env.representations
            .as_ref()
            .and_then(|p| p.shared.as_ref()?.get(&Site::new(site, p.delta)))
            .unwrap_or_else(|| self.decisions.representations.get(site).copied())
    }

    // A tag is an upper bound. Conversion stays lazy (Data::represented)
    // so a display of the unconverted payload keeps the original value.
    #[inline]
    pub(in super::super::super) fn apply_representation(
        &self,
        env: &Env,
        node: &Node,
        value: &mut Data,
    ) {
        self.apply_scoped_representation(env.representations.as_deref(), node, value)
    }

    #[inline]
    pub(in super::super::super) fn apply_scoped_representation(
        &self,
        local: Option<&Instance>,
        node: &Node,
        value: &mut Data,
    ) {
        if local.is_some() || !self.decisions.representations.is_empty() {
            value.recover_representation(|| {
                // A local decision of None still hides the global key.
                // A direct method's non-widening key can name its first
                // argument. Only fixed_input consumes it at dispatch.
                local.and_then(|p| p.lookup(node)).unwrap_or_else(|| {
                    self.decisions
                        .representations
                        .get(node)
                        .copied()
                        .filter(|b| matches!(b, Base::Rat | Base::Float))
                })
            });
        }
    }
}

#[cfg(test)]
#[test]
fn a_probe_can_add_and_consume_sites_without_changing_the_source_graph() {
    let text: Arc<str> = "1".into();
    let header = Arc::new(yu_syntax::scan_header(text.clone()));
    let parsed = yu_syntax::parse_file(text, header, Arc::default());
    let node = Node::new_root(parsed.green().clone());
    let mut g = Graph::default();
    let a = g.literal(Bound::scalar(Base::Int));
    let b = g.literal(Bound::scalar(Base::Float));
    g.expression_site(a, &node);

    let mut probe = g.probe();
    assert!(std::ptr::eq(&*g.origins, &*probe.origins));
    assert!(std::ptr::eq(&*g.dispatch, &*probe.dispatch));
    probe.expression_site(b, &node);
    assert_eq!(probe.dispatch.producer(b).as_ref(), Some(&node));
    assert_eq!(g.dispatch.producer(b), None);
    assert_eq!(probe.dispatch.occurrences.len(), 2);
    probe.prepare_dispatch(false);
    assert!(probe.dispatch.occurrences.is_empty());
    assert_eq!(g.dispatch.occurrences.len(), 1);
    assert_eq!(g.dispatch.producer(a).as_ref(), Some(&node));
}

#[cfg(test)]
#[test]
fn diagnostic_sites_retain_the_first_eligible_expression_at_collection_time() {
    let text: Arc<str> = "1".into();
    let header = Arc::new(yu_syntax::scan_header(text.clone()));
    let parsed = yu_syntax::parse_file(text, header, Arc::default());
    let root = Node::new_root(parsed.green().clone());
    let chain = root
        .descendants()
        .find(|n| n.kind() == K::OperatorChain)
        .unwrap();
    let literal = chain.first_child().unwrap();
    let mut g = Graph::default();
    let a = g.port();
    let b = g.port();
    g.expression_site(a, &literal);
    g.expression_site(b, &chain);
    g.ports[a].lower = Bound::scalar(Base::Int);
    g.representation_site(a, &root);
    assert_eq!(g.dispatch.producer(a), None);
    g.expression_site(a, &literal);
    g.expression_site(a, &chain);
    assert_eq!(g.dispatch.producer(a).as_ref(), Some(&literal));
    assert_eq!(g.dispatch.producer(b).as_ref(), Some(&chain));
    assert_eq!(
        g.dispatch
            .occurrences
            .iter()
            .map(|(i, _)| i.port())
            .collect::<Vec<_>>(),
        [a, b, a, a, a]
    );
}

#[cfg(test)]
#[test]
fn outgoing_port_slices_preserve_empty_parallel_and_self_edges() {
    let mut g = Graph::default();
    assert_eq!(transpose(&g).len(), 0);
    for _ in 0..5 {
        g.port();
    }
    g.before.extend(0, [2, 3, 2]);
    g.before.extend(1, [2, 1]);
    g.before.push(4, 3);
    let after = transpose(&g);
    assert_eq!(after.len(), 5);
    assert!(after[0].is_empty());
    assert_eq!(&after[1], &[1]);
    assert_eq!(&after[2], &[0, 0, 1]);
    assert_eq!(&after[3], &[0, 4]);
    assert!(after[4].is_empty());
}

#[cfg(test)]
#[test]
fn singleton_sites_match_eager_occurrences_and_formal_overrides() {
    let text: Arc<str> = "my f 名 = g 名 3".into();
    let header = Arc::new(yu_syntax::scan_header(text.clone()));
    let parsed = yu_syntax::parse_file(text, header, Arc::default());
    let root = Node::new_root(parsed.green().clone());
    let mut count = 0;
    for tail in root.descendants().filter(|n| n.kind() == K::MlArgument) {
        count += 1;
        let chain = tail.first_child().unwrap();
        let head = chain.first_child().unwrap();
        assert_eq!(tail.text_range(), head.text_range());
        for anchor in [&chain, &tail] {
            let collect = |compact: bool| {
                let mut g = Graph::default();
                let input = g.port();
                let output = g.port();
                let row = g.row();
                let f = g.arrow(input, output, row);
                let id = g.literal(Bound::scalar(Base::Float));
                if compact {
                    g.singleton_head(id, anchor);
                    if anchor == &chain {
                        g.expression_site(id, &chain);
                    }
                    g.singleton_input(f.into(), &tail);
                } else {
                    g.expression_site(id, &head);
                    g.expression_site(id, &chain);
                    g.argument_site(f.into(), &chain);
                }
                let sites: Vec<_> = g
                    .dispatch
                    .occurrences
                    .iter()
                    .map(|(i, n)| (i.port(), i.node(n), i.site(n)))
                    .collect();
                assert_eq!(g.dispatch.producer(id).as_ref(), Some(&head));
                assert!(g.dispatch.producer(input).is_none());
                let dispatch = g.prepare_dispatch(true).unwrap();
                assert_eq!(dispatch.sites[&Site::new(&head, 0)], id);
                assert_eq!(dispatch.sites[&Site::new(&chain, 0)], input);
                (sites, g.take_representations())
            };
            assert_eq!(collect(false), collect(true));
        }
    }
    assert_eq!(count, 2);
}
