//! Collapse inclusion cycles before reading multiple signatures from
//! a recursive component. Keep the original interface variables: two
//! distinct inputs may feed the same cycle. Visible concrete operations
//! were already filtered per site and are never merged here.
use super::*;

mod binders;
#[cfg(test)]
mod origins;
mod products;
mod row_origins;
mod scalars;
use scalars::{Reader, Series};
mod spreads;
#[cfg(test)]
mod structural;
mod sweep;
use sweep::collapse;

// Direct reads of these roots cost at most two edges per request.
fn shallow(g: &Graph, root: Id) -> bool {
    let inputs = &g.before[root];
    inputs.len() <= 2 && inputs.iter().all(|&i| g.before[i].is_empty())
}

// SequenceScheme.field_check_iff. Retain the suppliers of a row
// crossing a sequence boundary. A shared field may itself be the
// join of several lower bounds.
fn row_bounds(layout: &mut Layout) -> Ty {
    let mut sources = std::mem::take(&mut layout.sources);
    // Product links are walked with a stack. Restore the constructors'
    // order before joining their fields (including nested alternatives).
    sources.sort_by_key(|s| match s {
        defaults::Origin::Literal(Ty::Product(_, l)) => l.id,
        defaults::Origin::Parameter(i) => *i,
        _ => Id::MAX,
    });
    Ty::join(
        sources
            .into_iter()
            .map(|source| match source {
                defaults::Origin::Literal(ty) => ty,
                defaults::Origin::Parameter(i) => Ty::Output(vec![i], Bound::NEVER),
            })
            .collect(),
    )
}

impl Graph {
    pub fn collapse_cycles(&mut self) {
        let mut values: Vec<_> = self
            .ports
            .iter()
            .map(|p| p.top() || p.lower != Bound::default())
            .collect();
        let mut tails = vec![false; self.rows.len()];
        self.family_roots(|i| values[i] = true);
        if let Some(routes) = &self.families {
            for h in &routes.arms {
                for &(_, id) in &h.callbacks {
                    tails[id] = true;
                }
            }
        }
        for &target in self.product_bounds.keys() {
            values[target] = true;
        }
        for &(_, ref key, item) in &self.elements {
            values[item] = true;
            if let Some(key) = key {
                for &(_, id) in &key.rows {
                    tails[id] = true;
                }
            }
        }
        // SccSources.reserve_iff. The arithmetic pass can name a shared
        // carrier *after* this reduction. Aliasing it to its input here
        // would introduce a dependency in the reverse direction.
        for &(carrier, result, op) in &self.operators {
            let source = if op == Arithmetic::Div {
                result
            } else {
                carrier
            };
            values[source] = true;
        }
        self.mark_interface(self.members.iter().copied(), |i, pos| {
            if let Some(a) = self.arrow_at(i) {
                if !pos {
                    tails[a.latent] = true;
                } else if let Some(&r) = self.computations.get(&a.input) {
                    for &path in self.paths(&r) {
                        tails[path] = true;
                    }
                }
            } else if !pos {
                values[i] = true;
            }
        });
        let ports = shared::Ports::new(self);
        for id in ports.leaves {
            values[id] = true;
        }
        for id in ports.rows {
            tails[id] = true;
        }
        let mut edges = self.before.take_rows(self.ports.len());
        #[cfg(test)]
        let sweep = routes::observations::scc::Before::read(&edges, &values);
        self.value_roots = collapse(&mut edges, &values);
        #[cfg(test)]
        if let Some(pass) = sweep.check("value sweep", &self.value_roots, &edges, Some(self)) {
            self.replay.get_or_insert_default().scalar_reads = Some(pass);
        }
        // Index the structured lower bounds once for the whole SCC.
        for (target, sources) in std::mem::take(&mut self.product_bounds) {
            self.product_bounds
                .entry(self.value_roots[target])
                .or_default()
                .extend(sources);
        }
        self.before.install(edges);
        for i in 0..self.ports.len() {
            let j = self.value_roots[i];
            let lower = self.ports[i].lower;
            self.ports[j].lower = self.ports[j].lower.join(lower);
            if i != j && lower != Bound::NEVER {
                self.bound_support.supply(j);
            }
        }
        // Removing an operation can break an otherwise strongly
        // connected component. Keep the edges for the per-key probes.
        if self.calls.is_empty()
            && !self.has_suffixes()
            && (self.grants.is_empty() && self.opened.is_empty() || self.handled.is_empty())
        {
            if !self.operations.is_empty() || self.families.is_some() || tails.contains(&true) {
                self.before_collapse = Some(Box::new(
                    self.projected_counts(
                        tails
                            .iter()
                            .enumerate()
                            .filter_map(|(i, &tail)| tail.then_some(i)),
                    ),
                ));
            }
            #[cfg(test)]
            routes::observations::scheme::snapshot(self);
            let mut rows = self.rows.take_rows();
            #[cfg(test)]
            let sweep = routes::observations::scc::Before::read(&rows, &tails);
            self.row_roots = collapse(&mut rows, &tails);
            #[cfg(test)]
            if let Some(pass) = sweep.check("row sweep", &self.row_roots, &rows, None) {
                self.replay.get_or_insert_default().row_reads = Some(pass);
            }
            self.rows.install(rows);
        }
    }

    fn row_root(&self, i: Id) -> Id {
        self.row_roots.get(i).copied().unwrap_or(i)
    }
    pub(super) fn value_root(&self, i: Id) -> Id {
        self.value_roots.get(i).copied().unwrap_or(i)
    }

    // §6.3. A stored receiver has one dictionary for the whole module.
    // Look through joins and structural arguments after all uses have
    // supplied their bounds, including calls in later SCCs.
    pub(in super::super) fn resolve_weak_displays(
        &mut self,
        roots: &[(Id, Formatting)],
    ) -> Result<(), Formatting> {
        if roots.is_empty() {
            return Ok(());
        }
        // The module is opened into fresh ports. Its published SCCs
        // have already been decomposed when building the schemes.
        debug_assert!(self.value_roots.is_empty());
        // One walk for both roles. A predecessor is only a route to a
        // product bound, not an exposed position of the receiver.
        let (display, debug) = exposure::collect(self, roots);
        #[cfg(test)]
        let trace = weak_probe::begin(self, &display, &debug);
        let outcome = self.fix_displays(&display, &debug);
        #[cfg(test)]
        if let Some(trace) = trace {
            trace.finish(self, outcome.err());
        }
        outcome
    }

    fn projection_budget(&self) -> usize {
        // One nominal and one parameter tuple per distinct closed node.
        // The scan still charges every visit, including repeated paths.
        TREE_LIMIT.saturating_add(self.closed_nominals.len().saturating_mul(2))
    }

    // One projection for the observed part of a solved component.
    // Retain the function parameters feeding these occurrences, but do
    // not publish unrelated obligations as part of a member's type.
    pub(in super::super) fn selection_types(&self, ports: &[Id]) -> Option<Vec<Ty>> {
        let env = self.selection_boundary(ports, None)?;
        let mut reader = env.reader(self);
        Some(ports.iter().map(|&id| reader.read(id, true)).collect())
    }

    // A closure-local free parameter may occur only in the result
    // of a mapper, not on any exported arrow. Keep its dependency
    // across calls without generalizing a concrete item again.
    pub(super) fn selection_reply(
        &self,
        input: Id,
        output: Id,
        inputs: columns::SelectionInputs,
    ) -> Option<(Ty, Option<Id>)> {
        let free = self.leaf(input) && self.receiver_bound(self.value_root(input)) == Bound::NEVER;
        let mut env = self.selection_boundary(&[output], free.then_some(input))?;
        // A structural projection may already be supplied through the
        // item or another input. Only name a missing source. Check all
        // original sources before installing any of the new labels.
        let mut provided = Cones::default();
        let free_paths: Vec<_> = inputs
            .labels
            .iter()
            .filter_map(|(&id, &var)| {
                let named =
                    |p: Id| env.values.contains_key(&p) || self.ports[p].lower != Bound::NEVER;
                let found = if inputs.labels.len() == 1 {
                    let mut found = false;
                    env.walk
                        .borrow_mut()
                        .values(self, id, |p| found |= named(p));
                    found
                } else {
                    provided.read(id, |i| &self.before[i], named, |a, b| *a |= b)
                };
                (!found).then_some((id, var))
            })
            .collect();
        for (id, var) in free_paths {
            env.values.insert(id, vec![var]);
            #[cfg(test)]
            env.sources.insert(id, vec![id]);
        }
        // ColumnCaptures.paths_iff. At a lexical boundary use the
        // binding available in the closure. Earlier inputs to that
        // binding can be absent, even when other paths still use them.
        let mut stops = inputs.captures;
        stops.retain(|p| !env.values.contains_key(p));
        if !stops.is_empty() {
            for &id in &stops {
                env.values.insert(id, vec![id]);
                #[cfg(test)]
                env.sources.insert(id, vec![id]);
            }
            env.captures = Some(Box::new(stops));
        }
        #[cfg(test)]
        {
            env.mapper = true;
        }
        let variable = if free && let Ty::Input(i, _) = env.read(self, input, false) {
            Some(i)
        } else {
            None
        };
        // Width can forget every common key when the fold seed is
        // open. Project the known constructors for storage only. Any
        // parameter still present needs its own application evidence.
        let mut reply = env.read(self, output, true);
        if self.ports[output].item_origin == ItemOrigin::Construction
            && let Ty::Product(fields, layout) = &mut reply
            && fields.is_empty()
            && layout.sources.len() > 1
            && layout
                .sources
                .iter()
                .all(|s| matches!(s, defaults::Origin::Literal(_)))
        {
            reply = row_bounds(layout);
        }
        Some((reply, variable))
    }

    fn selection_boundary(&self, ports: &[Id], input: Option<Id>) -> Option<Boundary> {
        let mut env = Boundary::default();
        let mut left = self.projection_budget();
        for &root in &self.members {
            env.scan(self, root, true, &mut left, 0)?;
        }
        if let Some(input) = input {
            env.scan(self, input, false, &mut left, 0)?;
        }
        for &port in ports {
            env.scan(self, port, true, &mut left, 0)?;
        }
        env.correlate(self);
        Some(env)
    }

    pub(in super::super) fn argument_demand(&self, port: Id) -> Option<Ty> {
        let mut env = Boundary::default();
        let mut left = self.projection_budget();
        env.scan(self, port, false, &mut left, 0)?;
        env.correlate(self);
        let demand = env.read(self, port, false);
        (!matches!(demand, Ty::Input(_, None | Some(Bound::NEVER)))).then_some(demand)
    }

    pub fn generalize(&self, root: Id) -> Option<Scheme> {
        self.generalize_shared(root, None)
    }

    pub(in super::super) fn generalize_shared(
        &self,
        root: Id,
        shared: Option<&mut Vec<Vec<usize>>>,
    ) -> Option<Scheme> {
        self.generalize_slice(root, shared, None)
    }

    fn generalize_slice(
        &self,
        root: Id,
        shared: Option<&mut Vec<Vec<usize>>>,
        keep: Option<&[usize]>,
    ) -> Option<Scheme> {
        let mut env = Boundary::new(self, root);
        let mut left = self.projection_budget();
        env.scan(self, root, true, &mut left, 0)?;
        // A list can have a different representative after appending.
        // Replay every product lower bound at the original weak slot,
        // even if the caller discards the expression result.
        if !self.product_bounds.is_empty() {
            for i in 0..env.shared.leaves.len() {
                let id = env.shared.leaves[i];
                if !env.alternatives.contains_key(&id) {
                    env.scan(self, id, true, &mut left, 0)?;
                }
            }
        }
        for slot in &self.positions {
            env.scan(self, slot.result, false, &mut left, 0)?;
        }
        env.division_outputs(self);
        let elements = env.elements(self, &mut left, shared, keep)?;
        let arithmetic = env.arithmetic(self, &mut left)?;
        let mut orders = Vec::new();
        let mut order_reader = env.reader(self);
        for &(a, b, ref kind) in &self.comparisons {
            let (xs, left) = order_reader.scalar(a);
            let (ys, right) = order_reader.scalar(b);
            let Comparison::Order { methods, .. } = kind else {
                return None;
            };
            if left != Bound::NEVER || xs.is_empty() || (ys.is_empty() && right == Bound::NEVER) {
                return None;
            }
            orders.push(Order {
                inputs: [xs.into_boxed_slice(), ys.into_boxed_slice()],
                right_lower: right,
                methods: methods.clone(),
            });
        }
        drop(order_reader);
        let displays = env.displays(&mut Series::new(self), &mut left)?;
        let mut pending = Vec::new();
        if let Some(calls) = self.result_calls.as_deref() {
            for call in calls.iter().filter(|r| r.choice.is_none()) {
                env.scan(self, call.result, false, &mut left, 0)?;
                for &id in &call.inputs {
                    env.scan(self, id, true, &mut left, 0)?;
                }
                // A plain alias reuses the closure itself. There is no
                // extra function body at which to consume a path entry.
                let alias = self.initializer.is_some() && call.opened == self.initializer;
                let path = (!alias)
                    .then(|| u32::from(call.site.text_range().start()))
                    .into_iter()
                    .chain(call.path.iter().copied())
                    .collect();
                let mut reader = env.reader(self);
                pending.push(source::ResultRequirement {
                    signature: call.signature.clone(),
                    path,
                    inputs: call
                        .inputs
                        .iter()
                        .map(|&id| reader.read(id, true))
                        .collect(),
                    result: reader.read(call.result, false),
                });
            }
        }
        // A forwarded higher application is an obligation of the
        // interface, even if this definition has no written types.
        // Project all its correlated ports with the same boundary.
        let mut demands = Vec::new();
        if let Some(uses) = self.applications.as_deref() {
            for usage in uses {
                let args = usage.arguments.as_ref()?;
                for &(_, id) in args {
                    env.scan(self, id, true, &mut left, 0)?;
                }
                let mut reader = env.reader(self);
                demands.push(
                    args.iter()
                        .map(|(pattern, id)| (pattern.clone(), reader.read(*id, true)))
                        .collect(),
                );
            }
        }
        env.correlate(self);
        let mut reader = env.reader(self);
        let ty = reader.read(root, true);
        #[cfg(test)]
        upper_probe::history::ready(self, root, &ty);
        let template = if self.positions.is_empty() {
            match &self.template {
                None => None,
                Some(g) => Some(Box::new(g.read_defaults(root)?)),
            }
        } else {
            // Every unresolved position belongs to this whole scheme.
            // Neither slicing nor dropping a captured obligation is valid.
            if self.template.is_some() || keep.is_some() {
                return None;
            }
            let hidden = self.private_position_inputs();
            let mut ds = Vec::new();
            for d in &self.positions {
                let Ty::Output(input, Bound::NEVER) = reader.read(d.input, true) else {
                    return None;
                };
                if input.is_empty() {
                    if hidden.contains(&d.input) {
                        continue;
                    }
                    return None;
                }
                ds.push(Position {
                    input,
                    index: d.index,
                    result: reader.read(d.result, false),
                });
            }
            (!ds.is_empty()).then(|| Box::new(Template::Positions(ds)))
        };
        drop(reader);
        let captures = (!self.shared.is_empty()).then(|| env.capture(self));
        let mut reader = env.reader(self);
        let weak_names = if self.weak_names.is_empty() {
            Box::default()
        } else {
            // Module closure projects each export from the same graph.
            // Only SCC collapse can change the keys of the weak set.
            let normalized: HashSet<_>;
            let ports = if self.value_roots.is_empty() {
                &self.weak_names
            } else {
                normalized = self
                    .weak_names
                    .iter()
                    .map(|&i| self.value_root(i))
                    .collect();
                &normalized
            };
            let mut names: Vec<_> = env
                .values
                .iter()
                .filter(|(id, _)| ports.contains(id))
                .flat_map(|(_, names)| names.iter().copied())
                .collect();
            names.sort_unstable();
            names.dedup();
            names.into_boxed_slice()
        };
        Some(Scheme {
            program: Default::default(),
            higher: None,
            constructor_demands: (!demands.is_empty()).then(|| demands.into()),
            // Even a closed choice has a body-relative evidence plan.
            // Do not intern it by the outer arrow alone.
            result_requirements: self.result_calls.is_some().then(|| pending.into()),
            error_lifts: Box::default(),
            live_variables: false,
            pure_rows: self
                .pure_rows
                .iter()
                .filter_map(|&r| {
                    let stored = self.stored_rows.get(&r);
                    let actual = env.row(self, stored.map_or(r, |bound| bound.actual));
                    (!actual.is_empty()).then(|| CheckedRow {
                        actual,
                        stored: stored.map(|bound| bound.allowed.clone()),
                    })
                })
                .collect(),
            callback_sources: Box::default(),
            fresh_callbacks: Box::default(),
            scalar_bindings: Box::default(),
            stored: None,
            captures,
            weak_names,
            #[cfg(test)]
            collector_report: self.collector_report(root, &ty, &elements),
            #[cfg(test)]
            guard_report: self.guard_report(root, &ty),
            #[cfg(test)]
            fold_report: self.fold_report(root, &elements),
            #[cfg(test)]
            index_report: self.index_report(root, &elements),
            #[cfg(test)]
            loop_report: self.loop_report(root, &ty, &elements),
            #[cfg(test)]
            state_report: self.state_report(root, &ty),
            #[cfg(test)]
            reply_report: None,
            #[cfg(test)]
            exchange_report: None,
            #[cfg(test)]
            local_report: self.local_report.clone(),
            #[cfg(test)]
            family_report: self.family_report(root, &ty),
            #[cfg(test)]
            multiplicity_report: self
                .before_collapse
                .as_deref()
                .or_else(|| env.counts.get())
                .and_then(|counts| counts.report(self, root, &ty)),
            #[cfg(test)]
            guard_syntax: None,
            #[cfg(test)]
            callback_state: self.callback_state(root, &ty),
            #[cfg(test)]
            transfers: None,
            #[cfg(test)]
            context_report: None,
            #[cfg(test)]
            sequence: None,
            #[cfg(test)]
            shared_report: self.shared_report(root, &ty),
            #[cfg(test)]
            branches_report: self.branches_report(root, &ty),
            #[cfg(test)]
            dictionary_report: self.dictionary_report(root, &ty, &elements),
            #[cfg(test)]
            arithmetic_report: self.arithmetic_report(root, &ty, &arithmetic),
            ty,
            elements: Requirements::All(elements),
            displays,
            arithmetic: super::operators::ordered(arithmetic)?,
            orders,
            dispatch: None,
            forwarding: self.exported_links(root, |i| reader.scalar(i).0),
            saved: None,
            has_origins: !env.origins.is_empty(),
            value_record_presence: self.record_result_view(root),
            demands: env.demands.into_boxed_slice(),
            template,
        })
    }

    fn read_defaults(&self, root: Id) -> Option<Template> {
        let mut env = Boundary::new(self, root);
        let mut left = self.projection_budget();
        env.scan(self, root, true, &mut left, 0)?;
        for default in &self.defaults {
            env.scan(self, default.from, true, &mut left, 0)?;
            env.scan(self, default.to, false, &mut left, 0)?;
        }
        env.division_outputs(self);
        env.elements(self, &mut left, None, None)?;
        env.arithmetic(self, &mut left)?;
        env.correlate(self);
        let mut reader = env.reader(self);
        Some(Template::Defaults {
            body: reader.read(root, true),
            defaults: self
                .defaults
                .iter()
                .map(|d| Choice {
                    thunk: d.thunk,
                    // Other SCC members are internal to this signature.
                    // Only this root's negative inputs are substituted.
                    missing: d.missing.as_ref().map(|keys| {
                        keys.iter()
                            .filter(|(id, _)| env.records.contains(id))
                            .cloned()
                            .collect()
                    }),
                    from: reader.read(d.from, true),
                    to: reader.read(d.to, false),
                })
                .collect(),
        })
    }
}

// Only the negative leaves of the selected interface supply fresh
// constants. An internal port of a recursive peer is not an extra input.
#[derive(Default)]
pub(super) struct Boundary {
    pub(super) walk: std::cell::RefCell<plans::Walk>,
    packed: HashMap<Id, Packed>,
    demands: Vec<(Id, DemandSite)>,
    pub(super) shared: shared::Ports,
    counts: std::cell::OnceCell<families::count::Projection>,
    records: HashSet<Id>,
    indexed: PortSet,
    appended: PortSet,
    origins: HashMap<Id, Vec<Id>>,
    spread_scans: spreads::Scans,
    product_reads: products::Reads,
    alternatives: HashMap<Id, Vec<Id>>,
    captures: Option<Box<PortSet>>,
    values: HashMap<Id, Vec<Id>>,
    // Keep source slots in lockstep. folds::group may rename stored IDs.
    #[cfg(test)]
    sources: HashMap<Id, Vec<Id>>,
    #[cfg(test)]
    mapper: bool,
    #[cfg(test)]
    reading: structural::Recorder,
    pub(super) tails: HashMap<Id, Vec<Id>>,
    tail_reads: std::cell::RefCell<row_origins::Reads>,
    pub(super) inputs: HashMap<Id, Vec<Id>>,
    pub(super) consumers: HashMap<Id, Id>,
    pub(super) through: computation::Relays,
    pub(super) emitted: HashMap<Key, Vec<Id>>,
}

impl Boundary {
    pub(super) fn repeated(
        &self,
        g: &Graph,
        row: Id,
        atoms: &[Atom],
        arms: Option<&[Id]>,
    ) -> Box<[usize]> {
        if atoms.is_empty() || matches!(atoms, [Atom::Import(..)]) {
            return Box::default();
        }
        let counts = g.before_collapse.as_deref().unwrap_or_else(|| {
            self.counts
                .get_or_init(|| g.projected_counts(self.tails.keys().copied()))
        });
        counts.repeated(row, atoms, arms)
    }

    // A receiver may depend on an associated item or the result of
    // division. Project it after those variables have been introduced.
    fn displays(
        &mut self,
        series: &mut Series<'_>,
        left: &mut usize,
    ) -> Option<Vec<FormatRequirement>> {
        fn open(t: &Ty) -> bool {
            match t {
                Ty::Top | Ty::Packed(_) => false,
                Ty::Output(ids, _) => !ids.is_empty(),
                Ty::List(_, item, _, _) | Ty::Enum(_, item) => open(item),
                Ty::Union(parts) => parts.iter().any(open),
                Ty::Product(fields, _) => fields.values().any(open),
                Ty::Arrow(..) | Ty::Input(..) => true,
            }
        }
        // A function with many independent receivers should not scan
        // all earlier demands at each use. Keep source order separately.
        let mut seen = HashMap::<(Formatting, Vec<Id>), Vec<(Bound, usize)>>::new();
        let mut demands = Vec::<FormatRequirement>::new();
        let g = series.g;
        for &(id, role) in &g.displays {
            let explicit = role == Formatting::Display && g.explicit_display.contains(&id);
            self.scan_with(series, id, true, left, 0)?;
            let receiver = series.read(self, id, true);
            if !open(&receiver) {
                continue;
            }
            if let Ty::Output(ids, b) = &receiver
                && g.displays.len() > 1
            {
                let bounds = seen.entry((role, ids.clone())).or_default();
                if let Some(&(_, index)) = bounds.iter().find(|(bound, _)| bound == b) {
                    demands[index].explicit |= explicit;
                    continue;
                }
                bounds.push((*b, demands.len()));
            }
            demands.push(FormatRequirement {
                receiver,
                role,
                explicit,
            });
        }
        Some(demands)
    }

    // DivisionWave.projected. Name every pending output before reading
    // receivers. The reverse dependency (a role result used by arithmetic)
    // needs the names registered by elements as well.
    fn division_outputs(&mut self, g: &Graph) {
        for &(_, result, op) in &g.operators {
            if op == Arithmetic::Div {
                #[cfg(test)]
                self.sources
                    .entry(g.value_root(result))
                    .or_default()
                    .push(result);
                self.values
                    .entry(g.value_root(result))
                    .or_default()
                    .push(result);
            }
        }
    }

    fn arithmetic(&mut self, g: &Graph, left: &mut usize) -> Option<Vec<Requirement>> {
        if !g.product_bounds.is_empty() {
            for &(carrier, _, _) in &g.operators {
                self.scan(g, carrier, true, left, 0)?;
            }
        }
        // Even a ground lower may need a wider carrier. Give it one
        // parameter, shared by the demand and all uses of its result.
        self.name_carriers(g);
        let order: PortMap<_> = g
            .dense_ops
            .iter()
            .map(|&(a, b, c, _)| (c, (a, b)))
            .collect();
        let mut reader = self.reader(g);
        let roles = g
            .operators
            .iter()
            .map(|&(carrier, result, op)| {
                if !g.leaf(carrier) {
                    return None;
                }
                let (inputs, lower) = reader.scalar(carrier);
                let structures: Vec<_> = self
                    .alternatives
                    .get(&carrier)
                    .into_iter()
                    .flatten()
                    .map(|&i| reader.read(i, true))
                    .collect();
                if inputs.iter().all(|&i| i == result && op == Arithmetic::Div)
                    && lower == Bound::default()
                    && structures.is_empty()
                {
                    return None;
                }
                let operands = order.get(&carrier).and_then(|&(a, b)| {
                    if lower != Bound::NEVER || !structures.is_empty() || inputs.len() > 2 {
                        return None;
                    }
                    let mut parameter = |i| match reader.scalar(i).0.as_slice() {
                        [x] if inputs.contains(x) => Some(*x),
                        _ => None,
                    };
                    Some((parameter(a)?, parameter(b)?))
                });
                Some(Requirement {
                    operands,
                    sites: g.operator_sites.get(&carrier).cloned().unwrap_or_default(),
                    carrier,
                    op,
                    inputs,
                    lower,
                    structures,
                    output: (op == Arithmetic::Div).then_some((result, g.ports[result].upper)),
                })
            })
            .collect::<Option<Vec<_>>>()?;
        drop(reader);
        // Preserve the actual result edge as well as its current
        // projection. A use such as twice true can need a fresh
        // carrier even when twice x = x + x printed just 'a.
        for role in &roles {
            if role.derived() {
                #[cfg(test)]
                self.sources
                    .entry(g.value_root(role.carrier))
                    .or_default()
                    .push(role.carrier);
                self.values
                    .entry(g.value_root(role.carrier))
                    .or_default()
                    .push(role.carrier);
            }
        }
        Some(roles)
    }

    // Include each associated item before examining any receiver.
    // Otherwise a union can silently lose an input that comes from a
    // later demand, depending on the order of applications.
    fn elements(
        &mut self,
        g: &Graph,
        left: &mut usize,
        shared: Option<&mut Vec<Vec<usize>>>,
        keep: Option<&[usize]>,
    ) -> Option<Vec<Element>> {
        let len = keep.map_or(g.elements.len(), <[usize]>::len);
        if len == 0 {
            return Some(Vec::new());
        }
        let requests = || (0..len).map(|i| &g.elements[keep.map_or(i, |indices| indices[i])]);
        for &(_, _, item) in requests() {
            if g.indexed_inputs.contains_key(&item)
                || g.has_product(item) && g.required.contains_key(&item)
            {
                // An unresolved Index or Fold can supply a whole row.
                // Keep its relation to the indexed receiver in the
                // signature until the caller supplies the actual source.
                self.scan(g, item, false, left, 0)?;
                continue;
            }
            if !g.leaf(item) {
                // A sibling producer can supply the shape of a union.
                // Only a downstream demand supplies an upper bound.
                if g.enum_sites.get(&item) != Some(&false) {
                    return None;
                }
                continue;
            }
            #[cfg(test)]
            self.sources
                .entry(g.value_root(item))
                .or_default()
                .push(item);
            self.values
                .entry(g.value_root(item))
                .or_default()
                .push(item);
        }
        let mut demands = Vec::with_capacity(len);
        let mut series = Series::new(g);
        for &(source, ref key, item) in requests() {
            let (inputs, lower) = if key.is_some()
                && g.variants
                    .get(&source)
                    .is_some_and(|(head, _)| head.layout.is_some())
            {
                // Group by the owner port. A parameter of the owner
                // does not identify the entire receiver.
                self.scan_with(&mut series, source, true, left, 0)?;
                (vec![source], Bound::NEVER)
            } else {
                if !g.leaf(source) {
                    return None;
                }
                let Ty::Output(inputs, lower) = series.read(self, source, true) else {
                    return None;
                };
                if (inputs.is_empty() && !g.fixed_receiver(lower, key.as_ref()))
                    || (lower != Bound::NEVER && key.is_none())
                {
                    return None;
                }
                (inputs, lower)
            };
            let key = if let Some(selector) = key {
                for &(_, id) in &selector.rows {
                    self.add_tail(g, id);
                }
                let i = selector.port;
                let (nominal, vars, lower) = if g.leaf(i) {
                    let Ty::Output(vars, lower) = series.read(self, i, true) else {
                        return None;
                    };
                    (None, vars, lower)
                } else {
                    let (head, _) = g.variants.get(&i)?;
                    if !matches!(head.owner, Nominal::Projected(_))
                        || head.layout.as_ref()?.arity != usize::from(selector.collection)
                    {
                        return None;
                    }
                    (Some(head.clone()), Vec::new(), Bound::NEVER)
                };
                Some(IndexKey {
                    collection: selector.collection,
                    explicit: selector.explicit,
                    consumed: selector
                        .consumed
                        .iter()
                        .map(|&(arg, invariant)| {
                            self.scan_with(&mut series, arg, true, left, 0)?;
                            Some((Arc::new(series.read(self, arg, true)), invariant))
                        })
                        .collect::<Option<_>>()?,
                    nominal,
                    member: g.visible_member(item, selector),
                    declaration: selector.declaration.clone(),
                    rows: selector.rows.clone(),
                    vars,
                    lower,
                })
            } else {
                None
            };
            demands.push(Element {
                inputs,
                lower,
                receiver: None,
                item,
                upper: if g.leaf(item) {
                    g.ports[item].upper.map(ItemBound::Scalar)
                } else if self.indexed.contains(&item) || g.has_product(item) {
                    Some(ItemBound::Views(smallvec::smallvec![Arc::new(
                        series.read(self, item, false)
                    )]))
                } else {
                    let (head, _) = g.variants.get(&item)?;
                    if key.is_none()
                        || !matches!(head.owner, Nominal::Projected(_))
                        || head.layout.as_ref()?.arity != 0
                    {
                        return None;
                    }
                    Some(ItemBound::Nominal(Box::new(head.clone())))
                },
                key,
            });
        }
        drop(series);
        let mut grouped = super::folds::group(demands, &mut self.values, shared)?;
        // Read type arguments after grouping has identified common
        // associated outputs, including those of preceding demands.
        let mut reader = self.reader(g);
        for demand in &mut grouped {
            if let [source] = demand.inputs.as_slice()
                && g.has_variant(*source)
            {
                if demand.lower != Bound::NEVER {
                    return None;
                }
                demand.receiver = Some(Box::new(reader.read(*source, true)));
                demand.inputs.clear();
            }
        }
        Some(grouped)
    }

    fn new(g: &Graph, root: Id) -> Self {
        let mut env = Self {
            shared: shared::Ports::new(g),
            ..Self::default()
        };
        for &id in &env.shared.leaves {
            #[cfg(test)]
            env.sources.entry(g.value_root(id)).or_default().push(id);
            env.values.entry(g.value_root(id)).or_default().push(id);
        }
        for i in 0..env.shared.rows.len() {
            env.add_tail(g, env.shared.rows[i]);
        }
        if !g.products.is_empty() {
            g.mark_interface([root], |id, pos| {
                if !pos && g.has_product(id) {
                    env.records.insert(id);
                }
            });
        }
        env
    }

    fn scan(&mut self, g: &Graph, i: Id, pos: bool, left: &mut usize, depth: usize) -> Option<()> {
        self.scan_with(&mut Series::new(g), i, pos, left, depth)
    }

    fn scan_with(
        &mut self,
        series: &mut Series<'_>,
        i: Id,
        pos: bool,
        left: &mut usize,
        depth: usize,
    ) -> Option<()> {
        let g = series.g;
        if pos && g.closed_nominals.contains(&i) {
            self.packed.insert(i, Packed::collect(g, i, left)?);
            return Some(());
        }
        *left = left.checked_sub(1)?;
        if depth > 128 {
            return None;
        }
        if let Some(a) = g.arrow_at(i) {
            self.spread_scans.arrow();
            let sites = g.family_sites(a, pos);
            let packets = g.latent_packets(&sites);
            for site in sites
                .into_iter()
                .chain(packets.into_iter().flat_map(|(_, sites)| sites))
            {
                let send = site.action.is_none();
                if !send {
                    for &(_, id) in &site.callbacks {
                        self.add_tail(g, id);
                    }
                }
                for (end, positive) in [(site.payload, send), (site.reply, !send || site.consumed)]
                {
                    if let Some((_, id)) = end {
                        // The current runtime represents family parameters
                        // by scalar slots and invariant list slots.
                        if !g.leaf(id) && !g.list_center(id).is_some_and(|c| g.leaf(c)) {
                            return None;
                        }
                        self.scan_with(series, id, positive, left, depth + 1)?;
                    }
                }
            }
            if !pos {
                self.add_tail(g, a.latent);
            } else if let Some(&action) = g.computations.get(&a.input) {
                for &path in g.paths(&action) {
                    self.add_tail(g, path);
                }
            }
            self.scan_with(series, a.input, !pos, left, depth + 1)?;
            self.scan_with(series, a.output, pos, left, depth + 1)?;
        } else if let Some((head, item)) = g.variants.get(&i) {
            if !pos && !g.enum_sites.contains_key(&i) {
                return None;
            }
            // A scalar reference constrained on both sides to the same
            // type has no free contents variable. Preserve its latent row.
            if !pos
                && head.owner == Nominal::Reference
                && let Some(a) = g.arrow_at(*item)
                && let Some(upper) = g.ports[a.output].upper
                && upper != Bound::NEVER
                && g.receiver_bound(a.output) == upper
            {
                self.add_tail(g, a.latent);
            } else {
                self.scan_with(series, *item, pos, left, depth + 1)?;
            }
        } else if let Some(item) = g.list_center(i) {
            if g.indexed_inputs.contains_key(&i) {
                self.indexed.insert(i);
            }
            // A fixed element type contributes its lower bound, never
            // a free parameter in the result of concatenation.
            if pos || g.ports[item].upper != Some(g.ports[item].lower) {
                // A closed nominal was supplied by an actual value edge.
                // Its invariant list center is exported as a producer,
                // even in the domain of a function (see read below).
                let fixed = g.closed_nominals.contains(&item);
                // An append can contribute record lower bounds to an
                // otherwise unrestricted input. Scan the constructors
                // without treating the empty common row as a demand.
                let supplied = g.ports[item].item_origin == ItemOrigin::Construction
                    && g.products.get(&item).is_some_and(|f| !product::tuple(f))
                    && !g.required.contains_key(&item);
                // A constructor flowing into the caller's item variable
                // supplies a lower bound. Its payload is an output even
                // on the negative (read) side of a reference. Keep the
                // caller's variable alongside it for an existing center.
                let written = g.enum_sites.get(&item) != Some(&false)
                    && g.variants
                        .get(&item)
                        .is_some_and(|(head, _)| fixed || head.list_input_payload());
                let appended = !pos
                    && (written
                        || g.ports[item].item_origin == ItemOrigin::Construction
                            && (g.has_list(item)
                                || (g.option_payload(item).is_some()
                                    && !g.enum_sites.contains_key(&item))
                                || (g
                                    .products
                                    .get(&item)
                                    .is_some_and(|fields| product::tuple(fields))
                                    && !g.provided.contains(&item)
                                    && !g.declared_record_presence.contains_key(&item)
                                    && g.known_record_sources(item))));
                if appended {
                    self.appended.insert(item);
                }
                self.scan_with(
                    series,
                    item,
                    pos || fixed || supplied || appended,
                    left,
                    depth + 1,
                )?;
                // Reading a field on a second argument supplies no row
                // constructor. Keep the unresolved receiver until a caller
                // can distinguish a nominal projection from a record.
                if !pos
                    && !fixed
                    && supplied
                    && !self.origins.get(&item).is_some_and(|sources| {
                        sources
                            .iter()
                            .any(|j| g.provided.contains(j) || g.sealed_record_views.contains(j))
                    })
                {
                    return None;
                }
            }
        } else if let Some(fields) = g.products.get(&i) {
            // Sharing a skeleton with the other branch of a join
            // does not itself constrain a parameter to be a product.
            if !pos && !g.required.contains_key(&i) {
                return None;
            }
            if pos
                && !product::tuple(fields)
                && !g.provided.contains(&i)
                && !g.sealed_record_views.contains(&i)
            {
                // Width forgets non-common keys. Keep the actual sources
                // for presence, stopping at a view that already checked
                // the declared field heads.
                let mut origins = Vec::new();
                visit(
                    i,
                    |j| {
                        if g.sealed_record_views.contains(&j) {
                            &[]
                        } else {
                            g.product_inputs.get(&j).map_or(&[], ProductLinks::as_slice)
                        }
                    },
                    |j| {
                        if g.provided.contains(&j)
                            || self.records.contains(&j)
                            || g.sealed_record_views.contains(&j)
                        {
                            origins.push(j);
                        }
                    },
                );
                if origins.len() > 1
                    || origins.first().is_some_and(|j| {
                        self.records.contains(j)
                            || g.spreads.contains_key(j)
                            || g.sealed_record_views.contains(j)
                    })
                {
                    for &j in &origins {
                        if g.provided.contains(&j) || g.sealed_record_views.contains(&j) {
                            self.scan_with(series, j, true, left, depth + 1)?;
                        }
                    }
                    self.origins.insert(i, origins);
                }
            }
            if pos && let Some(spread) = g.spreads.get(&i) {
                self.scan_tail(series, spread.tail, left, depth + 1)?;
            }
            for (key, &item) in fields {
                if pos || g.exposes(i, key) {
                    self.scan_with(series, item, pos, left, depth + 1)?;
                }
            }
        } else if !pos {
            if let Some(site) = g.demands.get(&i)
                && g.ports[i].upper == Some(site.bound)
            {
                self.demands
                    .push((g.named_values.get(&i).copied().unwrap_or(i), site.clone()));
            }
            if !g.ports[i].annotated() {
                let root = g.value_root(i);
                series.adding_name(root);
                #[cfg(test)]
                self.sources.entry(root).or_default().push(i);
                self.values
                    .entry(root)
                    .or_default()
                    .push(g.named_values.get(&i).copied().unwrap_or(i));
            }
        } else if !g.product_bounds.is_empty() {
            let products = self.product_reads.read(g, g.value_root(i));
            if !products.is_empty() {
                for &id in &products {
                    self.scan_with(series, id, true, left, depth + 1)?;
                }
                self.alternatives.insert(i, products);
            }
        }
        Some(())
    }

    pub(super) fn row(&self, g: &Graph, row: Id) -> Vec<Atom> {
        if let Some(atoms) = self.direct_row(g, row) {
            // Retain the independent region, transfer and removal certificates.
            #[cfg(test)]
            assert_eq!(atoms, self.planned_row(g, row));
            return atoms;
        }
        self.planned_row(g, row)
    }

    fn planned_row(&self, g: &Graph, row: Id) -> Vec<Atom> {
        let mut atoms = Vec::new();
        let share = self.tails.len() > 1 && !self.consumers.is_empty() && g.handled.is_empty();
        let mut origins = Vec::new();
        let mut sites = Vec::new();
        let mut region = self.walk.borrow_mut().region(g, g.row_root(row));
        #[cfg(test)]
        let (visited, mut paths) = (region.clone(), HashMap::new());
        for &k in &region {
            if let Some(vars) = self.tails.get(&k) {
                origins.extend_from_slice(vars);
            }
        }
        if self.consumers.is_empty() {
            atoms.extend(g.visible(row).iter().cloned().map(|op| Atom::Op(op, None)));
        } else {
            // With calls present, collapse_cycles preserves row IDs.
            debug_assert_eq!(g.row_root(row), row);
            region.retain(|i| self.consumers.contains_key(i) || g.handled.contains_key(i));
            // propagate emits at most one entry per (row, parent, op).
            for op in g.visible(row) {
                atoms.push(Atom::Op(op.clone(), self.operation(g, op, row, &region)));
            }
            if share {
                region.retain(|&i| self.through.live(i));
                sites = region;
            }
        }
        origins.sort_unstable();
        origins.dedup();
        #[cfg(test)]
        if let Some(query) = routes::observations::scc::row(g, row, &self.tails, &visited, &origins)
        {
            self.reading.row(query);
        }
        let mut batch = self.batch_plans(g, row, &origins, sites);
        for from in origins {
            atoms.push(g.returned(
                from,
                row,
                || match &mut batch {
                    Some(plans) => plans.remove(&from),
                    None => self.plan(g, from, row),
                },
                #[cfg(test)]
                paths.entry(from).or_default(),
            ));
        }
        atoms.sort();
        atoms.dedup();
        #[cfg(test)]
        routes::observations::scheme::project(
            g,
            row,
            g.row_root(row),
            &self.tails,
            &visited,
            &atoms,
            &paths,
        );
        atoms
    }

    fn scalar(&self, g: &Graph, i: Id) -> (Vec<Id>, Bound) {
        let mut vars = Vec::new();
        let mut lower = Bound::default();
        #[cfg(test)]
        let mut visited = Vec::new();
        let add = |k: Id| {
            #[cfg(test)]
            visited.push(k);
            if let Some(ids) = self.values.get(&k) {
                vars.extend_from_slice(ids);
            }
            lower = lower.join(g.ports[k].lower);
        };
        if let Some(stops) = &self.captures {
            visit(
                g.value_root(i),
                |p| {
                    if stops.contains(&p) {
                        &[]
                    } else {
                        &g.before[p]
                    }
                },
                add,
            );
        } else {
            self.walk.borrow_mut().values(g, g.value_root(i), add);
        }
        vars.sort();
        vars.dedup();
        #[cfg(test)]
        if self.mapper {
            origins::capture(g, i, &self.values, self.captures.as_deref(), &vars, lower);
        }
        #[cfg(test)]
        if let Some(query) = routes::observations::scc::scalar(
            g,
            i,
            &self.sources,
            &self.values,
            &visited,
            &vars,
            lower,
        ) {
            self.reading.scalar(query);
        }
        (vars, lower)
    }

    // A reference's writable and readable positions share one cell. If
    // its write variable is bounded by B, then read = B | write | others
    // is exactly B | others. Normalize this in the scheme so reopening
    // and returning the cell preserves its type across module boundaries.
    fn close_reference_tuple(payload: &mut Ty) {
        let Ty::Arrow(input, _, output) = payload else {
            return;
        };
        let (Some(Ty::Product(input, _)), Some(Ty::Product(output, _))) =
            (Arc::get_mut(input), Arc::get_mut(output))
        else {
            return;
        };
        if input.is_empty()
            || !input.keys().eq(output.keys())
            || !input.iter().zip(output.iter()).enumerate().all(
                |(index, ((key, write), (_, read)))| {
                    *key == Field::Index(index)
                        && matches!((write, read), (Ty::Input(_, _), Ty::Output(..)))
                },
            )
        {
            return;
        }
        for (write, read) in input.values().zip(output.values_mut()) {
            if let (Ty::Input(write, Some(upper)), Ty::Output(vars, lower)) = (write, read)
                && upper == lower
                && *lower != Bound::NEVER
            {
                vars.retain(|id| id != write);
            }
        }
    }

    fn written_contains_sequences(g: &Graph, id: Id) -> bool {
        let mut pending = vec![id];
        let mut seen = PortSet::default();
        while let Some(record) = pending.pop() {
            if !seen.insert(record) {
                continue;
            }
            let (Some(written), Some(fields)) = (
                g.declared_record_presence.get(&record),
                g.products.get(&record),
            ) else {
                continue;
            };
            for key in written.written.keys() {
                if let Some(&field) = fields.get(key) {
                    if g.has_list(field) {
                        return true;
                    }
                    if g.declared_record_presence.contains_key(&field) {
                        pending.push(field);
                    }
                }
            }
        }
        false
    }

    pub(super) fn read(&self, g: &Graph, i: Id, pos: bool) -> Ty {
        self.reader(g).read(i, pos)
    }
}

impl Reader<'_, '_> {
    fn read(&mut self, i: Id, pos: bool) -> Ty {
        let env = self.env;
        #[cfg(test)]
        env.reading.enter(self.series.g);
        if pos && let Some(t) = env.packed.get(&i) {
            let ty = Ty::Packed(t.clone());
            #[cfg(test)]
            env.reading.returned(env, self.series.g, i, pos, &ty);
            return ty;
        }
        self.read_open(i, pos)
    }

    // The members of a join, exposing the parameters of a constructor that
    // several of them share. A closed block has no slots to join.
    fn read_member(&mut self, ids: &[Id], i: Id) -> Ty {
        let g = self.series.g;
        let head = |id: &Id| g.variants.get(id).map(|(head, _)| head);
        if head(&i).is_some_and(|x| {
            joins::by_slot(x)
                && ids
                    .iter()
                    .any(|j| *j != i && head(j).is_some_and(|y| x.owner == y.owner))
        }) {
            #[cfg(test)]
            self.env.reading.enter(g);
            return self.read_open(i, true);
        }
        self.read(i, true)
    }

    fn read_open(&mut self, i: Id, pos: bool) -> Ty {
        let (env, g) = (self.env, self.series.g);
        let p = &g.ports[i];
        let ty = if pos && p.top() {
            Ty::Top
        } else if let Some(a) = p.arrow_in(i, &g.arrows, &g.wide_arrows) {
            let mut arguments = Box::default();
            let result = if pos {
                if let Some(&action) = g.computations.get(&a.input) {
                    arguments = g
                        .paths(&action)
                        .iter()
                        .map(|&r| (r, g.action_grant(r)))
                        .collect();
                }
                env.row(g, a.latent)
            } else {
                vec![Atom::Import(
                    a.latent,
                    g.contract(a.latent).cloned().unwrap_or_default(),
                    env.inputs.get(&a.latent).cloned().unwrap_or_default(),
                )]
            };
            let sites = g.family_sites(a, pos);
            let packets = g
                .latent_packets(&sites)
                .into_iter()
                .map(|(id, nested)| {
                    let atoms = env.row(g, id);
                    LatentPacket {
                        id,
                        repeated: env.repeated(g, id, &atoms, None),
                        suffixes: g.project_suffixes(id, &atoms),
                        atoms,
                        sites: env.read_families(g, nested),
                    }
                })
                .collect();
            let replay = g.replay_contract(a.latent, &result);
            Ty::Arrow(
                Arc::new(self.read(a.input, !pos)),
                Arc::new(ArrowRows {
                    block_document: pos && g.is_block_document(i),
                    output_record_presence: if pos {
                        g.record_result_view(a.output)
                    } else {
                        None
                    },
                    last: g
                        .last
                        .get(&a.latent)
                        .copied()
                        .filter(|_| result.iter().all(|x| matches!(x, Atom::Op(..)))),
                    replay: replay.map(|c| c.plan.clone()),
                    named_input: !arguments.is_empty()
                        && g.named_values.contains_key(&a.input)
                        && g.leaf(a.input),
                    arguments,
                    suffixes: g.project_suffixes(a.latent, &result),
                    repeated: env.repeated(g, a.latent, &result, replay.map(|c| c.arms.as_ref())),
                    result,
                    families: env.read_families(g, sites),
                    packets,
                }),
                Arc::new(self.read(a.output, pos)),
            )
        } else if let Some((head, item)) = g.variants.get(&i) {
            let mut payload = self.read(*item, pos);
            if pos && head.owner == Nominal::Reference {
                Boundary::close_reference_tuple(&mut payload);
            }
            if let Nominal::MultiEnum(owner) = head.owner
                && let Ty::Product(_, layout) = &mut payload
                && let Some(descriptions) = &g.enum_parameters
            {
                layout.enum_parameters =
                    descriptions.get(&kinds::Constructor::Enum(owner)).cloned();
            }
            Ty::Enum(head.clone(), Box::new(payload))
        } else if let Some(center) = g.list_center(i) {
            let upper = g.ports[center].upper;
            // A list input demands the arguments of its declared element
            // type. Exporting these as outputs would allow a call to
            // supply the right family with the wrong payload type.
            let input_variant = !pos
                && g.enum_sites.get(&center) == Some(&false)
                && g.variants.get(&center).is_some_and(|(head, _)| {
                    head.owner == Nominal::Symbols || head.list_input_payload()
                });
            // Each projected component is an independent input. A
            // pattern may test an optional field of a required row.
            // A declared record, on the other hand, fixes the complete
            // invariant row including its presence and width.
            let input_product = !pos
                && !env.appended.contains(&center)
                && g.required.contains_key(&center)
                && (!g.provided.contains(&center)
                    || g.declared_record_presence.contains_key(&center));
            // An inner list still has the polarity of the outer reader.
            let nested_input = !pos && !env.appended.contains(&center) && g.has_list(center);
            let mut item = self.read(center, !(input_variant || input_product || nested_input));
            if env.appended.contains(&center) {
                item = Ty::join(vec![Ty::Output(vec![center], Bound::NEVER), item]);
            }
            if g.ports[center].item_origin == ItemOrigin::Construction
                && let Ty::Product(_, layout) = &mut item
                && !g.required.contains_key(&layout.id)
                && layout
                    .sources
                    .iter()
                    .any(|src| matches!(src, defaults::Origin::Parameter(i) if *i == layout.id))
            {
                item = row_bounds(layout);
            }
            // Carry declared presence through either side of the list
            // boundary. A negative row also supplies fixed fields, including
            // top and scalar components inside tuples. A positive literal
            // can have a projected product without a corresponding row.
            if matches!(item, Ty::Product(..))
                && (!pos || g.declared_record_presence.contains_key(&center))
            {
                let mut work = vec![(center, &mut item)];
                while let Some((port, ty)) = work.pop() {
                    let p = &g.ports[port];
                    if !pos && p.top() {
                        *ty = Ty::Top;
                    } else if !pos
                        && p.annotated()
                        && p.lower != Bound::NEVER
                        && p.upper == Some(p.lower)
                    {
                        *ty = Ty::Output(Vec::new(), p.lower);
                    } else if let Ty::List(inner, child, ..) = ty {
                        // A list field can itself carry a declared row.
                        work.push((*inner, child));
                    } else if let Ty::Product(fields, layout) = ty {
                        layout.declaration = g.declared_record_presence.get(&port).cloned();
                        for (key, field) in fields {
                            if let Some(child) = g.products.get(&port).and_then(|row| row.get(key))
                            {
                                work.push((*child, field));
                            }
                        }
                    }
                }
            }
            if let Ty::Output(vars, lower) = &mut item {
                if upper == Some(*lower) {
                    vars.clear();
                } else if vars.is_empty() && *lower == Bound::default() {
                    // Even with no elements, [] has a fresh parameter
                    // at every use of the generalized function.
                    vars.push(center);
                }
            }
            // An array producer (including []) may reach a parameter
            // through a write. Only a downstream array demand can require
            // that head from the caller. Preserve the lower bound when
            // reopening an otherwise unconstrained input (§4b.1).
            let kind = if env.indexed.contains(&i) {
                // Retain only transfers visible in this signature. Two
                // receivers can share an element center without sharing
                // the head of the sequence containing that element.
                let mut sources = Vec::new();
                visit(
                    i,
                    |j| g.indexed_inputs.get(&j).map_or(&[], ProductLinks::as_slice),
                    |j| {
                        if i != j && env.indexed.contains(&j) {
                            sources.push(j);
                        }
                    },
                );
                ListHead::Indexed {
                    site: i,
                    sources: sources.into_boxed_slice(),
                }
            } else {
                let kind = match g.family(i) {
                    // In [[], xs], [] supplies an array lower bound to
                    // the literal's element. Reopening an indexed write
                    // must not turn the element into an array demand.
                    Container::Array
                        if (!pos || g.ports[i].literal_center())
                            && !g.ports[i].sequence.required() =>
                    {
                        Container::Literal
                    }
                    kind => kind,
                };
                let origin = if upper.is_some() || g.declared_record_presence.contains_key(&center)
                {
                    ItemOrigin::Declaration
                } else {
                    g.ports[center].item_origin
                };
                ListHead::Known(kind, origin)
            };
            Ty::List(center, Box::new(item), upper, kind)
        } else if let Some(fields) = g.products.get(&i) {
            let retain_field_view = pos
                && g.declared_record_presence.contains_key(&i)
                && Boundary::written_contains_sequences(g, i);
            if pos
                && !retain_field_view
                && let Some(source) = env.shared.record_source(g, i)
            {
                let ty = Ty::Output(vec![source], Bound::default());
                #[cfg(test)]
                env.reading.returned(env, g, i, pos, &ty);
                return ty;
            }
            Ty::Product(
                fields
                    .iter()
                    .filter(|(key, _)| pos || g.exposes(i, key))
                    .map(|(key, &item)| (key.clone(), self.read(item, pos)))
                    .collect(),
                Box::new(Layout {
                    id: i,
                    enum_parameters: None,
                    retain_field_view,
                    reads: if !pos && !g.optional.contains_key(&i) {
                        g.field_reads.get(&i).cloned()
                    } else {
                        None
                    },
                    input: !pos,
                    declaration: None,
                    open: g.open_records.contains(&i),
                    spread: g.spreads.get(&i).filter(|_| pos).map(|s| {
                        Box::new(product::Spread {
                            tail: self.read(s.tail, true),
                            fixed: s.fixed.clone(),
                        })
                    }),
                    sources: env
                        .origins
                        .get(&i)
                        .into_iter()
                        .flatten()
                        .map(|&j| {
                            if g.provided.contains(&j) || g.sealed_record_views.contains(&j) {
                                defaults::Origin::Literal(self.read(j, true))
                            } else {
                                defaults::Origin::Parameter(j)
                            }
                        })
                        .collect(),
                    optional: g.optional.get(&i).cloned().unwrap_or_default(),
                    auto: !pos && g.accepts_empty(i) == Some(true),
                }),
            )
        } else if pos {
            let (vars, lower) = self.scalar(i);
            if let Some(ids) = env.alternatives.get(&i) {
                let mut parts = Vec::with_capacity(ids.len() + 1);
                if !vars.is_empty() || lower != Bound::default() {
                    parts.push(Ty::Output(vars, lower));
                }
                parts.extend(ids.iter().map(|&id| self.read_member(ids, id)));
                Ty::join(parts)
            } else {
                Ty::Output(vars, lower)
            }
        } else {
            Ty::Input(g.named_values.get(&i).copied().unwrap_or(i), p.upper)
        };
        #[cfg(test)]
        env.reading.returned(env, g, i, pos, &ty);
        ty
    }
}
