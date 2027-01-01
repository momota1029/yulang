//! ScriptRowPermissions.Filtered.summary_exact. Probe only keys which
//! occur on a subtraction edge. A bypass, including an invocation of a
//! shallow continuation, restores that key in the join.
use super::*;
use crate::recursive::branch::handlers::visibility;

mod callbacks;
#[cfg(test)]
pub(super) mod observations;

#[derive(Clone, Copy)]
pub(super) struct Parameter {
    arrow: Stage,
    direct: bool,
    // Rows are append-only. Below a callback a newly materialized
    // domain aliases another formal, not a new protection boundary.
    declared: usize,
}

#[derive(Clone)]
pub(super) struct Exit {
    targets: Vec<Id>,
    outer: Vec<Id>,
}

// A seed often reaches several rows which see no other key. Keep its
// exact label once, even if another seed has the same key. A row that
// sees a second key acquires its own ordered sequence at that point.
#[derive(Clone)]
pub(super) enum Visible {
    Empty,
    One(Rc<Operation>),
    Several(Vec<Operation>),
}

impl Visible {
    pub(super) fn operations(&self) -> &[Operation] {
        match self {
            Self::Empty => &[],
            Self::One(op) => std::slice::from_ref(op),
            Self::Several(ops) => ops,
        }
    }

    fn append(&mut self, op: &Operation, seed: &mut Option<Rc<Operation>>) {
        match self {
            Self::Empty => {
                let first = seed.get_or_insert_with(|| Rc::new(op.clone()));
                *self = Self::One(first.clone());
            }
            Self::One(first) => *self = Self::Several(vec![(**first).clone(), op.clone()]),
            Self::Several(ops) => ops.push(op.clone()),
        }
    }
}

impl Graph {
    // CallbackState.Transfer. Only a path which forwards a function
    // value can put its code in a different parameter slot. Equal
    // permissions and equal effect rows alone imply no such path.
    pub(in super::super) fn callback_sources(&self, params: &LexicalPorts) -> Box<[CallbackRoute]> {
        #[cfg(test)]
        let mut trace = observations::formals::Routes::default();
        if params.len() < 3
            || !self.rows.has_transfers()
            || !params.values().any(|i| self.computations.contains_key(i))
        {
            #[cfg(test)]
            trace.finish(self, params, &[]);
            return Box::default();
        }
        let functions: HashMap<_, _> = params
            .iter()
            .filter_map(|(name, &i)| Some((self.arrow_at(i)?.latent, name)))
            .collect();
        if functions.len() < 2 {
            #[cfg(test)]
            trace.finish(self, params, &[]);
            return Box::default();
        }
        // Keep the immediate predecessors too. Jumping across a formal
        // parameter during dispatch would skip its protection boundary.
        let mut direct = HashMap::new();
        for &to in functions.keys() {
            if self.forwarding(to).is_none() {
                continue;
            }
            let mut inputs = Vec::new();
            visit(
                to,
                |i| {
                    if i != to && functions.contains_key(&i) {
                        &[]
                    } else {
                        self.forwarding(i).unwrap_or_default()
                    }
                },
                |i| {
                    #[cfg(test)]
                    trace.first(to, i);
                    if i != to && functions.contains_key(&i) {
                        inputs.push(i);
                    }
                },
            );
            if !inputs.is_empty() {
                direct.insert(to, inputs);
            }
        }
        let mut routes = Vec::with_capacity(direct.len());
        for (&to, edges) in &direct {
            let mut sources = Vec::new();
            visit(
                to,
                |i| direct.get(&i).map_or(&[], Vec::as_slice),
                |i| {
                    #[cfg(test)]
                    trace.second(to, i);
                    if i != to {
                        sources.push(functions[&i].to_owned());
                    }
                },
            );
            sources.sort_unstable();
            let mut adjacent: Vec<_> = edges.iter().map(|i| functions[i].to_owned()).collect();
            adjacent.sort_unstable();
            routes.push(CallbackRoute {
                name: functions[&to].to_owned(),
                direct: adjacent,
                sources,
            });
        }
        routes.sort_unstable_by(|a, b| a.name.cmp(&b.name));
        #[cfg(test)]
        trace.finish(self, params, &routes);
        routes.into()
    }

    pub(super) fn route_successors(&self) -> Vec<Successors> {
        // SmallVec::clone copies through an iterator even for an empty row.
        let mut edges = Vec::with_capacity(self.rows.len());
        edges.resize_with(self.rows.len(), Successors::new);
        for (to, inputs) in self.rows.iter().enumerate() {
            for &from in inputs {
                edges[from].push(to);
            }
        }
        edges
    }

    pub(super) fn propagate(&mut self) {
        if self.operations.is_empty()
            && self.grants.is_empty()
            && self.opened.is_empty()
            && self.families.is_none()
        {
            return;
        }
        self.next = self.route_successors();
        #[cfg(test)]
        observations::begin(self);
        for i in 0..self.members.len() {
            self.boundary(self.members[i]);
        }
        // An open default can link an input and a catch on opposite
        // sides of a cut only after substitution. Keep the enclosing
        // function's protection until the entire path reaches its exit.
        for i in 0..self.boundaries.len() {
            self.boundary(self.boundaries[i]);
        }
        if !self.parameters.is_empty() {
            let listeners: HashSet<_> = self
                .families
                .iter()
                .flat_map(|f| f.arms.iter().filter_map(|arm| arm.action))
                .collect();
            if !self.handled.is_empty() || !listeners.is_empty() {
                for i in 0..self.parameters.len() {
                    if let Parameter {
                        arrow: a,
                        direct: true,
                        ..
                    } = self.parameters[i]
                    {
                        self.parameter_boundary(a, &[], &listeners);
                    }
                }
                self.callback_boundaries(&listeners);
            }
        }
        let mut visible = if self.operations.is_empty() {
            Vec::new()
        } else {
            vec![Visible::Empty; self.rows.len()]
        };
        let mut work = Vec::new();
        // Only membership matters. The seed sequence and the traversal
        // stack, never this set, determine the first label at each row.
        let mut seen = visits::Visits::new(visible.len());
        #[cfg(test)]
        let mut order = Vec::new();
        let mut seeds = self.operations.iter().map(|(i, op)| (i, op));
        let mut converted = VecDeque::new();
        while let Some((start, op)) = seeds.next().or_else(|| converted.pop_front()) {
            let key = (op.parent, op.op);
            let mut first = seen.for_key(key);
            let mut label = None;
            work.push(*start);
            self.traverse(
                key,
                &mut work,
                |i| {
                    let fresh = first(i);
                    #[cfg(test)]
                    if fresh {
                        order.push((i, key));
                    }
                    fresh
                },
                |_| false,
                |i| {
                    // Each (row, key) is visited once, even on a conversion cycle.
                    if !self.conversions.is_empty()
                        && let Some(next) = self.conversions.get(&(i, key))
                    {
                        converted.push_back((&next.0, &next.1));
                    }
                    // Inline lambdas and recursive calls can receive an
                    // actual callback before a scheme exists. Probe the
                    // whole boundary, keeping the original source key.
                    if self.callback_rows.contains(&i)
                        && let Some(exit) = self.exits.get(&i)
                        && let Some(ops) = self.siblings.as_ref().and_then(|xs| xs.get(&op.parent))
                    {
                        for target in &exit.targets {
                            if !self.reaches(i, *target, key, |_| {})
                                && ops
                                    .iter()
                                    .any(|&k| self.reaches(i, *target, (op.parent, k), |_| {}))
                            {
                                converted.push_back((target, op));
                            }
                        }
                    }
                    visible[i].append(op, &mut label);
                    false
                },
            );
        }
        self.visible = visible;
        #[cfg(test)]
        observations::propagation(self, &order);
    }

    // Record the declared stages before substitution can turn a plain
    // result into a further arrow. In (id expose) cb the argument cb is
    // supplied to expose, after the boundary of id has already closed.
    pub(in super::super) fn instantiated(&mut self, root: impl Into<CallTarget>) {
        self.register_parameters(root.into(), false);
    }

    pub(in super::super) fn lambda_parameter(&mut self, root: Id) {
        self.register_parameters(root.into(), true);
    }

    fn register_parameters(&mut self, mut root: CallTarget, lambda: bool) {
        #[cfg(test)]
        let (start, n, mut visited) = (root, self.parameters.len(), Vec::new());
        while let Some(a) = root.arrow(self) {
            #[cfg(test)]
            visited.push(root);
            let known = self.ports[a.input].arrow.is_some();
            if (!lambda && known) || !self.computations.contains_key(&a.input) {
                self.parameters.edit().push(Parameter {
                    arrow: a,
                    direct: lambda || !known,
                    declared: self.rows.len(),
                });
            }
            if lambda {
                break;
            }
            root = a.output;
        }
        #[cfg(test)]
        observations::ports::registration(self, start, lambda, &visited, n);
    }

    fn value_arrows(&self, root: Id, mut emit: impl FnMut(Arrow)) {
        self.scan_arrows(root.into(), true, |a| emit(a.ordinary()));
    }

    fn result_rows(&self, root: CallTarget, mut emit: impl FnMut(Id)) {
        self.scan_arrows(root, true, |a| emit(a.latent));
    }

    // Products, lists and variants carry the protection of their
    // parameter. A returned arrow crosses the same boundary only
    // when called before the return. Never enter a future argument.
    fn scan_arrows(&self, root: CallTarget, follow_return: bool, mut emit: impl FnMut(Stage)) {
        #[cfg(test)]
        let (mut visited, mut actual) = (Vec::new(), Vec::new());
        // SpineProjection.recover. Private stages form a finite prefix
        // and the retained graph cannot reach back into that prefix.
        let mut result = root;
        while let CallTarget::Direct(i) = result {
            let a = self.direct.stages[i].1;
            #[cfg(test)]
            {
                visited.push(result.witness(self));
                actual.push(a.witness(self));
            }
            emit(a);
            if !follow_return {
                break;
            }
            result = a.output;
        }
        let mut work: ExpandedPorts = result.value().into_iter().collect();
        let mut seen = VisitMarks::default();
        while let Some(i) = work.pop() {
            if !seen.insert(i) {
                continue;
            }
            #[cfg(test)]
            visited.push(i);
            if let Some(a) = self.arrow_at(i) {
                #[cfg(test)]
                actual.push(a);
                emit(a.into());
                if follow_return {
                    work.push(a.output);
                }
            } else if let Some(fields) = self.products.get(&i) {
                work.extend(fields.values().copied());
            } else if let Some(child) = self.list_center(i) {
                work.push(child);
            } else if let Some((_, child)) = self.variants.get(&i) {
                work.push(*child);
            }
        }
        #[cfg(test)]
        observations::ports::arrows(self, root.witness(self), follow_return, &visited, &actual);
    }

    fn parameter_boundary(&mut self, a: Stage, outer: &[Id], listeners: &HashSet<Id>) {
        #[cfg(test)]
        observations::parameter(self, a, outer);
        if self.leaf(a.input) {
            return;
        }
        let mut inputs = Vec::new();
        self.value_arrows(a.input, |f| inputs.push(f.latent));
        if inputs.is_empty() {
            return;
        }
        let mut outputs = vec![a.latent];
        self.result_rows(a.output, |r| outputs.push(r));
        outputs.extend_from_slice(&self.pure_rows);
        for src in inputs {
            // Stop at the first exit. An identity (including a weak
            // alias of a handler) can even share its input and output
            // row. Such a path has no local catch to bypass.
            #[cfg(test)]
            let mut order = Vec::new();
            let mut exits = Vec::new();
            let mut observes = false;
            visit(
                src,
                |i| {
                    if outputs.contains(&i) {
                        &[]
                    } else {
                        &self.next[i]
                    }
                },
                |i| {
                    #[cfg(test)]
                    order.push(i);
                    if outputs.contains(&i) {
                        exits.push(i);
                    } else {
                        observes |= self.handled.contains_key(&i) || listeners.contains(&i);
                    }
                },
            );
            #[cfg(test)]
            observations::attempt(self, src, outer, &order, &exits, observes);
            if observes {
                self.exits.insert(
                    src,
                    Exit {
                        targets: exits,
                        outer: outer.to_vec(),
                    },
                );
            }
        }
    }

    // A function in the current SCC has no solved signature to open
    // yet. Find its unfiltered input-to-output dependencies, so that a
    // denied incoming occurrence can cross the body without becoming
    // visible to its handlers (Filtered.nested_forward).
    fn boundary(&mut self, root: Id) {
        let mut inputs = Vec::new();
        let mut outputs = Vec::new();
        #[cfg(test)]
        let mut visited = Vec::new();
        self.interface([root], |i, pos| {
            #[cfg(test)]
            visited.push((i, pos));
            if let Some(a) = self.arrow_at(i) {
                if pos {
                    outputs.push(a.latent);
                    if let Some(&action) = self.computations.get(&a.input) {
                        inputs.extend_from_slice(self.paths(&action));
                    }
                } else if !self.rows[a.latent].is_empty() {
                    inputs.push(a.latent);
                }
            }
        });

        // A pure callback demand also observes protected occurrences.
        outputs.extend_from_slice(&self.pure_rows);
        #[cfg(test)]
        observations::ports::interface(self, root, &visited, &inputs, &outputs);
        for src in inputs {
            #[cfg(test)]
            let mut order = Vec::new();
            let mut exits = Vec::new();
            visit(
                src,
                |i| &self.next[i],
                |i| {
                    #[cfg(test)]
                    order.push(i);
                    if outputs.contains(&i) {
                        exits.push(i);
                    }
                },
            );
            #[cfg(test)]
            observations::attempt(self, src, &[], &order, &exits, true);
            self.exits.insert(
                src,
                Exit {
                    targets: exits,
                    outer: Vec::new(),
                },
            );
        }
    }

    pub(super) fn protected_exits(&self, i: Id, key: Key) -> Option<&[Id]> {
        let exit = self.exits.get(&i)?;
        let allows = |g: &Grant| g.permission.allows(key.0);
        // A domain materialized by substitution is an alias. Its
        // concrete callee's contract is checked on the opened scheme.
        // A direct parameter with no contract is hidden by default.
        let inner = self.contract(i).map_or(!exit.outer.is_empty(), allows);
        visibility::bypass(inner, || {
            exit.outer
                .iter()
                .all(|&id| self.contract(id).is_some_and(allows))
        })
        .then_some(&exit.targets)
    }

    pub(super) fn walk(
        &self,
        from: Id,
        key: Key,
        seen: &mut HashSet<(Id, Key)>,
        hit: impl FnMut(Id) -> bool,
    ) -> bool {
        self.filtered(from, key, seen, |_| false, hit)
    }

    pub(super) fn filtered(
        &self,
        from: Id,
        key: Key,
        seen: &mut HashSet<(Id, Key)>,
        skip: impl Fn(Id) -> bool,
        hit: impl FnMut(Id) -> bool,
    ) -> bool {
        self.traverse(key, &mut vec![from], |i| seen.insert((i, key)), skip, hit)
    }

    // A fixed operation needs only a row stamp. For propagation with
    // conversions, callers instead mark the full (row, operation) pair.
    pub(super) fn traverse(
        &self,
        key: Key,
        work: &mut Vec<Id>,
        mut first: impl FnMut(Id) -> bool,
        skip: impl Fn(Id) -> bool,
        mut hit: impl FnMut(Id) -> bool,
    ) -> bool {
        while let Some(i) = work.pop() {
            if !first(i) || self.handled.get(&i).is_some_and(|xs| xs.contains(&key)) || skip(i) {
                continue;
            }
            if let Some(exits) = self.protected_exits(i, key) {
                work.extend_from_slice(exits);
                continue;
            }
            if hit(i) {
                work.clear();
                return true;
            }
            work.extend_from_slice(&self.next[i]);
        }
        false
    }

    fn reaches(&self, from: Id, to: Id, key: Key, mut observe: impl FnMut(Id)) -> bool {
        // The key is constant for a subtraction probe (no conversion).
        let mut seen = PortSet::default();
        self.traverse(
            key,
            &mut vec![from],
            |i| {
                let first = seen.insert(i);
                if first {
                    observe(i);
                }
                first
            },
            |_| false,
            |i| i == to,
        )
    }

    pub(super) fn returned(
        &self,
        from: Id,
        to: Id,
        plan: impl FnOnce() -> Option<Box<Plan>>,
        #[cfg(test)] evidence: &mut observations::scheme::Evidence,
    ) -> Atom {
        // The two paths can coexist. A forwarded path bypasses every
        // catch, so the upper bound absorbs the released path (§7.3).
        if from == to || self.forwarding(to).is_some() {
            let mut kept = false;
            visit(
                to,
                |i| self.forwarding(i).unwrap_or_default(),
                |i| {
                    #[cfg(test)]
                    evidence.order.push(i);
                    kept |= i == from;
                },
            );
            if kept {
                return Atom::Return(from, Transport::Forward, vec![], None);
            }
        }
        let mut removed = Vec::new();
        if let Some(grant) = self.contract(from) {
            removed.extend(
                self.handled
                    .values()
                    .flatten()
                    .copied()
                    .filter(|k| grant.permission.allows(k.0)),
            );
            removed.sort_unstable();
            removed.dedup();
            removed.retain(|&k| {
                #[cfg(test)]
                let mut order = Vec::new();
                let hit = self.reaches(from, to, k, |_i| {
                    #[cfg(test)]
                    order.push(_i);
                });
                #[cfg(test)]
                evidence.probes.push((k, order, hit));
                !hit
            });
        }
        Atom::Return(from, Transport::Call, removed, plan())
    }

    // Named permissions contribute evidence to T3 and method lookup,
    // never an obligation to emit the operation. A glob names no parent.
    pub fn known(&self, to: Id, catalog: &effects::Catalog) -> Vec<u64> {
        let mut parents: Vec<_> = self.visible(to).iter().map(|x| x.parent).collect();
        for (&from, grant) in &self.grants {
            if let Permission::Only(ids) = &grant.permission {
                for &p in ids {
                    if !parents.contains(&p)
                        && catalog
                            .keys(p)
                            .any(|key| self.reaches(from, to, key, |_| {}))
                    {
                        parents.push(p);
                    }
                }
            }
        }
        parents
    }
}

#[test]
fn direct_parameters_keep_each_later_result_and_the_escaping_arrow() {
    let mut g = Graph::default();
    let x = g.port();
    let y = g.port();
    let [first, second, returned, nested] = std::array::from_fn(|_| g.row());
    let callback = g.arrow(x, y, nested);
    let tail = g.arrow(x, y, returned);
    let last = g.direct_stage(Arrow {
        input: callback,
        output: tail,
        latent: second,
    });
    let head = g.direct_stage(Stage {
        input: x,
        output: last,
        latent: first,
    });
    g.instantiated(head);
    let actual: Vec<_> = g
        .parameters
        .iter()
        .map(|p| {
            let mut results = Vec::new();
            g.result_rows(p.arrow.output, |r| results.push(r));
            (p.arrow.latent, p.direct, results)
        })
        .collect();
    assert_eq!(
        actual,
        [
            (first, true, vec![second, returned]),
            (second, false, vec![returned]),
            (returned, true, vec![]),
        ]
    );
}

#[test]
fn propagation_preserves_the_first_label_across_filters_and_conversion_cycles() {
    let mut graph = Graph::default();
    let (source, converted, target) = (graph.row(), graph.row(), graph.row());
    let op = |i, name: &str| Operation {
        parent: 1,
        op: i,
        name: name.into(),
    };
    for i in 0..40 {
        graph.emit(op(i, "first"), source);
        graph.emit(op(i, "later"), source);
    }
    graph.convert(
        source,
        converted,
        std::iter::once((op(3, "three"), op(40, "converted"))),
    );
    graph.convert(
        converted,
        source,
        std::iter::once((op(40, "forty"), op(3, "cycle"))),
    );
    graph.residual(converted, vec![(1, 1), (1, 35)], target);
    graph.propagate();
    let mut expected: Vec<_> = (0..40)
        .filter(|i| !matches!(i, 1 | 3 | 35))
        .map(|i| op(i, "first"))
        .collect();
    expected.push(op(40, "converted"));
    assert_eq!(graph.visible(target), expected);
}
