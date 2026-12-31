//! §3.1. Resolve a scalar receiver after application, Fold and
//! accumulator edges are present. A cycle cannot supply its own tag.
use super::*;
use crate::method::demand::{Bounds, Demand, Requirements};

mod inputs;
#[cfg(test)]
mod weak;

pub(super) enum OperatorShapes {
    Conflict,
    Rebuild,
    Closed(shape::Classes),
}

// Associated results must be introduced before their uses, including
// when delayed dot resolution discovered the producer last.
pub(super) fn ordered(mut roles: Vec<Requirement>) -> Option<Vec<Requirement>> {
    if roles.len() < 2 || !roles.iter().any(|d| d.output.is_some()) {
        return Some(roles);
    }
    let producer: HashMap<_, _> = roles
        .iter()
        .enumerate()
        .filter_map(|(i, d)| d.output.map(|(out, _)| (out, i)))
        .collect();
    let edges = roles
        .iter()
        .enumerate()
        .map(|(index, d)| {
            d.inputs
                .iter()
                .filter_map(|x| producer.get(x).copied())
                .filter(|&source| source != index)
                .collect()
        })
        .collect::<Vec<_>>();
    if edges.iter().all(Vec::is_empty) {
        return Some(roles);
    }
    let mut parts = partition(&edges, std::iter::empty());
    if parts.members.len() != roles.len() {
        return None;
    }
    for i in 0..roles.len() {
        while parts.index[i] != i {
            let j = parts.index[i];
            roles.swap(i, j);
            parts.index.swap(i, j);
        }
    }
    Some(roles)
}

impl Graph {
    // Before adding the infix edges, this probe would have no nominal
    // head to select and no constraint that could fail. Checking absence
    // of variants alone misses e.g. associated outputs and early errors.
    pub(in super::super) fn trivial_infix_probe(&self) -> bool {
        if self.has_structured_bounds()
            || !self.elements.is_empty()
            || !self.pending_calls.is_empty()
            || !self.comparisons.is_empty()
            || !self.defaults.is_empty()
            || !self.spreads.is_empty()
            || !self.indexed_writes.is_empty()
            || self.casts.is_some()
            || self.families.is_some()
            || !self.rigid.is_empty()
            || !self.local_rows.is_empty()
            || !self.pure_rows.is_empty()
            || !self.displays.is_empty()
            || !self.product_bounds.is_empty()
            || !self.containers.is_empty()
        {
            return false;
        }
        // Isolated arrows point strictly backwards. All pending edges
        // join leaves without a cap at the destination, so no upper
        // bound can travel. The real solve still checks every operation.
        self.ports.iter().enumerate().all(|(i, p)| {
            p.before.is_empty()
                && p.accepts_lower()
                && p.arrow.is_none_or(|a| {
                    a.input < i && a.output < i && p.upper.is_none() && p.lower == Bound::NEVER
                })
        }) && self.pending.iter().all(|&(s, t)| {
            self.ports[s].arrow.is_none()
                && self.ports[t].arrow.is_none()
                && self.ports[t].upper.is_none()
        })
    }

    // §6.3. Record a number only along paths consisting entirely of
    // numeric literals, exact annotations and primitive operations.
    // A lower bound alone could also receive a variable when calls
    // close, so the ordinary operator solver still owns every demand.
    pub(super) fn closed_arithmetic(&self, a: Id, b: Id, op: Arithmetic) -> Option<Base> {
        let operand = |i: Id| {
            let p = &self.ports[i];
            if !p.annotated {
                return p.closed_number;
            }
            let base = p.lower.scalars.sole_atom()?;
            (base.below(Base::Float) && p.lower == Bound::scalar(base)).then_some(base)
        };
        let lower = Bound::scalar(operand(a)?).join(Bound::scalar(operand(b)?));
        match op {
            Arithmetic::Eq => None,
            Arithmetic::Div => lower.join(Bound::scalar(Base::Rat)).scalars.sole_atom(),
            _ => lower.scalars.sole_atom(),
        }
    }

    // A literal can select the comparison domain immediately. A Fold
    // item (e.g. any xs) can supply the same evidence after shape closure.
    pub(in super::super) fn comparison(&mut self, a: Id, b: Id, kind: Comparison) -> Id {
        let lower = self.ports[a].lower.join(self.ports[b].lower);
        if (matches!(
            kind,
            Comparison::Order {
                methods: Some(_),
                ..
            }
        ) && self.ports[a].lower == Bound::NEVER)
            || self.comparison_bound(a, b, lower).is_none()
        {
            self.comparisons.push((a, b, kind));
        }
        self.literal(Bound::scalar(Base::Bool))
    }

    pub(in super::super) fn reopen_order(
        &mut self,
        a: Id,
        b: Id,
        site: Option<&Node>,
        methods: Option<Arc<[String]>>,
    ) {
        self.comparisons.push((
            a,
            b,
            Comparison::Order {
                site: site.cloned(),
                methods,
            },
        ));
    }

    fn comparison_bound(&mut self, a: Id, b: Id, lower: Bound) -> Option<()> {
        let numeric = Bound::scalar(Base::Float);
        let text = Bound::scalar(Base::Str);
        let domain = if lower != Bound::NEVER && lower.meet(numeric) == lower {
            numeric
        } else if lower.meet(text) == text {
            // Any text evidence requires both operands to be text. A mixed
            // lower bound must conflict here even in an unused declaration.
            text
        } else {
            return None;
        };
        self.require(a, domain);
        self.require(b, domain);
        Some(())
    }

    pub(in super::super) fn request(&mut self, carrier: Id, result: Id, op: Arithmetic) {
        if op == Arithmetic::Div {
            self.ports[result].dividing = true;
        }
        self.operators.push((carrier, result, op));
    }

    pub(in super::super) fn structure_bound(&mut self, receiver: Id, value: Id) {
        self.product_bounds.entry(receiver).or_default().push(value);
    }

    // Discover operand shapes without using the dictionary itself.
    // A product lower need not impose its shape on the other operand.
    // List append alone has an independent invariant-center equation.
    pub(super) fn split_operator_bounds(&mut self) -> Option<OperatorShapes> {
        if self.operators.is_empty()
            || (self.products.is_empty() && self.variants.is_empty() && self.lists.is_empty())
        {
            return Some(OperatorShapes::Rebuild);
        }
        // All edges in this pass refer to the existing dense ports.
        // Eq can later reconnect bounds, without creating new ports.
        let mut carriers = vec![None; self.ports.len()];
        for &(i, _, op) in &self.operators {
            carriers[i] = Some(op);
        }
        let mut mixed = PortSet::default();
        if !self.lists.is_empty() {
            for &(s, t) in &self.pending {
                if carriers[t].is_some()
                    && (self.ports[s].lower != Bound::NEVER || self.ports[t].lower != Bound::NEVER)
                {
                    mixed.insert(t);
                }
            }
            if self.products.is_empty()
                && self.variants.is_empty()
                && mixed.is_empty()
                && self.operators.iter().all(|d| d.2 == Arithmetic::Add)
            {
                return Some(OperatorShapes::Rebuild);
            }
        }
        // The probe and the final stream must respect the same
        // declared any boundaries, including nested option payloads.
        let mut shapes = self.initial_shapes();
        let edges = self
            .pending
            .iter()
            .copied()
            .filter(|(_, t)| carriers[*t].is_none());
        if shapes.close_stream(edges.clone(), &self.spreads).is_none() {
            // A directed witness between the remaining ports is already
            // definitive, even if the primitive has not been selected.
            shapes.compress();
            if self.sequence_join_conflict(&shapes) {
                return Some(OperatorShapes::Conflict);
            }
            // An append may be the only path from a supplied element
            // to an invalid field read. Follow the full pending stream.
            let demands = self.product_demands(None);
            if demands.conflict() {
                return Some(OperatorShapes::Conflict);
            }
            self.narrow_disjoint_inputs(demands)?;
            shapes = self.initial_shapes();
            let edges = self
                .pending
                .iter()
                .copied()
                .filter(|(_, t)| carriers[*t].is_none());
            shapes.close_stream(edges, &self.spreads)?;
        }
        let initial = self.pending.len();
        if self.operators.iter().any(|d| d.2 == Arithmetic::Eq) {
            if !self.equality_bounds(&mut shapes)? {
                return Some(OperatorShapes::Conflict);
            }
            self.select_equality(&shapes, &mut carriers);
        }
        let reconnected = self.pending.len() != initial;
        self.pending.retain(|&(s, t)| {
            if let Some(op) = carriers[t]
                && match shapes.head(s) {
                    shape::Shape::Product(_) | shape::Shape::Variant(_) => true,
                    shape::Shape::List(_) => op != Arithmetic::Add || mixed.contains(&t),
                    _ => false,
                }
            {
                self.product_bounds.entry(t).or_default().push(s);
                return false;
            }
            true
        });
        // Fixed any fields and spreads can relay child equations,
        // and Eq may reconnect bounds or change the filter.
        // In those cases close the final stream in its original order.
        if self.has_top
            || !self.spreads.is_empty()
            || reconnected
            || self
                .operators
                .iter()
                .any(|&(i, _, _)| carriers[i].is_none())
        {
            return Some(OperatorShapes::Rebuild);
        }
        // The final stream differs only by the retained carrier edges.
        // Here later consumers observe heads and class equality, never
        // which leaf happens to represent an equivalence class.
        let retained = self
            .pending
            .iter()
            .copied()
            .filter(|&(_, t)| carriers[t].is_some());
        Some(
            shapes
                .with_leaf_edges(retained)
                .map_or(OperatorShapes::Rebuild, OperatorShapes::Closed),
        )
    }

    pub(super) fn resolve_operators(&mut self, upper: &mut UpperDelta) -> Option<bool> {
        if self.operators.is_empty() && self.comparisons.is_empty() {
            return Some(true);
        }
        if !self.expand_equality() {
            return Some(false);
        }
        // Collect lower evidence once per component. Never add the
        // precision floor of division as evidence for its own receiver.
        let mut divisions = HashMap::new();
        for &(carrier, out, op) in &self.operators {
            if op == Arithmetic::Div {
                divisions.insert(out, carrier);
                self.ports[out].before.push(carrier);
            }
        }
        let scc = inputs::Inputs::new(self);
        for &out in divisions.keys() {
            self.ports[out].before.pop();
        }
        // Interface seeds see only the written structure. Only a
        // structured lower bound enables mark_interface to follow
        // value predecessors, so hide those lists just in that case.
        let mut hidden = self.rows.empty_buffer();
        if !self.product_bounds.is_empty() {
            hidden.extend(self.ports.iter_mut().map(|p| std::mem::take(&mut p.before)));
        }
        // One extra slot records seeds outside the operator inputs.
        let mut live = vec![false; scc.members.len() + 1];
        let shared = shared::Ports::new(self)
            .leaves
            .into_iter()
            .collect::<HashSet<_>>();
        let mut structured = vec![false; live.len()];
        // Lifting an already computed number adds an input port, but
        // does not introduce a variable shared by its consumers.
        self.mark_interface(
            self.members.iter().chain(&self.projections).copied(),
            |i, pos| {
                if !pos
                    && !self.ports[i].annotated
                    && self.ports[i].closed_number.is_none()
                    && !shared.contains(&i)
                {
                    live[scc.seed(i)] = true;
                }
            },
        );
        for (port, before) in self.ports.iter_mut().zip(hidden.drain(..)) {
            port.before = before;
        }
        drop(hidden);
        for &(_, _, item) in &self.elements {
            live[scc.seed(item)] = true;
        }
        for &target in self.product_bounds.keys() {
            structured[scc.seed(target)] = true;
        }
        let numeric = Bound::scalar(Base::Float);
        let mut bounds = vec![Bound::default(); scc.members.len()];
        for (i, members) in scc.members.iter().enumerate() {
            let mut lower = Bound::default();
            for &j in members {
                lower = lower.join(self.ports[j].lower);
                // The temporary dependency orders a division before
                // its consumers. Only a selected numeric dictionary
                // transfers a scalar lower to the associated output.
                if let Some(&carrier) = divisions.get(&j) {
                    let source = scc.index[carrier];
                    if source != i {
                        let input = bounds[source];
                        if !live[source]
                            && !structured[source]
                            && input != Bound::NEVER
                            && input.meet(numeric) == input
                        {
                            lower = lower.join(input).join(Bound::scalar(Base::Rat));
                        } else {
                            live[i] = true;
                        }
                    }
                }
                for &k in &self.ports[j].before {
                    let source = scc.index[k];
                    lower = lower.join(bounds[source]);
                    if !self.ports[j].annotated {
                        live[i] |= live[source];
                        structured[i] |= structured[source];
                    }
                }
            }
            bounds[i] = lower;
        }
        for (a, b, kind) in std::mem::take(&mut self.comparisons) {
            let left = bounds[scc.index[a]];
            let lower = left.join(bounds[scc.index[b]]);
            let structural = structured[scc.index[a]] || structured[scc.index[b]];
            // A visible method may determine a different result type.
            // The right operand alone cannot select the builtin until
            // the receiver rules out nominal dispatch.
            if let Comparison::Order {
                methods: Some(owners),
                ..
            } = &kind
                && left == Bound::NEVER
            {
                if self
                    .declared_owner(a)
                    .is_some_and(|name| owners.iter().any(|s| s == name))
                {
                    return None;
                }
                if self.leaf(a) {
                    if !self.leaf(b) || structural {
                        return None;
                    }
                    self.comparisons.push((a, b, kind));
                    continue;
                }
            }
            if self.leaf(a) && self.leaf(b) {
                if self.comparison_bound(a, b, lower).is_some() {
                    continue;
                }
                if structural {
                    return None;
                }
                // A selector probe can reach a fold callback before
                // either supplier is wired. Keep the order obligation
                // until the accumulator and item have their bounds.
                if lower == Bound::NEVER && matches!(kind, Comparison::Order { .. }) {
                    self.comparisons.push((a, b, kind));
                    continue;
                }
            }
            if let Comparison::Order { site, .. } = kind {
                self.order_error = site;
                return Some(false);
            }
            return None;
        }
        if !self.product_bounds.is_empty() || live.iter().any(|x| *x) {
            *upper = self.start_upper::<true>();
        }
        let text = Bound::scalar(Base::Str);
        for (receiver, out, op) in std::mem::take(&mut self.operators) {
            let lower = bounds[scc.index[receiver]];
            if !self.leaf(receiver) || !self.leaf(out) {
                return None;
            }
            // A wrapper may expose a fresh parameter (for example a
            // record containing the argument). It still feeds the same
            // weak receiver. Its bound must constrain that parameter
            // too. Missing and structured inputs remain unresolved.
            let open = live[scc.index[receiver]]
                && self.ports[receiver].upper != Some(lower)
                && !self.weak_operators.contains(&receiver);
            let composite = structured[scc.index[receiver]];
            // A scalar comparison retains the domain chosen by comparison_bound,
            // even when an application supplies its evidence late (e.g. any xs).
            let scalar_eq = op == Arithmetic::Eq
                && (lower.meet(numeric) == lower
                    || lower == text
                    || lower == Bound::scalar(Base::Bool));
            if (open && !scalar_eq) || composite || lower == Bound::default() {
                if composite
                    && (self.ports[receiver].upper.is_some()
                        || (self.members.is_empty() && self.projections.is_empty()))
                {
                    self.blame_reference_operator(receiver);
                    return Some(false);
                }
                #[cfg(test)]
                if !composite {
                    weak::record(self, receiver, op, lower, None);
                }
                self.request(receiver, out, op);
                continue;
            }
            let domain = if lower.meet(numeric) == lower {
                if op == Arithmetic::Div {
                    self.numeric_division(receiver, out);
                    self.ports[out].dividing = false;
                }
                numeric
            } else if matches!(op, Arithmetic::Add | Arithmetic::Eq) && lower == text {
                text
            } else if op == Arithmetic::Eq && lower == Bound::scalar(Base::Bool) {
                lower
            } else if !self.members.is_empty() || !self.projections.is_empty() {
                self.request(receiver, out, op);
                continue;
            } else {
                return Some(false);
            };
            // Both operand flows already reach the result. Its upper
            // bound propagates backwards through the same cycle.
            #[cfg(test)]
            weak::record(self, receiver, op, lower, Some(domain));
            self.require(out, domain);
            // Division adds an edge at out even if its cap was unchanged.
            upper.changed(self, out);
        }
        if self.operators.len() > 1 {
            // Only paths carrying a variable witness sharing. The
            // temporary edges into unresolved Div outputs don't change
            // this test, since those outputs are seeds themselves.
            for &(carrier, out, _) in &self.operators {
                live[scc.index[carrier]] = true;
                live[scc.index[out]] = true;
            }
            for (i, members) in scc.members.iter().enumerate() {
                live[i] |= members
                    .iter()
                    .any(|&j| self.ports[j].before.iter().any(|&k| live[scc.index[k]]));
            }
            self.group_operators(|i| live[scc.index[i]], upper);
        }
        Some(true)
    }

    // §6.3. Share a dictionary only through variables, never because
    // the same literal occurs twice. Equate the carriers and associated
    // results, leaving the original operands independently observable.
    fn group_operators(&mut self, live: impl Fn(Id) -> bool, upper: &mut UpperDelta) {
        // Joining two carriers can expose another shared input to a
        // downstream role. Every further round removes a demand.
        while self.operators.len() > 1 {
            let mut owners = HashMap::new();
            let mut work = Vec::new();
            let demands: Vec<_> = self
                .operators
                .iter()
                .map(|&(carrier, out, op)| {
                    let mut input = Bounds::at(2 * carrier as u64 + 1);
                    // Follow each edge at most once per role in this
                    // round. A shared upstream path is already covered
                    // by its first demand, even in a long chain of +.
                    work.push(carrier);
                    while let Some(i) = work.pop() {
                        if !live(i) {
                            continue;
                        }
                        let owner = owners.entry((op, i)).or_insert_with(|| {
                            work.extend_from_slice(&self.ports[i].before);
                            carrier
                        });
                        if *owner != carrier {
                            input.lower.push(2 * *owner as u64 + 1);
                        }
                    }
                    Demand {
                        role: op as u64,
                        inputs: vec![input],
                        outputs: (op == Arithmetic::Div)
                            .then(|| (0, Bounds::at(2 * out as u64)))
                            .into_iter()
                            .collect(),
                    }
                })
                .collect();
            let groups = Requirements::default().group(&demands);
            if groups.len() == demands.len() {
                return;
            }
            let old = std::mem::take(&mut self.operators);
            for group in groups {
                let (a, b, op) = old[group.origins[0]];
                for &n in &group.origins[1..] {
                    let (x, y, _) = old[n];
                    let locations = self.operator_sites.edit();
                    if let Some(sites) = locations.remove(&x) {
                        locations.entry(a).or_default().extend(sites);
                    }
                    self.ports[a].before.push(x);
                    self.ports[x].before.push(a);
                    upper.changed(self, a);
                    upper.changed(self, x);
                    if op == Arithmetic::Div {
                        self.ports[b].before.push(y);
                        self.ports[y].before.push(b);
                        upper.changed(self, b);
                        upper.changed(self, y);
                    }
                }
                self.request(a, b, op);
            }
        }
    }
}

#[test]
fn operator_edges_can_use_and_release_a_discarded_row_buffer() {
    let mut g = Graph::default();
    let a = g.row();
    let b = g.row();
    g.include(a, b);
    let carrier = g.literal(Bound::scalar(Base::Int));
    let out = g.port();
    g.request(carrier, out, Arithmetic::Div);
    let mut snapshot = g.snapshot();
    snapshot.rows.reserve(8);
    let storage = snapshot.rows.as_ptr();
    drop(snapshot);
    assert_eq!(g.resolve_operators(&mut UpperDelta::default()), Some(true));
    // Only the permanent numeric edge remains. The temporary edge was
    // removed, and neither edge was written to a live effect row.
    assert_eq!(g.ports[out].before.as_slice(), [carrier]);
    assert!(g.rows[a].is_empty());
    assert_eq!(g.rows[b].as_slice(), [a]);
    let next = g.snapshot();
    assert_eq!(next.rows.as_ptr(), storage);
    assert_eq!(next.rows.len(), 2);
    assert!(next.rows[a].is_empty());
    assert_eq!(next.rows[b].as_slice(), [a]);
}
