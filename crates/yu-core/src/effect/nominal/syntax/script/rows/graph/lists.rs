//! §4.7, §6.5. Literal elements flow into a fresh center. Transferring
//! an existing list links centers in both directions. Only real value
//! edges identify centers, never the shared skeleton of a hidden field.
use super::*;

// An unannotated body whose every branch constructs [] has no
// element constraint to share with its callers. A *call* still
// produces a single weak value, including when aliases reuse it.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum ResultKind {
    #[default]
    Value,
    Empty,
    Pending,
    ReturnsEmpty,
}

impl Graph {
    pub fn empty_site(&mut self, id: Id, node: &Node) {
        if self.ports[id].result == ResultKind::Empty {
            self.column_sites.push((node.clone(), id));
        }
    }

    // §3c.6, §4.7, §6.5. Each reference has a single center, each use
    // of [] a fresh one. Preserve the solved column layouts before
    // discarding the graph, including local SCCs and loop back edges.
    pub fn take_column_plans(&mut self) -> Vec<(Node, RowShape)> {
        let mut plans = std::mem::take(&mut self.column_plans);
        let references = std::mem::take(&mut self.reference_centers);
        let uses = std::mem::take(&mut self.column_sites);
        for (site, center) in references.into_iter().chain(uses) {
            let mut budget = TREE_LIMIT;
            if let Some(&item) = self.lists.get(&center)
                && let Some(shape) = self.column_shape(item, 0, &mut budget)
                && shape != RowShape::Leaf
            {
                plans.push((site, shape));
            }
        }
        plans
    }

    fn column_shape(&self, id: Id, depth: usize, budget: &mut usize) -> Option<RowShape> {
        if depth > 128 || *budget == 0 {
            return None;
        }
        *budget -= 1;
        if let Some(&child) = self.lists.get(&id) {
            return Some(RowShape::List(Rc::new(self.column_shape(
                child,
                depth + 1,
                budget,
            )?)));
        }
        if let Some(fields) = self.products.get(&id) {
            if !product::tuple(fields) {
                return None;
            }
            let slots = fields
                .values()
                .map(|&child| self.column_shape(child, depth + 1, budget))
                .collect::<Option<Vec<_>>>()?;
            return Some(RowShape::Tuple(slots.into()));
        }
        if !self.leaf(id) {
            return None;
        }
        // As for the scheme projection, the evidence can be upstream
        // of the center (e.g. a write of a pair containing unit).
        let lower = self.receiver_bound(self.value_root(id));
        Some(
            if lower == Bound::UNIT || self.ports[id].upper == Some(Bound::UNIT) {
                RowShape::Unit
            } else {
                RowShape::Leaf
            },
        )
    }

    pub fn empty_literal(&mut self) -> Id {
        let center = self.port();
        let id = self.sequence(center, true, Container::Array);
        self.general_empty(id);
        id
    }

    pub fn general_empty(&mut self, id: Id) {
        self.ports[id].result = ResultKind::Empty;
    }

    // §4.7. Allocate one weak coordinate per unpinned invariant center.
    // A use of an alias reconnects to it through the captured constraints.
    pub fn share_list(&mut self, id: Id, groups: &mut weak::Groups) {
        if let Some(&center) = self.lists.get(&id)
            && self.ports[id].result != ResultKind::Empty
            && self.ports[center].upper.is_none()
            && !self.shared.values.values().any(|&i| i == center)
        {
            self.shared
                .values
                .insert((groups.shared_center(), center), center);
        }
    }

    pub fn bind_value(&mut self, id: Id) {
        if self.ports[id].result == ResultKind::Empty {
            self.ports[id].result = ResultKind::Value;
        }
    }

    pub fn pending_result(&mut self, result: Id) {
        self.ports[result].result = ResultKind::Pending;
    }

    pub fn body_result(&mut self, out: Id, result: Id) {
        if self.ports[result].result == ResultKind::Pending
            && self.ports[out].result == ResultKind::Empty
        {
            self.ports[result].result = ResultKind::ReturnsEmpty;
        }
        self.flow(out, result);
    }

    pub(super) fn call_result(&mut self, result: Id) -> Id {
        match self.ports[result].result {
            ResultKind::Pending => {
                // Direct calls may be read before the body. C-style
                // calls can be resolved after all bodies are available.
                let value = self.port();
                self.early_results.push((result, value));
                value
            }
            ResultKind::ReturnsEmpty => {
                let center = self.port();
                self.list(center, true)
            }
            _ => result,
        }
    }

    pub fn finish_results(&mut self, results: impl Iterator<Item = Id>) {
        // Resolve early calls only once every body in the SCC has
        // contributed, independent of declaration order.
        for result in results {
            if self.ports[result].result == ResultKind::Pending {
                self.ports[result].result = ResultKind::Value;
            }
        }
        for (result, value) in std::mem::take(&mut self.early_results) {
            let out = self.call_result(result);
            self.flow(out, value);
        }
    }

    // Neither for nor Index fixes a receiver's constructor. A resolved
    // element may supply a list witness for a subsequent demand.
    pub(super) fn resolve_elements(&mut self, shapes: &mut shape::Classes) -> Option<()> {
        while !self.elements.is_empty() && (!self.lists.is_empty() || !self.variants.is_empty()) {
            let mut equations = VecDeque::new();
            for (source, key, item) in std::mem::take(&mut self.elements) {
                if let Some(element) = shapes.list(source) {
                    if let Some(key) = key {
                        // The list's Index impl cannot discharge an unrelated role.
                        if key.declaration.is_some() {
                            self.elements.push((source, Some(key), item));
                            continue;
                        }
                        self.require(key.port, Bound::scalar(Base::Int));
                        #[cfg(test)]
                        self.reads.push((source, key.port, item));
                    }
                    self.sequence_consumers.insert(source);
                    equations.push_back((element, item));
                    // The skeleton only determines the shape. Attach
                    // the demand at this particular receiver, so width
                    // and value flow select its own actual center.
                    let center = *self.lists.entry(source).or_insert(item);
                    self.flow(center, item);
                } else if let Some(key) = key {
                    self.elements.push((source, Some(key), item));
                } else if let Some((head, child)) = shapes.variant(source)
                    && matches!(head.owner, Nominal::Struct { .. })
                {
                    equations.push_back((*child, item));
                    let actual = self
                        .variants
                        .entry(source)
                        .or_insert_with(|| (head.clone(), item))
                        .1;
                    self.flow(actual, item);
                } else {
                    self.elements.push((source, None, item));
                }
            }
            if equations.is_empty() {
                break;
            }
            shapes.close(equations, &self.spreads)?;
        }
        Some(())
    }

    // §6.2, Qualified.unique_exact. A missing implementation on a
    // closed receiver is an error even if the function is never used.
    // Only a concrete producer can close the demand, never an upper bound.
    pub(super) fn resolve_scalar_elements(&mut self) -> Option<bool> {
        // A later instantiation cannot replace an Index dictionary with
        // an unrelated structural field of the same name (§6.4).
        if self.elements.iter().any(|(source, key, _)| {
            key.is_some()
                && (self.products.contains_key(source) || self.ports[*source].arrow.is_some())
        }) {
            return Some(false);
        }
        if self.elements.is_empty() || !self.ports.iter().any(|p| p.lower != Bound::NEVER) {
            return Some(true);
        }
        let inputs = self.element_inputs();
        for (source, key, item) in std::mem::take(&mut self.elements) {
            let mut lower = Bound::default();
            let mut open = false;
            visit(
                source,
                |i| &self.ports[i].before,
                |i| {
                    lower = lower.join(self.ports[i].lower);
                    open |= self.ports[i].waiting(inputs.contains(&i));
                },
            );
            if key.is_some() {
                if !open && lower != Bound::NEVER && !lower.scalars.contains(Base::Str) {
                    return Some(false);
                }
                self.elements.push((source, key, item));
            } else if !open && lower == Bound::RANGE {
                if self.ports[item].arrow.is_some()
                    || self.products.contains_key(&item)
                    || self.lists.contains_key(&item)
                    || self.variants.contains_key(&item)
                {
                    return None;
                }
                self.ports[item].lower = self.ports[item].lower.join(Bound::scalar(Base::Int));
            } else if !open
                && lower != Bound::NEVER
                && !lower.range
                && !lower.scalars.contains(Base::Str)
            {
                // In this catalog the only scalar traversal is range.
                // Leave str to §3c.1's still unprojected string iterator.
                return Some(false);
            } else {
                self.elements.push((source, None, item));
            }
        }
        Some(true)
    }

    // §6.3. Select a concrete list dictionary only when the
    // operands independently agree on its invariant center.
    pub(super) fn resolve_list_equality(
        &mut self,
        receiver: Id,
        evidence: impl Fn(Id) -> (Bound, bool, bool),
    ) -> bool {
        let Some(sources) = self.product_bounds.get(&receiver) else {
            return false;
        };
        let mut found = None;
        for source in sources {
            let Some(&center) = self.lists.get(source) else {
                return false;
            };
            let (lower, live, structured) = evidence(center);
            if structured || !self.leaf(center) || (live && self.ports[center].upper != Some(lower))
            {
                return false;
            }
            if lower == Bound::NEVER {
                continue;
            }
            let Some(base) = lower.scalars.sole_atom() else {
                return false;
            };
            if lower != Bound::scalar(base)
                || (base != Base::Int && !self.list_eq.contains(&base))
                || found.is_some_and(|old| old != lower)
            {
                return false;
            }
            found = Some(lower);
        }
        let Some(element) = found else {
            return false;
        };
        // Other demands may share the carrier. Keep all its structural
        // bounds and constrain only the common element representation.
        for source in sources {
            #[cfg(test)]
            self.upper_uses.add(self.lists[source], element);
            let port = &mut self.ports[self.lists[source]];
            port.upper = Port::meet(port.upper, Some(element));
        }
        true
    }

    pub fn list(&mut self, center: Id, provided: bool) -> Id {
        let id = self.port();
        self.bind_list(id, center, provided);
        id
    }

    pub fn bind_list(&mut self, id: Id, center: Id, provided: bool) {
        self.containers.entry(id).or_insert(Container::List);
        self.lists.insert(id, center);
        self.list_sites.insert(id, provided);
    }

    pub fn pin_list(&mut self, id: Id, item: Bound, input: bool) {
        let center = self.literal(item);
        self.require(center, item);
        self.ports[center].list_pin = true;
        self.bind_list(id, center, input);
    }
}

#[derive(Default)]
pub(super) struct Centers {
    parent: HashMap<Id, Id>,
}

impl Centers {
    fn root(&mut self, mut i: Id) -> Id {
        while let Some(&p) = self.parent.get(&i) {
            if let Some(&next) = self.parent.get(&p) {
                self.parent.insert(i, next);
            }
            i = p;
        }
        i
    }

    pub(super) fn align(
        &mut self,
        g: &mut Graph,
        from: Id,
        to: Id,
        element: Id,
        expanded: &mut ExpandedPorts,
    ) -> Option<()> {
        let item = match (g.lists.get(&from), g.lists.get(&to)) {
            (Some(&a), Some(&b)) => {
                let (x, y) = (self.root(a), self.root(b));
                if x != y {
                    self.parent.insert(x.max(y), x.min(y));
                    // ListFlow.invariant. Upper bounds travel backwards
                    // through both endpoints, even after reopening.
                    let (forward, backward) =
                        super::super::super::arrays::Variance::directions(g.family(from).mode());
                    if forward {
                        g.flow(x, y);
                    }
                    if backward {
                        g.flow(y, x);
                    }
                }
                return Some(());
            }
            (Some(&a), None) | (None, Some(&a)) => a,
            (None, None) => {
                if expanded.len() >= TREE_LIMIT {
                    return None;
                }
                expanded.push(element);
                g.port()
            }
        };
        g.lists.insert(from, item);
        g.lists.insert(to, item);
        Some(())
    }

    pub(super) fn finish(mut self, g: &mut Graph) {
        if !self.parent.is_empty() {
            for item in g.lists.values_mut() {
                *item = self.root(*item);
            }
        }
    }
}
