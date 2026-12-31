//! Resolve captures by their binding ports. An operation payload
//! can shadow a parameter of the handler, including at a nested field.
use super::*;

#[derive(Clone, Default)]
pub(super) struct Closures {
    scopes: Vec<Scope>,
    bodies: HashMap<Id, (Node, Scope)>,
}

#[derive(Clone)]
struct Scope {
    first: Id,
    captures: HashMap<String, Id>,
}

// Only declarations with their structural paths cross the lift.
// No solver port, grant or lower bound belongs to both graphs.
pub(in super::super) enum CaptureOwner {
    Direct { head: Head, written_layout: bool },
    Reference,
    Sequence(Container, Box<Self>),
    Fields(Product<Option<Self>>),
}

impl Graph {
    // A lifted input retains the outer value's known shape and bounds.
    // Local indexing and comparisons need that evidence before the
    // scheme can be opened against the original capture. Leave open
    // centers fresh here: the application reconnects them invariantly.
    pub(in super::super) fn capture_input(
        &mut self,
        outer: &Graph,
        mut value: Id,
        mut input: Id,
    ) -> Option<(Id, CaptureOwner)> {
        self.capture_callback(outer, value, input);
        while outer.list_sites.get(&value) == Some(&true) {
            let kind = outer.family(value);
            if kind.numeric() {
                break;
            }
            value = outer.lists[&value];
            input = self.capture_sequence(input, kind);
        }
        let p = &outer.ports[value];
        if p.annotated || p.list_pin {
            self.annotate(input, p.lower);
        } else if let Some(b) = p.closed_number {
            self.supply(input, Bound::scalar(b));
            self.ports[input].closed_number = Some(b);
        } else if p.lower != Bound::NEVER {
            // A producer alone contributes a lower bound, never a cap.
            self.supply(input, p.lower);
        }
        Some((input, outer.capture_owner(value)?))
    }

    pub(in super::super) fn has_structures(&self) -> bool {
        self.variants
            .values()
            .any(|(head, _)| matches!(head.owner, Nominal::Projected(_)))
    }

    // Import only the declaration. Its value and row slots need
    // fresh ports in the lifted graph. Higher-kinded occurrences
    // can have extra slots, outside the ordinary parameter product.
    fn captured_structure(&self, value: Id) -> Option<&Head> {
        let (head, params) = self.variants.get(&value)?;
        let layout = head.layout.as_ref()?;
        // RoleAtUse.declared_fields. A reopened result can already
        // name its structure while the parameter product still comes
        // through a pending edge. A nullary declaration needs no slots.
        let complete = self
            .products
            .get(params)
            .map_or(layout.arity == 0, |slots| slots.len() == layout.arity);
        (matches!(head.owner, Nominal::Projected(_)) && complete).then_some(head)
    }

    pub(in super::super) fn capture_owner(&self, value: Id) -> Option<CaptureOwner> {
        if self.variants.is_empty() {
            return None;
        }
        let mut left = TREE_LIMIT;
        self.owner_path(value, &mut left, 0)
    }

    fn owner_path(&self, value: Id, left: &mut usize, depth: usize) -> Option<CaptureOwner> {
        if depth > 128 || *left == 0 {
            return None;
        }
        *left -= 1;
        // The reference constructor has no ordinary structure Layout.
        // Its exact nominal identity nevertheless survives a lexical lift.
        if self.is_reference(value) {
            return Some(CaptureOwner::Reference);
        }
        if let Some(head) = self.captured_structure(value) {
            return Some(CaptureOwner::Direct {
                head: head.clone(),
                written_layout: self.written_structure_inputs.contains_key(&value)
                    || self.captured_structure_inputs.contains(&value),
            });
        }
        if let Some(&item) = self.lists.get(&value) {
            let kind = self.family(value);
            if !kind.numeric() {
                let path = self.owner_path(item, left, depth + 1)?;
                return Some(CaptureOwner::Sequence(kind, Box::new(path)));
            }
        }
        let fields = self.products.get(&value)?;
        if fields.is_empty() || fields.len() > *left || !self.known_record_sources(value) {
            return None;
        }
        let mut items = Product::new();
        let mut found = false;
        for (key, &child) in fields {
            if *left == 0 {
                return None;
            }
            if self.is_optional(value, key) {
                continue;
            }
            let shape = self.owner_path(child, left, depth + 1);
            found |= shape.is_some();
            // Other projections of the same capture still need their
            // slots, even when only one path leads to a declaration.
            items.insert(key.clone(), shape);
        }
        found.then_some(CaptureOwner::Fields(items))
    }

    pub(in super::super) fn capture_sequence(&mut self, input: Id, kind: Container) -> Id {
        let center = self.port();
        self.bind_list(input, center, true);
        self.containers.insert(input, kind);
        center
    }

    pub(in super::super) fn begin_lambda(&mut self) -> bool {
        if self.computations.is_empty() && self.rigid.is_empty() {
            return false;
        }
        self.closures.scopes.push(Scope {
            first: self.ports.len(),
            captures: HashMap::new(),
        });
        true
    }

    pub(in super::super) fn mention(&mut self, name: &str, port: Id) {
        for scope in self.closures.scopes.iter_mut().rev() {
            if port >= scope.first {
                break;
            }
            if !scope.captures.contains_key(name) {
                scope.captures.insert(name.to_owned(), port);
            }
        }
    }

    pub(in super::super) fn end_lambda(&mut self, output: Id, node: &Node) {
        let scope = self.closures.scopes.pop().unwrap();
        let latent = self.ports[output].arrow.unwrap().latent;
        self.closures.bodies.insert(latent, (node.clone(), scope));
    }

    pub(super) fn captured_ports(&self, latent: Id, work: &mut Vec<Id>) {
        if self.closures.bodies.is_empty() {
            return;
        }
        visit(
            latent,
            |id| self.forwarding(id).unwrap_or_default(),
            |id| {
                if let Some((_, scope)) = self.closures.bodies.get(&id) {
                    work.extend(scope.captures.values().copied());
                }
            },
        );
    }

    // Keep the exact lexical binding, not an initializer spelling or a
    // type guessed from a later read. Only solved scalar leaves qualify.
    pub(in super::super) fn scalar_bindings(&self, body: &Node) -> Box<[rowan::TextRange]> {
        let mut found = Vec::new();
        let body = body.text_range();
        for &(range, id) in self.simple_value_bindings.as_deref().unwrap_or_default() {
            if body.contains_range(range) && self.leaf(id) && !self.computations.contains_key(&id) {
                let bound = self.receiver_bound(self.value_root(id));
                if !bound.unit && !bound.range && bound != Bound::NEVER {
                    found.push(range - body.start());
                }
            }
        }
        found.sort_unstable_by_key(|range| (range.start(), range.end()));
        found.dedup();
        found.into()
    }

    // Follow only value forwarding. An occurrence of an effect in
    // another row does not imply that it receives the closure.
    pub(in super::super) fn fresh_callbacks(
        &self,
        params: &HashMap<String, Id>,
        body: &Node,
    ) -> Box<[FreshCallback]> {
        if self.closures.bodies.is_empty()
            || self.forwarded.is_empty()
            || !params.values().any(|i| self.computations.contains_key(i))
        {
            return Box::default();
        }
        let inputs: HashMap<_, _> = params
            .iter()
            .filter_map(|(name, &i)| Some((self.ports[i].arrow?.latent, name)))
            .collect();
        let mut found = Vec::new();
        for (&to, &name) in &inputs {
            visit(
                to,
                |i| {
                    if i != to && inputs.contains_key(&i) {
                        &[]
                    } else {
                        self.forwarding(i).unwrap_or_default()
                    }
                },
                |i| {
                    let Some((node, scope)) = self.closures.bodies.get(&i) else {
                        return;
                    };
                    if body.text_range().contains_range(node.text_range())
                        && let Some(captures) = self.capture_plan(scope, params)
                    {
                        found.push(FreshCallback {
                            name: name.clone(),
                            start: node.text_range().start().into(),
                            local_binding: None,
                            captures,
                        });
                    }
                },
            );
        }
        found.sort_unstable_by(|a, b| (&a.name, a.start).cmp(&(&b.name, b.start)));
        found.into()
    }
    fn capture_plan(
        &self,
        scope: &Scope,
        params: &HashMap<String, Id>,
    ) -> Option<Vec<(String, Capture)>> {
        let mut budget = TREE_LIMIT;
        let mut fields = Vec::with_capacity(scope.captures.len());
        for (name, &id) in &scope.captures {
            if self.computations.contains_key(&id) {
                return None;
            }
            let capture = if params.get(name) == Some(&id) {
                Capture::Parameter
            } else {
                self.capture_shape(id, &mut budget, 0)?
            };
            fields.push((name.clone(), capture));
        }
        fields.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        Some(fields)
    }

    // Bound expansion of shared product graphs as in scheme projection.
    // A local resumption or other function needs its own dispatch table.
    fn capture_shape(&self, id: Id, budget: &mut usize, depth: usize) -> Option<Capture> {
        if depth > 128 || *budget == 0 {
            return None;
        }
        *budget -= 1;
        if let Some(fields) = self.products.get(&id) {
            if product::tuple(fields) {
                let fields = fields
                    .values()
                    .map(|&v| self.capture_shape(v, budget, depth + 1))
                    .collect::<Option<_>>()?;
                return Some(Capture::Tuple(fields));
            }
            let mut record = Vec::new();
            for (k, &v) in fields {
                let Field::Name(name) = k else { return None };
                let mut field = self.capture_shape(v, budget, depth + 1)?;
                if self.is_optional(id, k) {
                    field = Capture::Optional(Box::new(field));
                }
                record.push((name.clone(), field));
            }
            return Some(Capture::Record(record));
        }
        if self.lists.contains_key(&id) {
            return Some(Capture::Value);
        }
        let bound = self.ports[id].lower;
        if !self.leaf(id) || bound.range {
            return None;
        }
        match bound {
            Bound::UNIT => Some(Capture::Unit),
            b if b.unit => None,
            _ => Some(Capture::Value),
        }
    }
}
