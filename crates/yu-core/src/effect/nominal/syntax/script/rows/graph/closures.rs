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

impl Graph {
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
            |id| self.forwarded.get(&id).map_or(&[], Vec::as_slice),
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
                        self.forwarded.get(&i).map_or(&[], Vec::as_slice)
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
