//! Width is directional, even when ports have the same skeleton.
//! Requirements travel towards producers. A missing field travels
//! towards users and rules out a projection on any path from there.
use super::*;

mod spreads;

#[derive(Default)]
pub(super) struct Width {
    before: HashMap<Id, Vec<Id>>,
    after: HashMap<Id, Vec<Id>>,
    absent: Vec<(Id, Field)>,
}

impl Width {
    pub(super) fn new(g: &mut Graph) -> Self {
        for (&i, fields) in &g.products {
            if !g.provided.contains(&i) {
                g.required.insert(
                    i,
                    fields
                        .keys()
                        .filter(|k| !g.is_optional(i, k))
                        .cloned()
                        .collect(),
                );
            }
        }
        Self::default()
    }

    pub(super) fn align(
        &mut self,
        g: &mut Graph,
        from: Id,
        to: Id,
        shape: &Product<Id>,
        class: &mut Vec<Id>,
        original: usize,
    ) -> Option<()> {
        for id in [from, to] {
            if g.products.contains_key(&id) {
                continue;
            }
            if shape.len() > (original + TREE_LIMIT).saturating_sub(class.len()) {
                return None;
            }
            let items = shape
                .iter()
                .map(|(key, &child)| {
                    class.push(child);
                    (key.clone(), g.port())
                })
                .collect();
            g.products.insert(id, items);
        }
        self.before.entry(to).or_default().push(from);
        self.after.entry(from).or_default().push(to);
        // Products.linked. Do not send effects from a sibling or from
        // a field hidden by a wider record to this requirement.
        for (key, &b) in &g.products[&to] {
            if let Some(&a) = g.products[&from].get(key) {
                if a != b {
                    g.pending.push_back((a, b));
                    if g.field_writes.contains(&b) {
                        g.pending.push_back((b, a));
                    }
                }
            } else {
                self.absent.push((to, key.clone()));
            }
        }
        Some(())
    }

    pub(super) fn finish(mut self, g: &mut Graph) -> bool {
        if self.before.is_empty() && g.defaults.is_empty() {
            return true;
        }
        // An index projection requires the complete tuple. Its arity
        // may only become known through a recursive call. Keep it for
        // the projection probe; the final solve gets an ordinary demand
        // with the selected output connected by the dot resolver.
        for id in std::mem::take(&mut g.tuple_reads) {
            if let Some(items) = g.products.get(&id)
                && product::tuple(items)
            {
                g.required
                    .entry(id)
                    .or_default()
                    .extend(items.keys().cloned());
            }
        }
        // A pattern {} still requires a record, even without any keys.
        let mut records: Vec<_> = g.required.keys().copied().collect();
        while let Some(id) = records.pop() {
            for &p in self.before.get(&id).into_iter().flatten() {
                if let std::collections::hash_map::Entry::Vacant(slot) = g.required.entry(p) {
                    slot.insert(HashSet::new());
                    records.push(p);
                }
            }
        }
        let mut demands: Vec<_> = g
            .required
            .iter()
            .flat_map(|(&id, keys)| keys.iter().map(move |k| (id, k.clone())))
            .collect();
        while let Some((id, k)) = demands.pop() {
            if g.shadows(id, &k) {
                continue;
            }
            for &p in self.before.get(&id).into_iter().flatten() {
                if g.required.entry(p).or_default().insert(k.clone()) {
                    demands.push((p, k.clone()));
                }
            }
        }
        // A default checks a field if present. Propagate that check
        // without strengthening it to a requirement for presence.
        if !g.optional.is_empty() {
            let mut checks = Vec::new();
            for (&id, keys) in &g.optional {
                for key in keys {
                    if g.provided.contains(&id) {
                        self.absent.push((id, key.clone()));
                    } else {
                        checks.push((id, key.clone()));
                    }
                }
            }
            while let Some((id, key)) = checks.pop() {
                for &p in self.before.get(&id).into_iter().flatten() {
                    if (!g.provided.contains(&p) || g.inherits(p, &key))
                        && !g.requires(p, &key)
                        && g.optional.entry(p).or_default().insert(key.clone())
                    {
                        checks.push((p, key.clone()));
                    }
                }
            }
            for (id, keys) in &mut g.optional {
                if let Some(required) = g.required.get(id) {
                    keys.retain(|k| !required.contains(k));
                }
            }
        }
        // Products.guaranteed. An input only guarantees the fields of
        // its public contract, even if another branch provides more.
        let mut inputs = HashSet::new();
        g.interface(g.members.iter().copied(), |id, pos| {
            if !pos && let Some(fields) = g.products.get(&id) {
                if !g.defaults.is_empty() || !g.optional.is_empty() || !g.spreads.is_empty() {
                    inputs.insert(id);
                }
                self.absent.extend(
                    fields
                        .keys()
                        .filter(|k| !g.requires(id, k))
                        .map(|k| (id, k.clone())),
                );
            }
        });

        if !g.spreads.is_empty() {
            self.mark_open(g, &inputs);
        }
        // A forwarded optional field is still observable on the result.
        // A plain width projection only advertises guaranteed fields.
        let mut forwarded = Vec::new();
        for (&id, keys) in &g.optional {
            if inputs.contains(&id) || (g.provided.contains(&id) && !g.spreads.contains_key(&id)) {
                forwarded.extend(keys.iter().map(|key| (id, key.clone())));
            }
        }
        while let Some((id, k)) = forwarded.pop() {
            for &p in self.after.get(&id).into_iter().flatten() {
                if !g.requires(p, &k)
                    && g.products[&p].contains_key(&k)
                    && g.optional.entry(p).or_default().insert(k.clone())
                {
                    forwarded.push((p, k.clone()));
                }
            }
        }
        let mut seen = HashSet::new();
        while let Some((id, k)) = self.absent.pop() {
            if !seen.insert((id, k.clone())) {
                continue;
            }
            if g.requires(id, &k) {
                return false;
            }
            if !g.is_optional(id, &k)
                && let Some(fields) = g.products.get_mut(&id)
            {
                fields.remove(&k);
            }
            for &p in self.after.get(&id).into_iter().flatten() {
                if g.products[&p].contains_key(&k) {
                    self.absent.push((p, k.clone()));
                }
            }
        }
        for index in 0..g.defaults.len() {
            if let Some(keys) = &g.defaults[index].missing {
                g.defaults[index].missing = self.origins(g, &inputs, keys);
            }
        }
        // A spread is one producer. Its tail supplies individual
        // fields, not an independent alternative at a join.
        for id in g.spreads.keys() {
            self.before.remove(id);
        }
        g.product_inputs = self.before;
        true
    }

    // Defaults.compose. Walk back to the actual producers; an
    // intermediate record can be shared by several open callers.
    fn origins(
        &self,
        g: &Graph,
        inputs: &HashSet<Id>,
        keys: &[(Id, Field)],
    ) -> Option<Vec<(Id, Field)>> {
        let mut open = Vec::new();
        for (id, k) in keys {
            let mut seen = HashSet::new();
            let mut work = vec![*id];
            while let Some(i) = work.pop() {
                if !seen.insert(i) || g.requires(i, k) {
                    continue;
                }
                if g.provided.contains(&i) && !g.inherits(i, k) {
                    if !g.products[&i].contains_key(k) || g.is_optional(i, k) {
                        return None;
                    }
                    continue;
                }
                if inputs.contains(&i) {
                    open.push((i, k.clone()));
                } else if !self.before.contains_key(&i) {
                    return None;
                }
                if let Some(pred) = self.before.get(&i) {
                    work.extend_from_slice(pred);
                }
            }
        }
        open.sort_unstable();
        open.dedup();
        Some(open)
    }
}

impl Graph {
    // Called after the common-field check failed. A width join can
    // hide a field in one producer. A scalar | record union stores
    // the same evidence in a structured lower bound.
    pub(in super::super) fn possible_field(&self, id: Id, key: &Field) -> bool {
        let mut found = false;
        let mut inspect = |i| {
            visit(
                i,
                |v| self.product_inputs.get(&v).map_or(&[], Vec::as_slice),
                |v| {
                    found |= self
                        .products
                        .get(&v)
                        .is_some_and(|items| items.contains_key(key));
                },
            );
        };
        if self.products.contains_key(&id) {
            inspect(id);
        } else if !self.product_bounds.is_empty() {
            visit(
                id,
                |v| &self.ports[v].before,
                |v| {
                    for &alt in self.product_bounds.get(&v).into_iter().flatten() {
                        inspect(alt);
                    }
                },
            );
        }
        found
    }

    // ScriptRows.Omission.exact. Width has propagated record demands
    // from every target back to its argument, including through cycles.
    // A product skeleton alone is not evidence of a record demand.
    pub(in super::super) fn accepts_empty(&self, id: Id) -> Option<bool> {
        self.required
            .get(&id)
            .map(|keys| keys.is_empty() && !product::tuple(&self.products[&id]))
    }

    fn shadows(&self, id: Id, k: &Field) -> bool {
        self.spreads.get(&id).is_some_and(|s| s.fixed.contains(k))
    }

    fn inherits(&self, id: Id, k: &Field) -> bool {
        self.spreads.get(&id).is_some_and(|s| !s.fixed.contains(k))
    }

    // §4.7b. Relate product and arrow bounds even when the undirected shape
    // equations fail before align_products can visit their children.
    // Each new structured origin meets every outgoing edge, and a newly
    // decomposed edge meets every origin already known at its source.
    fn propagate_structured_demands(&self, after: &mut [Vec<Id>]) {
        let mut origins = vec![Vec::new(); after.len()];
        let mut work = Vec::new();
        for (i, p) in self.ports.iter().enumerate() {
            if p.arrow.is_some() {
                work.push((i, i));
            }
        }
        work.extend(self.provided.iter().map(|&i| (i, i)));
        work.extend(
            self.enum_sites
                .iter()
                .filter_map(|(&i, &provided)| provided.then_some((i, i))),
        );
        // No list can contribute a child edge without a list demand.
        // Seed only the actual producers, without probing every port.
        let has_list_demand = self.list_sites.values().any(|&provided| !provided);
        if has_list_demand {
            work.extend(
                self.list_sites
                    .iter()
                    .filter_map(|(&i, &provided)| provided.then_some((i, i))),
            );
        }
        let mut extra = HashSet::new();
        let mut decomposed = HashSet::new();
        while let Some((origin, i)) = work.pop() {
            // The first origin is already indexed by destination. Only
            // joins need a hash table, even along a cycle.
            if let Some(&first) = origins[i].first()
                && (first == origin || !extra.insert((origin, i)))
            {
                continue;
            }
            origins[i].push(origin);
            work.extend(after[i].iter().map(|&j| (origin, j)));
            if origin == i {
                continue;
            }
            let mut connect = |s: Id, t: Id| {
                if s != t && decomposed.insert((s, t)) {
                    after[s].push(t);
                    work.extend(origins[s].iter().map(|&from| (from, t)));
                }
            };
            if let (Some(lower), Some(upper)) = (self.ports[origin].arrow, self.ports[i].arrow) {
                connect(upper.input, lower.input);
                connect(lower.output, upper.output);
            }
            // A list value reaching a list requirement also supplies
            // the elements. A common shape alone is insufficient, e.g.
            // two branches of an unrelated union may differ in owner.
            if has_list_demand
                && self.list_sites.get(&i) == Some(&false)
                && self.list_sites.get(&origin) == Some(&true)
            {
                connect(self.lists[&origin], self.lists[&i]);
            }
            // A projected struct carries its ordered type arguments in a
            // product. Decompose only a directed use of the same head.
            if self.enum_sites.get(&i) == Some(&false)
                && let (Some((lower, args)), Some((upper, expected))) =
                    (self.variants.get(&origin), self.variants.get(&i))
                && matches!(lower.owner, Nominal::Projected(_))
                && lower.owner == upper.owner
            {
                connect(*args, *expected);
            }
            // A record constructor can hide an incompatible arrow result
            // several fields deep. A union alone supplies no field demand.
            if let (Some(fields), Some(required)) =
                (self.products.get(&origin), self.required.get(&i))
            {
                for key in required {
                    if let Some(&source) = fields.get(key) {
                        connect(source, self.products[&i][key]);
                    }
                }
            }
        }
    }

    // A mixed skeleton may just be a union beyond this projection.
    // Diagnose only a concrete producer flowing into an incompatible
    // demand. Direction matters, including inside arrow arguments.
    pub(super) fn product_conflict(
        &self,
        edges: impl IntoIterator<Item = (Id, Id)>,
    ) -> Option<ProductError> {
        // A call alone demands an arrow, even in a graph containing only scalars.
        if self.products.is_empty()
            && self.list_sites.is_empty()
            && self.enum_sites.is_empty()
            && !self.ports.iter().any(|p| p.needs_arrow)
        {
            return None;
        }
        let mut after = vec![vec![]; self.ports.len()];
        for (s, t) in edges {
            after[s].push(t);
        }
        self.propagate_structured_demands(&mut after);
        #[derive(Clone, Copy, Eq, PartialEq, Hash)]
        enum Shape {
            Scalar,
            List,
            Enum(Nominal),
            Record,
            Tuple(usize),
        }
        let shape = |i| {
            let items = &self.products[&i];
            if product::tuple(items) {
                Shape::Tuple(items.len())
            } else {
                Shape::Record
            }
        };
        // Retain the supplying port for diagnostics. Reachability is still
        // keyed only by shape and destination.
        let mut work: Vec<_> = self.provided.iter().map(|&i| (i, shape(i), i)).collect();
        work.extend(self.enum_sites.iter().filter_map(|(&i, &provided)| {
            provided.then_some((i, Shape::Enum(self.variants[&i].0.owner), i))
        }));
        // Only actual list producers supply evidence. Alignment also
        // materializes list ports on e.g. a mixed union's scalar arm.
        work.extend(
            self.list_sites
                .iter()
                .filter_map(|(&i, &provided)| provided.then_some((i, Shape::List, i))),
        );
        work.extend(
            self.ports
                .iter()
                .enumerate()
                .filter(|(_, p)| p.lower != Bound::default())
                .map(|(i, _)| (i, Shape::Scalar, i)),
        );
        // Multiple witnesses of one shape can reach a demand. Pick their
        // representative by port order, independently of hash iteration.
        work.sort_unstable_by_key(|&(_, _, origin)| origin);
        let mut conflict = None;
        let mut seen = HashSet::new();
        while let Some((i, actual, origin)) = work.pop() {
            if !seen.insert((i, actual)) {
                continue;
            }
            let p = &self.ports[i];
            if p.needs_arrow
                || (self.enum_sites.get(&i) == Some(&false)
                    && actual != Shape::Enum(self.variants[&i].0.owner))
                || (actual != Shape::List && self.list_sites.get(&i) == Some(&false))
                || (actual != Shape::Scalar && p.upper.is_some())
                || (self.required.contains_key(&i) && actual != shape(i))
            {
                // Only a directed tuple-to-tuple demand establishes arity.
                // A union of different shapes alone is not a contradiction.
                if let Shape::Tuple(got) = actual
                    && self.required.contains_key(&i)
                    && let Shape::Tuple(expected) = shape(i)
                    && got != expected
                {
                    return Some(ProductError::Arity);
                }
                let required = if p.needs_arrow {
                    Some("function".to_string())
                } else if self.enum_sites.get(&i) == Some(&false)
                    && actual != Shape::Enum(self.variants[&i].0.owner)
                {
                    Some(self.variants[&i].0.name.to_string())
                } else if actual != Shape::List && self.list_sites.get(&i) == Some(&false) {
                    Some("list".to_string())
                } else if actual != Shape::Scalar
                    && let Some(upper) = p.upper
                {
                    Some(upper.to_string())
                } else {
                    self.required.get(&i).map(|_| self.product_name(i))
                };
                let supplied = match actual {
                    Shape::Tuple(_) | Shape::Record => self.product_name(origin),
                    Shape::List => "list".to_owned(),
                    Shape::Enum(_) => self.variants[&origin].0.name.to_string(),
                    Shape::Scalar => self.ports[origin].lower.to_string(),
                };
                let detail = required.filter(|name| *name != supplied).map(|required| {
                    Box::new(ShapeMismatch {
                        actual: supplied,
                        required,
                        related: None,
                    })
                });
                conflict = Some(match (conflict, detail) {
                    (None, Some(pair)) => {
                        let callee = if p.needs_arrow && origin == i {
                            self.expressions.get(&origin).cloned()
                        } else {
                            None
                        };
                        ProductError::Shape(pair, callee)
                    }
                    (Some(ProductError::Shape(prev, _)), Some(pair)) if prev == pair => {
                        ProductError::Shape(prev, None)
                    }
                    _ => ProductError::Type,
                });
            }
            work.extend(after[i].iter().map(|&next| (next, actual, origin)));
        }
        conflict
    }

    fn product_name(&self, port: Id) -> String {
        let fields = &self.products[&port];
        if product::tuple(fields) {
            return format!("tuple({})", fields.len());
        }
        let keys = fields
            .keys()
            .filter_map(|field| match field {
                Field::Name(name) => Some(name.as_str()),
                Field::Index(_) => None,
            })
            .collect::<Vec<_>>();
        format!("record {{{}}}", keys.join(", "))
    }

    pub(super) fn requires(&self, id: Id, key: &Field) -> bool {
        self.required
            .get(&id)
            .is_some_and(|needs| needs.contains(key))
    }

    pub(in super::super) fn is_optional(&self, id: Id, key: &Field) -> bool {
        self.optional
            .get(&id)
            .is_some_and(|fields| fields.contains(key))
    }

    pub(super) fn exposes(&self, id: Id, key: &Field) -> bool {
        self.requires(id, key) || self.is_optional(id, key)
    }
}
