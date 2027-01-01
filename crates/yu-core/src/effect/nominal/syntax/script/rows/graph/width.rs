//! Width is directional, even when ports have the same skeleton.
//! Requirements travel towards producers. A missing field travels
//! towards users and rules out a projection on any path from there.
use super::*;

mod cut;
#[cfg(test)]
pub(super) mod disjoint;
pub(super) use cut::Expansion;
mod options;
mod reads;
mod required;
mod spreads;

pub(super) use required::Required;

pub(super) enum Demands {
    Conflict,
    Unknown,
    Fixed {
        after: Vec<Vec<Id>>,
        fields: PortSet,
    },
}

impl Demands {
    pub(super) fn conflict(&self) -> bool {
        matches!(self, Self::Conflict)
    }
}

#[derive(Default)]
pub(super) struct Width {
    before: PortMap<ProductLinks>,
    after: PortMap<ProductLinks>,
    absent: Vec<(Id, Field)>,
}

fn insert_required(g: &mut Graph, id: Id, key: &Field, keys: &Required) -> bool {
    let required = g.required.get_mut(&id).unwrap();
    if keys.singleton() && required.is_empty() {
        *required = keys.clone();
        true
    } else {
        required.insert(key.clone())
    }
}

impl Width {
    pub(super) fn new(g: &mut Graph) -> Self {
        // Every non-producer gets an entry, even for an empty pattern.
        let seeds = g.products.len().saturating_sub(g.provided.len());
        g.required.reserve(seeds.saturating_sub(g.required.len()));
        for (&i, fields) in &g.products {
            if !g.provided.contains(&i) && !g.ports[i].top_skeleton() {
                g.required
                    .insert(i, Required::new(fields, g.optional.get(&i)));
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
        expanded: &mut Expansion,
    ) -> Option<()> {
        for id in [from, to] {
            if g.has_product(id) {
                continue;
            }
            if shape.len() > TREE_LIMIT.saturating_sub(expanded.charged()) {
                return None;
            }
            if expanded.reuse(g, id, shape) {
                continue;
            }
            // The skeleton is already ordered. Preserve its tree and
            // remap only the children, in the same order as expanded.
            let mut items = shape.clone();
            for child in items.values_mut() {
                expanded.ports.push(*child);
                *child = g.port();
            }
            g.product(id, items, false);
        }
        self.before.entry(to).or_default().push(from);
        // Forward field checks only visit targets containing the key.
        // Spreads also propagate openness, even through an empty layout.
        let target = &g.products[&to];
        if target.is_empty() && g.spreads.is_empty() {
            return Some(());
        }
        self.after.entry(from).or_default().push(to);
        // Products.linked. Do not send effects from a sibling or from
        // a field hidden by a wider record to this requirement.
        let supplied = &g.products[&from];
        if supplied.shares_table(target) {
            return Some(());
        }
        // Materialized children usually have the same ordered layout.
        // Consume matching positions without a tree search. A width
        // difference still requires matching by key, not by position.
        let mut positions = supplied.iter();
        for (key, &b) in target {
            let source = positions
                .next()
                .filter(|(name, _)| *name == key)
                .map(|(_, port)| port)
                .or_else(|| supplied.get(key));
            if let Some(&a) = source {
                if a != b {
                    // Like Graph::flow, T ≤ any needs no shape equation.
                    if !g.ports[b].top() {
                        g.pending.push_back((a, b));
                    }
                    if g.field_writes.contains(&b) && !g.ports[a].top() {
                        g.pending.push_back((b, a));
                    }
                }
            } else {
                self.absent.push((to, key.clone()));
            }
        }
        Some(())
    }

    // §4b.1. A list demand (including append) fixes one invariant
    // element center. A tuple producer reaching it fixes its arity even
    // without an index read. Do not turn a sibling's shape into a demand.
    // Propagate all witnesses in one pass over product value edges.
    fn require_tuple_elements(&self, g: &mut Graph) {
        // Only a path from a provided tuple can add a read. In its
        // absence even nested list demands have no witness to meet.
        if g.provided.is_empty() {
            return;
        }
        let tuple = |id: Id| {
            g.products
                .get(&id)
                .is_some_and(|fields| product::tuple(fields))
        };
        // An invariant element can itself be a list or contain further
        // products. Follow element and tuple edges before width erasure.
        let mut centers = PortSet::default();
        let mut seen = PortSet::default();
        let mut todo: Vec<_> = g
            .list_sites
            .iter()
            .filter_map(|(&list, &provided)| {
                (!provided && !g.ports[list].explicit_item_reads_only()).then_some(list)
            })
            .collect();
        while let Some(id) = todo.pop() {
            if !seen.insert(id) {
                continue;
            }
            if let Some(item) = g.list_center(id) {
                todo.push(item);
            } else if tuple(id) {
                centers.insert(id);
                todo.extend(g.products[&id].values().copied());
            }
        }
        if centers.is_empty() {
            return;
        }
        seen.clear();
        todo.extend(g.provided.iter().copied().filter(|&id| tuple(id)));
        while let Some(id) = todo.pop() {
            if !seen.insert(id) {
                continue;
            }
            if centers.remove(&id) {
                g.tuple_reads.push(id);
                if centers.is_empty() {
                    break;
                }
            }
            if let Some(items) = self.after.get(&id) {
                todo.extend_from_slice(items);
            }
        }
    }

    // §3c.6. Keep fields that an unannotated mutable sequence can
    // store on some rows but not all rows. A declared view already
    // fixes its keys. Tuple positions can never be absent.
    fn mutable_fields(&self, g: &Graph) -> PortSet {
        let mut records = PortSet::default();
        if self.absent.is_empty() || g.reference_centers.is_empty() {
            return records;
        }
        let mut pending: Vec<_> = g
            .reference_centers
            .iter()
            .filter(|site| site.node.kind() == K::IdentifierPattern)
            .filter_map(|site| g.list_center(site.input))
            .collect();
        let mut seen = PortSet::default();
        while let Some(i) = pending.pop() {
            if !seen.insert(i)
                || g.declared_record_presence.contains_key(&i)
                || g.sealed_record_views.contains(&i)
                || g.ports[i].top()
            {
                continue;
            }
            if let Some(child) = g.list_center(i) {
                pending.push(child);
            } else if let Some((head, child)) = g.variants.get(&i) {
                if g.option_head(head) {
                    pending.push(*child);
                }
            } else if let Some(fields) = g.products.get(&i) {
                if !product::tuple(fields) && !g.provided.contains(&i) {
                    records.insert(i);
                }
                pending.extend(fields.values().copied());
            }
        }
        records
    }

    // SharedRequirements. The first incoming row supplies a whole
    // snapshot. Even {} requires a record. Edges between distinct
    // snapshots, and those with shadowing, still owe individual keys.
    fn relay_requirements(&self, g: &mut Graph) -> Vec<Id> {
        use std::collections::hash_map::Entry;
        let mut ports: Vec<_> = g.required.keys().copied().collect();
        let mut deferred = Vec::new();
        while let Some(id) = ports.pop() {
            let Some(preds) = self.before.get(&id) else {
                continue;
            };
            let mut keys = g.required[&id].clone();
            let mut indexed = false;
            let masked = g.spreads.get(&id).is_some_and(|s| !s.fixed.is_empty());
            for &p in preds {
                match g.required.entry(p) {
                    Entry::Vacant(entry) => {
                        ports.push(p);
                        if !masked {
                            indexed |= keys.index_for_relay();
                            entry.insert(keys.clone());
                            continue;
                        }
                        entry.insert(Required::default());
                    }
                    Entry::Occupied(entry) if keys.shared_with(entry.get()) => continue,
                    Entry::Occupied(_) => (),
                }
                if !keys.is_empty() {
                    deferred.push((id, p));
                }
            }
            if indexed {
                // The seed and all its descendants share one index.
                // The original layout remains available in g.products.
                g.required.insert(id, keys);
            }
        }

        // Every newly added key is forwarded along *all* predecessor
        // edges. Thus no update can be lost behind a shared prefix, even
        // if the edge back to that prefix was already processed.
        for (source, target) in deferred {
            let keys = g.required[&source].clone();
            for key in keys.iter() {
                if g.shadows(source, key) {
                    continue;
                }
                if !insert_required(g, target, key, &keys) {
                    continue;
                }
                ports.push(target);
                while let Some(id) = ports.pop() {
                    if !g.shadows(id, key) {
                        for &p in self.before.get(&id).into_iter().flatten() {
                            if insert_required(g, p, key, &keys) {
                                ports.push(p);
                            }
                        }
                    }
                }
            }
        }
        ports
    }

    pub(super) fn finish(mut self, g: &mut Graph) -> bool {
        // A projected demand used to contribute an edge to before.
        // Even when it was the only product edge, retain its full width.
        if self.before.is_empty() && g.defaults.is_empty() && !g.has_projected_demands() {
            return true;
        }
        self.require_tuple_elements(g);
        // An index projection requires the complete tuple. Its arity
        // may only become known through a recursive call. Keep it for
        // the projection probe and for terminal projections which have
        // already connected the selected outputs.
        // Requirements are sets. The width and keys at this point are
        // fixed for the wave. Install each receiver's keys on first use.
        let reads = std::mem::take(&mut g.tuple_reads);
        let mut seen = PortSet::default();
        for &id in &reads {
            if (reads.len() == 1 || seen.insert(id))
                && let Some(items) = g.products.get(&id)
                && product::tuple(items)
            {
                g.required.entry(id).or_default().include_layout(items);
            }
        }
        self.projectable_inputs(g);
        let mut ports = self.relay_requirements(g);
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
            for (start, key) in checks.into_iter().rev() {
                ports.push(start);
                while let Some(id) = ports.pop() {
                    for &p in self.before.get(&id).into_iter().flatten() {
                        if (!g.provided.contains(&p) || g.inherits(p, &key))
                            && !g.requires(p, &key)
                            && g.optional.entry(p).or_default().insert(key.clone())
                        {
                            ports.push(p);
                        }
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
        let mut inputs = PortSet::default();
        if !g.products.is_empty() {
            g.mark_interface(g.members.iter().copied(), |id, pos| {
                if !pos && let Some(fields) = g.products.get(&id) {
                    if !g.defaults.is_empty() || !g.optional.is_empty() || !g.spreads.is_empty() {
                        inputs.insert(id);
                    }
                    let required = g.required.get(&id);
                    if required.is_some_and(|r| r.shares_layout(fields)) {
                        return;
                    }
                    self.absent.extend(
                        fields
                            .keys()
                            .filter(|k| !required.is_some_and(|r| r.contains(k)))
                            .map(|k| (id, k.clone())),
                    );
                }
            });
        }

        if !g.spreads.is_empty() {
            self.mark_open(g, &inputs);
        }
        // A forwarded optional field is still observable on the result.
        // A plain width projection only advertises guaranteed fields.
        let mut forwarded = Vec::new();
        for (&id, keys) in &g.optional {
            if inputs.contains(&id)
                || g.sealed_record_views.contains(&id)
                || (g.provided.contains(&id) && !g.spreads.contains_key(&id))
            {
                forwarded.extend(keys.iter().map(|key| (id, key.clone())));
            } else if let Some(row) = g.declared_record_presence.get(&id) {
                // A reopened cell can be the only source of a row. Its
                // written optional keys still supply presence flags even
                // with no literal producer in this graph.
                forwarded.extend(
                    keys.iter()
                        .filter(|key| row.written.get(*key) == Some(&false))
                        .map(|key| (id, key.clone())),
                );
            }
        }
        // The preceding backward pass can already have marked an
        // intermediate row. It still has to forward presence to other
        // readers, e.g. when a list element initializes a new cell.
        if !forwarded.is_empty() {
            let mut seen = visits::Visits::new(g.ports.len());
            for (start, k) in forwarded.iter().rev() {
                let mut first = seen.for_key(k);
                ports.push(*start);
                while let Some(id) = ports.pop() {
                    if !first(id) {
                        continue;
                    }
                    for &p in self.after.get(&id).into_iter().flatten() {
                        if !g.requires(p, k) && g.products[&p].contains_key(k) {
                            g.optional.entry(p).or_default().insert(k.clone());
                            ports.push(p);
                        }
                    }
                }
            }
        }
        let mutable = self.mutable_fields(g);
        let mut seen = visits::Visits::new(if self.absent.is_empty() {
            0
        } else {
            g.ports.len()
        });
        for (start, k) in self.absent.iter().rev() {
            let mut first = seen.for_key(k);
            ports.push(*start);
            while let Some(id) = ports.pop() {
                if !first(id) {
                    continue;
                }
                if g.requires(id, k) {
                    return false;
                }
                if !g.is_optional(id, k)
                    && let Some(fields) = g.products.get_mut(&id)
                    && fields.contains_key(k)
                {
                    if mutable.contains(&id) {
                        g.optional.entry(id).or_default().insert(k.clone());
                    } else {
                        fields.edit().remove(k);
                    }
                }
                for &p in self.after.get(&id).into_iter().flatten() {
                    if g.products[&p].contains_key(k) {
                        ports.push(p);
                    }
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
        inputs: &PortSet,
        keys: &[(Id, Field)],
    ) -> Option<Vec<(Id, Field)>> {
        let mut open = Vec::new();
        for (id, k) in keys {
            let mut seen = PortSet::default();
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
    // Width alignment gives us the fields common to every producer.
    // An open row can still acquire other keys after later uses.
    // Stop at a written contract even if its caller supplies more keys.
    pub(super) fn known_record_sources(&self, source: Id) -> bool {
        if self.closed_product(source) {
            return true;
        }
        let fixed = |i| self.declared_record_presence.contains_key(&i);
        let mut witnessed = false;
        let mut open = false;
        visit(
            source,
            |i| {
                if fixed(i) {
                    &[]
                } else {
                    self.product_inputs
                        .get(&i)
                        .map_or(&[], ProductLinks::as_slice)
                }
            },
            |i| {
                witnessed |= fixed(i) || self.provided.contains(&i);
                open |= self.open_records.contains(&i)
                    || self.spreads.contains_key(&i)
                    || (!fixed(i) && self.sealed_record_views.contains(&i));
            },
        );
        witnessed && !open
    }

    pub(super) fn record_result_view(&self, id: Id) -> Option<Arc<defaults::RecordResultView>> {
        if let Some(view) = self.opened_result_view(id) {
            return Some(view.clone());
        }
        // Only explicitly annotated child shapes extend an annotation.
        // Other solved field edges are runtime producer information.
        let declared = self.declared_record_presence.get(&id)?.clone();
        let mut children = Product::new();
        for (key, &child) in self.products.get(&id)? {
            if self.declared_record_presence.contains_key(&child)
                && let Some(view) = self.record_result_view(child)
            {
                children.insert(key.clone(), view);
            }
        }
        Some(Arc::new(defaults::RecordResultView { declared, children }))
    }

    fn opened_result_view(&self, mut id: Id) -> Option<&Arc<defaults::RecordResultView>> {
        if self.result_record_views.is_empty() {
            return None;
        }
        let mut fields = Vec::new();
        // Follow a single forwarding chain, including only selections
        // that were already resolved as structural field accesses.
        let limit = self.product_inputs.len() + self.result_record_projections.len();
        for _ in 0..=limit {
            if self.declared_record_presence.contains_key(&id) {
                return None;
            }
            if let Some(mut view) = self.result_record_views.get(&id) {
                for key in fields.into_iter().rev() {
                    view = view.children.get(key)?;
                }
                return Some(view);
            }
            if let Some((source, key)) = self.result_record_projections.get(&id) {
                fields.push(key);
                id = *source;
            } else {
                let [source] = self.product_inputs.get(&id)?.as_slice() else {
                    return None;
                };
                id = *source;
            }
        }
        None
    }

    fn written_binding_presence(
        &self,
        mut path: &defaults::BindingPath,
        key: &Field,
    ) -> Option<bool> {
        let mut fields = Vec::new();
        let value = loop {
            match path {
                defaults::BindingPath::Value(value) => break *value,
                defaults::BindingPath::Field(parent, field) => {
                    fields.push(field);
                    path = parent;
                }
            }
        };
        let mut view = self.opened_result_view(value)?;
        for key in fields.into_iter().rev() {
            view = view.children.get(key)?;
        }
        Some(view.declared.requires(key))
    }

    pub(in super::super) fn note_result_field_view(&mut self, value: Id, key: &Field, out: Id) {
        if !self.result_record_views.is_empty() {
            self.result_record_projections
                .insert(out, (value, key.clone()));
        }
    }

    pub(in super::super) fn note_strict_binding_field(
        &mut self,
        value: Id,
        key: &Field,
        site: &Node,
    ) {
        if site.ancestors().any(|n| n.kind() == K::LambdaExpression) {
            self.strict_binding_fields
                .push((value, key.clone(), site.clone()));
        }
    }

    pub(in super::super) fn note_strict_binding_view(&mut self, view: Id, site: &Node) {
        if self.has_product(view) && site.ancestors().any(|n| n.kind() == K::LambdaExpression) {
            self.strict_binding_views.push((view, site.clone()));
        }
    }

    fn opened_argument(&self, mut input: Id) -> Id {
        while let Some(&original) = self.named_values.get(&input) {
            input = original;
        }
        input
    }

    pub(super) fn note_strict_called_product(&mut self, input: Id, site: &Node) {
        let input = self.opened_argument(input);
        if self.opened_products.contains_key(&input)
            && site.ancestors().any(|n| n.kind() == K::LambdaExpression)
        {
            self.strict_called_products.push((input, site.clone()));
        }
    }

    pub(in super::super) fn record_inputs(&self) -> HashSet<Id> {
        let mut inputs = HashSet::new();
        self.mark_interface(self.members.iter().copied(), |id, pos| {
            if !pos && self.has_product(id) {
                inputs.insert(id);
            }
        });
        inputs
    }

    // §3b.4. A list arm cannot make a field required just to prove
    // exhaustiveness. Read the solved sources of its optional demand.
    pub(in super::super) fn required_list_fields(
        &self,
        inputs: &HashSet<Id>,
        open: &[(Id, Field, u32)],
    ) -> HashSet<u32> {
        let no_lambda = HashMap::new();
        let no_strict = HashSet::new();
        open.iter()
            .filter_map(|(id, key, site)| {
                self.binding_field_required(*id, key, inputs, &no_lambda, &no_strict)
                    .then_some(*site)
            })
            .collect()
    }

    // §3b.3. Examine the solved RHS, not the optional pattern demand:
    // optionality from that demand can flow back to intermediate ports.
    pub(in super::super) fn invalid_binding_default(&self) -> Option<&Node> {
        if self.binding_defaults.is_empty() {
            return None;
        }
        let inputs = self.record_inputs();
        let mut checked = HashMap::new();
        let no_lambda = HashMap::new();
        let no_strict = HashSet::new();
        self.binding_defaults.iter().find_map(|site| {
            if let Some(written) = site
                .view
                .as_deref()
                .and_then(|path| self.written_binding_presence(path, &site.key))
            {
                return written.then_some(&site.site);
            }
            let required = if site.lambda_inputs.is_empty() {
                *checked.entry((site.value, &site.key)).or_insert_with(|| {
                    self.binding_field_required(
                        site.value, &site.key, &inputs, &no_lambda, &no_strict,
                    )
                })
            } else {
                let mut formals = HashMap::new();
                for (owner, scope) in site.lambda_inputs.iter().enumerate() {
                    let mut work: Vec<_> = scope.inputs.iter().copied().collect();
                    while let Some(id) = work.pop() {
                        if let std::collections::hash_map::Entry::Vacant(slot) = formals.entry(id) {
                            slot.insert(owner);
                            if let Some(fields) = self.products.get(&id) {
                                work.extend(
                                    fields
                                        .iter()
                                        .filter(|(key, _)| self.exposes(id, key))
                                        .map(|(_, &child)| child),
                                );
                            }
                        }
                    }
                }
                let strict = self.strict_lambda_fields(site, &formals);
                self.binding_field_required(site.value, &site.key, &inputs, &formals, &strict)
            };
            required.then_some(&site.site)
        })
    }

    // A demand belongs to the body in which it was written. Stop
    // at any live formal, and credit only that formal's lexical owner.
    // In particular an enclosing lambda can consume an inner call's
    // result without changing the inner lambda's parameter contract.
    fn strict_lambda_fields(
        &self,
        site: &defaults::BindingDefault,
        formals: &HashMap<Id, usize>,
    ) -> HashSet<Id> {
        let mut required = HashSet::new();
        for (owner, scope) in site.lambda_inputs.iter().enumerate() {
            let inside = |node: &Node| node.ancestors().any(|n| n == scope.origin);
            let mut work: Vec<_> = self
                .strict_binding_fields
                .iter()
                .filter(|(_, key, read)| *key == site.key && inside(read))
                .map(|(value, _, _)| *value)
                .collect();
            let mut views = HashSet::new();
            for (view, source) in &self.strict_binding_views {
                if inside(source) {
                    self.strict_product_view(*view, false, &site.key, &mut views, &mut work);
                }
            }
            for (view, source) in &self.strict_called_products {
                if inside(source) {
                    self.strict_product_view(*view, true, &site.key, &mut views, &mut work);
                }
            }
            let mut seen = HashSet::new();
            while let Some(id) = work.pop() {
                if !seen.insert(id) {
                    continue;
                }
                if let Some(&terminal) = formals.get(&id) {
                    if terminal == owner {
                        required.insert(id);
                    }
                } else if let Some(spread) = self.spreads.get(&id) {
                    if !spread.fixed.contains(&site.key) {
                        work.push(spread.tail);
                    }
                } else if let Some(sources) = self.product_inputs.get(&id) {
                    work.extend(sources);
                }
            }
        }
        required
    }

    fn strict_product_view(
        &self,
        root: Id,
        opened: bool,
        key: &Field,
        visited: &mut HashSet<(Id, bool)>,
        required: &mut Vec<Id>,
    ) {
        let mut work = vec![root];
        while let Some(id) = work.pop() {
            if !visited.insert((id, opened)) {
                continue;
            }
            if opened {
                let id = self.opened_argument(id);
                for product in self.opened_products.get(&id).into_iter().flatten() {
                    if product.required.contains(key) {
                        required.push(product.demand);
                    }
                    if let Some(fields) = self.products.get(&product.demand) {
                        work.extend(fields.values().copied());
                    }
                }
            } else if let Some(fields) = self.products.get(&id) {
                if self
                    .declared_record_presence
                    .get(&id)
                    .is_some_and(|view| view.requires(key))
                {
                    required.push(id);
                }
                work.extend(fields.values().copied());
            }
        }
    }

    fn binding_field_required(
        &self,
        value: Id,
        key: &Field,
        inputs: &HashSet<Id>,
        lambda_inputs: &HashMap<Id, usize>,
        strict_lambda: &HashSet<Id>,
    ) -> bool {
        let mut work = vec![value];
        let mut seen = HashSet::new();
        let mut found = false;
        while let Some(id) = work.pop() {
            if !seen.insert(id) {
                continue;
            }
            let present = if let Some(declared) = self.declared_record_presence.get(&id) {
                declared.requires(key)
            } else if let Some(view) = self.opened_result_view(id) {
                view.declared.requires(key)
            } else if lambda_inputs.contains_key(&id) {
                // A caller can put stronger demands on an immediately
                // applied lambda's result. Those demands do not replace
                // the lexical view taken inside its body.
                strict_lambda.contains(&id)
            } else if inputs.contains(&id) {
                // Check an inferred argument at its own scheme, even
                // if another call in the same SCC supplies the field.
                self.requires(id, key)
            } else if let Some(spread) = self.spreads.get(&id)
                && !spread.fixed.contains(key)
            {
                work.push(spread.tail);
                continue;
            } else if self.provided.contains(&id) {
                self.products[&id].contains_key(key) && !self.is_optional(id, key)
            } else if let Some(sources) = self.product_inputs.get(&id) {
                work.extend(sources);
                continue;
            } else {
                return false;
            };
            if !present {
                return false;
            }
            found = true;
        }
        found
    }

    // Called after the common-field check failed. A width join can
    // hide a field in one producer. A scalar | record union stores
    // the same evidence in a structured lower bound.
    pub(in super::super) fn possible_field(&self, id: Id, key: &Field) -> bool {
        let mut found = false;
        let mut inspect = |i| {
            visit(
                i,
                |v| {
                    self.product_inputs
                        .get(&v)
                        .map_or(&[], ProductLinks::as_slice)
                },
                |v| {
                    found |= self
                        .products
                        .get(&v)
                        .is_some_and(|items| items.contains_key(key));
                },
            );
        };
        if self.has_product(id) {
            inspect(id);
        } else if !self.product_bounds.is_empty() {
            visit(
                id,
                |v| &self.before[v],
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

    // A closed type fixes both the set of fields and their presence.
    // A tuple carries the nested types without demanding named fields.
    pub(in super::super) fn record_presence(&mut self, id: Id, fields: &Product<Id>) {
        let written = fields
            .keys()
            .map(|key| {
                let required = matches!(key, Field::Name(_)) && !self.is_optional(id, key);
                (key.clone(), required)
            })
            .collect();
        self.declared_record_presence
            .insert(id, Arc::new(defaults::RecordPresence { written }));
    }

    // §4b.1. A declared list element both supplies and requires
    // its written fields even if a caller only forwards the list.
    pub(in super::super) fn invariant_record(
        &mut self,
        id: Id,
        declaration: &Arc<defaults::RecordPresence>,
    ) {
        self.declared_record_presence
            .insert(id, declaration.clone());
        self.required.insert(
            id,
            Required::new(&self.products[&id], self.optional.get(&id)),
        );
    }

    pub(super) fn directed_demands(
        &self,
        edges: impl IntoIterator<Item = (Id, Id)>,
    ) -> Vec<Vec<Id>> {
        let mut after = vec![vec![]; self.ports.len()];
        for (s, t) in edges {
            after[s].push(t);
        }
        self.propagate_structured_demands(&mut after, false);
        after
    }

    // §4.7b. Relate product and arrow bounds even when the undirected shape
    // equations fail before align_products can visit their children.
    // A tuple parameter supplies its fixed positions even before the
    // first call. Keep open record demands out of this seed set.
    fn supplied_products(&self) -> impl Iterator<Item = Id> + '_ {
        self.provided
            .iter()
            .chain(
                self.declared_record_presence
                    .keys()
                    .filter(|&&i| self.item_product(i).is_some_and(product::tuple)),
            )
            .copied()
    }

    // DeclaredReads.same_owner. Demand a nominal owner at an incoming
    // use and supply that same owner at every successful projection.
    fn supplied_variants(&self) -> PortSet {
        let mut supplied = self.declared_variants.clone();
        for (&id, &provided) in &self.enum_sites {
            if provided {
                supplied.insert(id);
            } else if self.ports[id].item_origin == ItemOrigin::Declaration {
                // A captured element regains its declaration when the
                // owning sequence is reopened. Each present payload of
                // a declared option also supplies the next enum owner.
                let mut i = id;
                while let Some((head, item)) = self.variants.get(&i) {
                    if !supplied.insert(i) || !self.option_head(head) {
                        break;
                    }
                    i = *item;
                }
            }
        }
        supplied
    }

    // Each new structured origin meets every outgoing edge, and a newly
    // decomposed edge meets every origin already known at its source.
    fn propagate_structured_demands(&self, after: &mut [Vec<Id>], invariant: bool) {
        let mut origins = vec![Vec::new(); after.len()];
        let mut work = Vec::new();
        for (i, p) in self.ports.iter().enumerate() {
            if p.arrow.is_some() {
                work.push((i, i));
            }
        }
        work.extend(
            self.supplied_products()
                .chain(self.supplied_variants())
                .map(|i| (i, i)),
        );
        // A failed alignment may precede resolve_elements, or interrupt
        // it after it identified a sequence receiver. Propagate producers
        // reaching that receiver through its built-in read in either case.
        let mut reads = PortMap::<ProductLinks>::default();
        for (source, key, item) in &self.elements {
            if key.as_ref().is_none_or(|k| k.declaration.is_none()) {
                if let Some(center) = self.list_center(*source) {
                    after[center].push(*item);
                }
                reads.entry(*source).or_default().push(*item);
            }
        }
        let joins = if invariant {
            self.list_joins().collect::<PortSet>()
        } else {
            PortSet::default()
        };
        let mut first = PortMap::default();
        let has_list_demand = !joins.is_empty()
            || !reads.is_empty()
            || !self.sequence_consumers.is_empty()
            || self.list_sites.values().any(|&provided| !provided);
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
            if let (Some(lower), Some(upper)) = (self.arrow_at(origin), self.arrow_at(i)) {
                connect(upper.input, lower.input);
                connect(lower.output, upper.output);
            }
            // A list value reaching a list requirement also supplies
            // the elements. A common shape alone is insufficient, e.g.
            // two branches of an unrelated union may differ in owner.
            if has_list_demand && self.list_sites.get(&origin) == Some(&true) {
                let source = self.list_center(origin).unwrap();
                if joins.contains(&i) && !self.ports[source].top() {
                    let item = *first.entry(i).or_insert(source);
                    if item != source {
                        connect(source, item);
                        connect(item, source);
                    }
                }
                if let Some(items) = reads.get(&i) {
                    for &item in items {
                        connect(source, item);
                    }
                }
                if (self.list_sites.get(&i) == Some(&false) || self.sequence_consumers.contains(&i))
                    && let Some(target) = self.list_center(i)
                {
                    connect(source, target);
                    if self.indexed_inputs.contains_key(&i)
                        || (invariant
                            && self.ports[source].item_origin == ItemOrigin::Declaration
                            && !self.ports[source].top()
                            && self.constructor_center(target)
                            && !self.sequence_consumers.contains(&i)
                            && !self.ports[i].explicit_item_reads_only())
                    {
                        connect(target, source);
                    }
                }
            }
            // A projected struct carries an argument product, a reference
            // carries an arrow and an option carries its possible value.
            // Diagnose children only at a directed use of that same head.
            if self.enum_sites.get(&i) == Some(&false)
                && let (Some((lower, args)), Some((upper, expected))) =
                    (self.variants.get(&origin), self.variants.get(&i))
                // Infer payloads on the same owner even if only one end
                // of this edge came from a declaration.
                && matches!(
                    lower.owner,
                    Nominal::Projected(_)
                        | Nominal::Reference
                        | Nominal::Enum(_)
                        | Nominal::MultiEnum(_)
                )
                && lower.owner == upper.owner
            {
                connect(*args, *expected);
            }
            // A record constructor can hide an incompatible arrow result
            // several fields deep. A union alone supplies no field demand.
            if let (Some(fields), Some(required)) =
                (self.products.get(&origin), self.required.get(&i))
            {
                // DefaultTuple.linked. An optional field may be absent.
                // When present its payload still meets the demand.
                #[cfg(test)]
                let mut linked = Vec::new();
                let optional = self.optional.get(&i).into_iter().flatten();
                for key in required.iter().chain(optional) {
                    if let (Some(&source), Some(&target)) =
                        (fields.get(key), self.products[&i].get(key))
                    {
                        #[cfg(test)]
                        linked.push((source, target));
                        if !self.ports[target].top() {
                            connect(source, target);
                        }
                        if self.field_writes.contains(&target) && !self.ports[source].top() {
                            connect(target, source);
                        }
                    }
                }
                #[cfg(test)]
                default_probe::linked(self, origin, i, &linked);
            }
        }
    }

    // A mixed skeleton may just be a union beyond this projection.
    // Diagnose only a concrete producer flowing into an incompatible
    // demand. Direction matters, including inside arrow arguments.
    pub(super) fn product_demands(&mut self, incoming: Option<Incoming>) -> Demands {
        self.product_error = None;
        // A call alone demands an arrow, even in a graph containing only scalars.
        if self.products.is_empty()
            && self.list_sites.is_empty()
            && self.enum_sites.is_empty()
            && !self.has_direct()
            && !self.ports.iter().any(|p| p.needs_arrow())
        {
            return Demands::Unknown;
        }
        let mut after = match incoming {
            Some(inputs) => self.directed_demands(inputs.edges()),
            None => self.directed_demands(self.pending.iter().copied()),
        };
        let mut fields = PortSet::default();
        self.product_error = self.incompatible_heads(&after, &fields);
        if self.product_error.is_some() {
            return Demands::Conflict;
        }

        // §6.5. Alignment can stop before decomposing a list append.
        // Keep its interval conflict distinct from the direct product
        // use above, which has its own diagnostic and source location.
        if self.list_heads.len() < 2
            || !self.ordered_items().any(|i| {
                !self.ports[i].top() && self.ports[i].item_origin == ItemOrigin::Declaration
            })
        {
            return Demands::Unknown;
        }
        self.propagate_structured_demands(&mut after, true);
        // A declared field containing a sequence can reopen with a
        // positive list site. Its written head is still required.
        for (&id, keys) in &self.required {
            for key in keys.iter() {
                if let Some(&field) = self.products.get(&id).and_then(|row| row.get(key))
                    && self.list_sites.contains_key(&field)
                {
                    fields.insert(field);
                }
            }
        }
        if self.incompatible_heads(&after, &fields).is_some() {
            Demands::Conflict
        } else {
            Demands::Fixed { after, fields }
        }
    }

    // DisjointInputs.residual_iff. A remaining argument can have
    // disjoint demands after partial application. Its empty lower
    // bound imposes no shape. Preserve every incoming edge to it.
    pub(super) fn narrow_disjoint_inputs(&mut self, demands: Demands) -> Option<()> {
        let Demands::Fixed { after, fields } = demands else {
            return None;
        };
        const SCALAR: u8 = 1;
        const STRUCTURED: u8 = 2;
        let mut before = vec![vec![]; self.ports.len()];
        for (i, next) in after.into_iter().enumerate() {
            for j in next {
                before[j].push(i);
            }
        }
        let mut reached = vec![0u8; self.ports.len()];
        let mut work = Vec::new();
        for (i, p) in self.ports.iter().enumerate() {
            if p.upper.is_some_and(|bound| !bound.range) {
                work.push((i, SCALAR));
            }
            if self.required.contains_key(&i)
                || fields.contains(&i)
                || self.list_sites.get(&i) == Some(&false)
                || self.enum_sites.get(&i) == Some(&false)
            {
                work.push((i, STRUCTURED));
            }
        }
        let candidate = |i: Id| {
            let p = &self.ports[i];
            self.leaf(i) && !p.top() && !p.annotated() && p.lower == Bound::NEVER
        };
        #[cfg(test)]
        let report = disjoint::Inputs::capture(self, &before, &work, SCALAR, STRUCTURED, candidate);
        while let Some((i, bits)) = work.pop() {
            if reached[i] & bits == 0 {
                reached[i] |= bits;
                work.extend(before[i].iter().map(|&j| (j, bits)));
            }
        }
        let cut: PortSet = self
            .pending
            .iter()
            .filter_map(|&(i, _)| (reached[i] == SCALAR | STRUCTURED && candidate(i)).then_some(i))
            .collect();
        #[cfg(test)]
        if let Some(inputs) = report {
            inputs.record(&cut);
        }
        for &i in &cut {
            self.require(i, Bound::NEVER);
        }
        self.pending.retain(|(i, _)| !cut.contains(i));
        (!cut.is_empty()).then_some(())
    }

    fn incompatible_heads(&self, after: &[Vec<Id>], fields: &PortSet) -> Option<ProductError> {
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
        let mut work: Vec<_> = self.supplied_products().map(|i| (i, shape(i), i)).collect();
        work.extend(
            self.supplied_variants()
                .into_iter()
                .map(|i| (i, Shape::Enum(self.variants[&i].0.owner), i)),
        );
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
            if actual != Shape::List && fields.contains(&i) {
                return Some(ProductError::Type);
            }
            if p.needs_arrow()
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
                let required = if p.needs_arrow() {
                    Some("function".to_string())
                } else if self.enum_sites.get(&i) == Some(&false)
                    && actual != Shape::Enum(self.variants[&i].0.owner)
                {
                    Some(self.variant_name(i))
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
                    Shape::Enum(_) => self.variant_name(origin),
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
                        let witness = if p.needs_arrow() && origin == i {
                            self.dispatch.producer(origin).map(ShapeWitness::Callee)
                        } else if actual == Shape::Enum(Nominal::Symbols) {
                            // A tag formerly reached Data::incompatible
                            // at the argument itself. Preserve that source
                            // range when the row graph catches it earlier.
                            self.direct_argument(origin, i).map(ShapeWitness::Argument)
                        } else {
                            None
                        };
                        ProductError::Shape(pair, witness)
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

    // The shape graph uses a private nominal head for all structural
    // tags. A diagnostic must describe the actual set at this endpoint.
    fn variant_name(&self, port: Id) -> String {
        let (head, payload) = &self.variants[&port];
        if head.owner != Nominal::Symbols {
            return head.name.to_string();
        }
        match self
            .arrow_input(*payload)
            .and_then(|id| self.products.get(&id))
        {
            Some(fields) => format!("polymorphic variant {{{}}}", Self::field_names(fields)),
            None => "polymorphic variant".to_owned(),
        }
    }

    fn product_name(&self, port: Id) -> String {
        let fields = &self.products[&port];
        if product::tuple(fields) {
            return format!("tuple({})", fields.len());
        }
        format!("record {{{}}}", Self::field_names(fields))
    }

    fn field_names(fields: &Product<Id>) -> String {
        fields
            .keys()
            .filter_map(|field| match field {
                Field::Name(name) => Some(name.as_str()),
                Field::Index(_) => None,
            })
            .collect::<Vec<_>>()
            .join(", ")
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

#[test]
fn field_alignment_matches_lookup_across_widths_and_writes() {
    // All pairs of subsets, including equal lengths with different keys.
    // Gaps can shift a field in either direction and later cancel out.
    for supplied in 0..64 {
        for demanded in 0..64 {
            let mut g = Graph::default();
            let from = g.port();
            let to = g.port();
            let mut left = Product::new();
            let mut right = Product::new();
            for (i, name) in ["a", "ab", "b", "c", "d", "幅"].iter().enumerate() {
                let key = Field::Name((*name).into());
                if supplied & (1 << i) != 0 {
                    let id = g.port();
                    if i == 1 {
                        g.annotate_top(id);
                    }
                    left.insert(key.clone(), id);
                }
                if demanded & (1 << i) != 0 {
                    let id = g.port();
                    if i == 3 {
                        g.annotate_top(id);
                    }
                    if i % 2 == 1 {
                        g.field_writes.insert(id);
                    }
                    right.insert(key, id);
                }
            }
            let mut expected = VecDeque::new();
            let mut absent = Vec::new();
            for (key, &b) in &right {
                if let Some(&a) = left.get(key) {
                    if !g.ports[b].top() {
                        expected.push_back((a, b));
                    }
                    if g.field_writes.contains(&b) && !g.ports[a].top() {
                        expected.push_back((b, a));
                    }
                } else {
                    absent.push((to, key.clone()));
                }
            }
            g.product(from, left, true);
            g.product(to, right, false);
            let mut width = Width::new(&mut g);
            let mut expanded = Expansion::default();
            width
                .align(&mut g, from, to, &Product::new(), &mut expanded)
                .unwrap();
            assert!(expanded.ports.is_empty());
            assert_eq!(g.pending, expected);
            assert_eq!(width.absent, absent);
        }
    }
}

#[test]
fn forest_matches_independent_fixed_points_including_shadowed_cycles() {
    // Every directed relation on three points, with independent seeds
    // and different masks. Bit 2 is the empty-record requirement.
    let x = Field::Name("x".into());
    let y = Field::Name("y".into());
    for edges in 0..512 {
        let mut width = Width::default();
        for i in 0..3 {
            for j in 0..3 {
                if edges & (1 << (3 * i + j)) != 0 {
                    width.before.entry(i).or_default().push(j);
                }
            }
        }
        for variant in 0..8 {
            let mut g = Graph::default();
            let mut expect = [
                7u8,
                if variant & 1 != 0 { 5 } else { 0 },
                if variant & 2 != 0 { 4 } else { 0 },
            ];
            let mask = if variant & 4 != 0 { [1, 2, 0] } else { [0; 3] };
            for i in 0..3 {
                if expect[i] != 0 {
                    let entry = g.required.entry(i).or_default();
                    if expect[i] & 1 != 0 {
                        entry.insert(x.clone());
                    }
                    if expect[i] & 2 != 0 {
                        entry.insert(y.clone());
                    }
                }
                if mask[i] != 0 {
                    g.spreads.insert(
                        i,
                        product::Spread {
                            tail: (i + 1) % 3,
                            fixed: [if mask[i] == 1 { x.clone() } else { y.clone() }]
                                .into_iter()
                                .collect(),
                        },
                    );
                }
            }
            for _ in 0..3 {
                let prev = expect;
                for i in 0..3 {
                    for (j, dst) in expect.iter_mut().enumerate() {
                        if edges & (1 << (3 * i + j)) != 0 {
                            *dst |= prev[i] & !mask[i];
                        }
                    }
                }
            }
            width.relay_requirements(&mut g);
            for (i, bits) in expect.into_iter().enumerate() {
                let got = g.required.get(&i).map_or(0, |r| {
                    4 | u8::from(r.contains(&x)) | (u8::from(r.contains(&y)) << 1)
                });
                assert_eq!(got, bits, "edges={edges} variant={variant} port={i}");
            }
        }
    }
}

#[test]
fn one_snapshot_for_a_wide_cyclic_region() {
    let mut g = Graph::default();
    let mut width = Width::default();
    let layout = product::FieldPorts::from(
        (0..128)
            .map(|i| (Field::Name(format!("key{i}")), i))
            .collect::<Product<_>>(),
    );
    let keys = Required::new(&layout, None);
    g.required.insert(0, keys.clone());
    for i in 0..256 {
        width
            .before
            .entry(i)
            .or_default()
            .extend([(i + 1) % 256, (i + 9) % 256]);
    }
    width.relay_requirements(&mut g);
    assert_eq!(g.required.len(), 256);
    let shared = &g.required[&0];
    assert!(g.required.values().all(|r| shared.shared_with(r)));
    assert!(keys.iter().all(|key| shared.contains(key)));
    g.required
        .get_mut(&77)
        .unwrap()
        .insert(Field::Name("extra".into()));
    assert_eq!(g.required[&77].iter().count(), 129);
    assert_eq!(g.required[&78].iter().count(), 128);
}
