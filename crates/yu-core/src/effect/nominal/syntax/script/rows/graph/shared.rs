//! §4.7. A weak variable may first acquire structure in a *later*
//! component. Keep the addresses of its leaves and both sorts of
//! effect row. Sharing only the outer head loses those correlations.
use super::*;
use project::Boundary;
use std::collections::BTreeSet;

#[cfg(test)]
mod report;

#[derive(Clone, Debug)]
pub(super) struct Limit<T> {
    row: T,
    site: Arc<Diagnostic>,
    allowed: Permission,
}

#[derive(Debug)]
pub(in super::super) struct Captures {
    limits: Vec<Limit<Vec<Atom>>>,
    roots: stored::Slots,
    captured_centers: Box<[Id]>,
    shapes: Vec<(Id, Shape)>,
    values: Vec<(Id, Ty, Option<Bound>)>,
    tails: Vec<(Id, Option<Grant>, Vec<Atom>)>,
    repeated: HashMap<Id, Box<[usize]>>,
}

#[derive(Default)]
pub(super) struct Ports {
    shapes: Vec<(Id, Shape)>,
    pub(super) leaves: Vec<Id>,
    pub(super) rows: Vec<Id>,
    products: HashSet<Id>,
}

#[derive(Debug)]
enum Shape {
    Arrow {
        input: Id,
        output: Id,
        latent: Id,
        actions: Box<[Id]>,
        called: bool,
    },
    List {
        center: Id,
        kind: Container,
        fixed: bool,
        demand: bool,
    },
    Variant {
        head: Head,
        item: Id,
        demand: bool,
        declared: bool,
        open_payload: bool,
    },
    Product {
        fields: Product<Id>,
        required: BTreeSet<Field>,
        open_tuple: bool,
        reads: Option<defaults::FieldReads>,
        optional: BTreeSet<Field>,
        declaration: Option<Arc<defaults::RecordPresence>>,
    },
}

impl Ports {
    // SharedLeaves.leaves_eq. Use the same value roots, child priority
    // and stack order as new. Tuple witnesses, rows and declarations
    // affect the captured shapes but never enqueue a value here.
    pub(super) fn leaves(g: &Graph) -> impl Iterator<Item = Id> + '_ {
        let mut pending: Vec<_> = g.shared.values.values().copied().collect();
        let mut seen = PortSet::default();
        std::iter::from_fn(move || {
            while let Some(i) = pending.pop() {
                if !seen.insert(i) {
                    continue;
                }
                if g.leaf(i) {
                    return Some(i);
                }
                if let Some(a) = g.arrow_at(i) {
                    pending.extend([a.input, a.output]);
                } else if let Some(center) = g.list_center(i) {
                    pending.push(center);
                } else if let Some((_, item)) = g.variants.get(&i) {
                    pending.push(*item);
                } else if let Some(fields) = g.products.get(&i) {
                    pending.extend(fields.values().copied());
                }
            }
            None
        })
    }

    pub(super) fn new(g: &Graph) -> Self {
        let mut ports = Self::default();
        if g.shared.is_empty() {
            return ports;
        }
        ports.rows.extend(g.shared.tails.values().copied());
        let mut pending: Vec<_> = g.shared.values.values().copied().collect();
        // In [((1, true), 3)] neither tuple has been demanded. Keep
        // the inner witness as a lower bound too, so that an append
        // can introduce (false, 4) before a pattern reads its sibling.
        let mut literals = PortSet::default();
        let mut open: Vec<_> = pending
            .iter()
            .copied()
            .filter(|&i| g.ports[i].item_origin == ItemOrigin::Construction)
            .collect();
        while let Some(i) = open.pop() {
            if g.ports[i].item_origin == ItemOrigin::Declaration
                || g.ports[i].annotated()
                || !literals.insert(i)
            {
                continue;
            }
            // WeakProducts.View.witness_key. A replacement contributes
            // values at every field. Neither a record key nor an outer
            // option or list requires a particular tuple width.
            if let Some(fields) = g.products.get(&i) {
                open.extend(fields.values().copied());
            } else if let Some((head, item)) = g.variants.get(&i)
                && g.option_head(head)
            {
                open.push(*item);
            } else if let Some(item) = g.list_center(i) {
                open.push(item);
            }
        }
        let mut seen = HashSet::new();
        while let Some(i) = pending.pop() {
            if !seen.insert(i) {
                continue;
            }
            let shape = if let Some(a) = g.arrow_at(i) {
                let actions: Box<[Id]> = g
                    .computations
                    .get(&a.input)
                    .map(|id| g.paths(id).into())
                    .unwrap_or_default();
                pending.extend([a.input, a.output]);
                ports.rows.push(a.latent);
                ports.rows.extend_from_slice(&actions);
                Shape::Arrow {
                    input: a.input,
                    output: a.output,
                    latent: a.latent,
                    actions,
                    called: g.ports[i].needs_arrow(),
                }
            } else if let Some(center) = g.list_center(i) {
                pending.push(center);
                let kind = g.family(i);
                let fixed = kind.head() != Container::Array || g.ports[i].sequence.required();
                // The invariant item stores the selected view, which
                // can be list even when [] supplied an array. Reopen
                // an unconstrained producer with a lower bound only.
                Shape::List {
                    center,
                    kind: if fixed { kind } else { Container::Literal },
                    fixed,
                    demand: g.list_sites.get(&i) == Some(&false)
                        || g.ports[center].item_origin == ItemOrigin::Declaration,
                }
            } else if let Some((head, item)) = g.variants.get(&i) {
                pending.push(*item);
                Shape::Variant {
                    head: head.clone(),
                    item: *item,
                    // A declared variant reopens with its written
                    // owner even when the literal supplied only nil.
                    demand: g.enum_demand(i) || g.declared_variants.contains(&i),
                    declared: g.declared_variants.contains(&i),
                    open_payload: g.option_head(head)
                        && g.ports[i].item_origin == ItemOrigin::Construction
                        && !g.leaf(*item)
                        // A nested constructor pattern consumes the
                        // present payload, even in a weak array.
                        && !g.enum_demand(*item),
                }
            } else if let Some(fields) = g.products.get(&i) {
                ports.products.insert(i);
                pending.extend(fields.values().copied());
                let required = fields
                    .keys()
                    .filter(|k| g.requires(i, k) || product::tuple(fields))
                    .cloned()
                    .collect();
                Shape::Product {
                    fields: Product::clone(fields),
                    reads: g
                        .field_reads
                        .get(&i)
                        .filter(|_| !g.optional.contains_key(&i) && !g.known_record_sources(i))
                        .cloned(),
                    open_tuple: product::tuple(fields)
                        && (g.ports[i].item_origin == ItemOrigin::Construction
                            || literals.contains(&i))
                        && !g.required.contains_key(&i),
                    required,
                    optional: g.optional.get(&i).cloned().unwrap_or_default(),
                    declaration: g.declared_record_presence.get(&i).cloned(),
                }
            } else {
                ports.leaves.push(i);
                continue;
            };
            ports.shapes.push((i, shape));
        }
        #[cfg(test)]
        report::capture(g, &ports);
        ports.rows.sort_unstable();
        ports.rows.dedup();
        ports
    }
}

impl Graph {
    pub(in super::super) fn defer_limit(
        &mut self,
        d: &Driver<'_>,
        row: Id,
        site: &Node,
        allowed: Permission,
    ) {
        if !self.shared.is_empty() && allowed != Permission::Glob {
            let site = Arc::new(d.locate(site, mismatch(site)));
            self.limits.push(Limit { row, site, allowed });
        }
    }

    // WeakKeys.Late.both. A late dictionary can add operations even
    // to an unused declaration. Observe the pre-return row, never
    // the released row that appears in the public signature.
    pub(in super::super) fn check_limits(&self, root: &Node) -> Check<()> {
        for limit in &self.limits {
            let ops = self.visible(limit.row);
            let ok = ops.iter().all(|op| limit.allowed.allows(op.parent));
            #[cfg(test)]
            attached::output_replay::observe(|log| {
                let ids = if let Permission::Only(ids) = &limit.allowed {
                    ids.as_slice()
                } else {
                    &[]
                };
                let keys: Vec<_> = ops.iter().map(|op| (op.parent, op.op)).collect();
                let check = format!(
                    "Yulang.UnifiedInference.SccProjection.WeakKeys.Late.check {ids:?} {keys:?}"
                );
                log.cover("late row rejected", !ok);
                log.insert(format!("{check} {ok} = true"));
                log.insert(format!("{check} {} = false", !ok));
            });
            if !ok {
                return Err(Diagnostic {
                    source: limit.site.source.clone(),
                    range: limit.site.range.clone(),
                    ..mismatch(root)
                });
            }
        }
        Ok(())
    }

    pub(in super::super) fn direct_bound_field(&self, root: Id, key: &Field) -> Option<Id> {
        if !self.provided.contains(&root)
            || self.spreads.contains_key(&root)
            || self.open_records.contains(&root)
            || self.is_optional(root, key)
        {
            return None;
        }
        self.products.get(&root)?.get(key).copied()
    }

    pub(in super::super) fn name_projection(&mut self, target: Id, actual: Option<Id>) {
        if let Some(origin) = actual.filter(|&i| i != target) {
            self.projection_origins.insert(target, origin);
        }
    }

    // A pattern demand has its own input ports. Its type names can be
    // traced to the actual value without equating any inference ports.
    pub(in super::super) fn mark_weak_projections(&mut self) {
        if self.projection_origins.is_empty() {
            return;
        }
        let weak = self.weak_value_ports();
        let mut paths: Vec<_> = self.projection_origins.drain().collect();
        let mut seen = HashSet::new();
        while let Some((target, origin)) = paths.pop() {
            if !seen.insert((target, origin)) {
                continue;
            }
            if weak.contains(&self.value_root(origin)) {
                self.weak_names.insert(target);
            } else if let (Some(a), Some(b)) = (self.arrow_at(target), self.arrow_at(origin)) {
                paths.extend([(a.input, b.input), (a.output, b.output)]);
            } else if let (Some(a), Some(b)) =
                (self.products.get(&target), self.products.get(&origin))
            {
                paths.extend(
                    a.iter()
                        .filter_map(|(field, &id)| Some((id, *b.get(field)?))),
                );
            } else if let (Some(a), Some(b)) = (self.list_center(target), self.list_center(origin))
            {
                paths.push((a, b));
            }
        }
    }

    fn weak_value_ports(&self) -> HashSet<Id> {
        Ports::leaves(self)
            .chain(self.weak_names.iter().copied())
            .map(|id| self.value_root(id))
            .collect()
    }

    pub(in super::super) fn share_binding(&mut self, id: Id, groups: &mut weak::Groups) {
        self.share_list(id, groups);
        if let Some((head, tuple)) = self.variants.get(&id)
            && let Some(layout) = &head.layout
            && layout.arity > 0
            && (layout.arrows
                || self
                    .products
                    .get(tuple)
                    .is_some_and(|items| items.values().any(|&id| self.is_arrow(id))))
        {
            // Owner parameters belong to this value. Reopening the
            // field must not quantify the nominal tuple a second time.
            self.shared
                .values
                .insert((groups.shared_center(), *tuple), *tuple);
        }
    }

    pub(in super::super) fn product_has_callable_field(&self, root: Id) -> bool {
        let Some(fields) = self.products.get(&root) else {
            return false;
        };
        if fields.values().any(|&port| self.is_arrow(port)) {
            return true;
        }
        let mut pending: Vec<_> = fields
            .values()
            .copied()
            .filter(|port| self.has_product(*port))
            .collect();
        let mut seen = HashSet::new();
        while let Some(port) = pending.pop() {
            if seen.insert(port) {
                if self.is_arrow(port) {
                    return true;
                }
                if let Some(fields) = self.products.get(&port) {
                    pending.extend(fields.values().copied());
                }
            }
        }
        false
    }

    // Only the final module solution fixes a weak variable's domain.
    // Width has already removed fields absent from some producer.
    pub(in super::super) fn close_shared(&mut self) {
        let ports = Ports::new(self);
        self.weak_names.extend(ports.leaves);
        for (id, shape) in ports.shapes {
            match shape {
                Shape::Variant { .. } => {
                    self.enum_sites.entry(id).or_insert(true);
                }
                Shape::Product {
                    fields, optional, ..
                } => {
                    self.required
                        .entry(id)
                        .or_default()
                        .extend(fields.into_keys().filter(|key| !optional.contains(key)));
                }
                _ => (),
            }
        }
        self.shared = stored::Slots::default();
        self.shared_fields.clear();
    }
}

impl Ports {
    // Keep the whole origin across a forwarding chain. A later use
    // may narrow the set of fields guaranteed by a weak record.
    pub(super) fn record_source(&self, g: &Graph, mut id: Id) -> Option<Id> {
        if self.products.is_empty() {
            return None;
        }
        for _ in 0..=g.product_inputs.len() {
            if g.sealed_record_views.contains(&id) {
                return None;
            }
            if self.products.contains(&id) {
                return Some(id);
            }
            let [source] = g.product_inputs.get(&id)?.as_slice() else {
                return None;
            };
            id = *source;
        }
        None
    }
}

impl Boundary {
    pub(super) fn capture(&mut self, g: &Graph) -> Box<Captures> {
        let ports = std::mem::take(&mut self.shared);
        let values = ports
            .leaves
            .into_iter()
            .map(|id| {
                let mut input = self.read(g, id, true);
                // The captured equation x >= x | lower contributes only
                // lower. Keep the other inputs, including dependencies
                // inside constructors, but do not reopen a cycle through
                // the scalar alternative of a mixed union (§4.7, §6.5).
                let parts = match &mut input {
                    Ty::Union(parts) => parts.as_mut_slice(),
                    ty => std::slice::from_mut(ty),
                };
                for part in parts {
                    if let Ty::Output(sources, _) = part {
                        sources.retain(|&v| v != id);
                    }
                }
                (id, input, g.ports[id].upper)
            })
            .collect();
        let mut repeated = HashMap::new();
        let tails = ports
            .rows
            .into_iter()
            .map(|id| {
                let mut atoms = self.row(g, id);
                atoms.retain(|a| !matches!(a, Atom::Return(i,..) if *i == id));
                let indices = self.repeated(g, id, &atoms, None);
                if !indices.is_empty() {
                    repeated.insert(id, indices);
                }
                (id, g.contract(id).cloned(), atoms)
            })
            .collect();
        let limits = g
            .limits
            .iter()
            .filter_map(|l| {
                let mut row = self.row(g, l.row);
                // T3 already checked concrete operations. Reopen only
                // tails that can acquire new producers in this binding.
                row.retain(|a| matches!(a, Atom::Return(..)));
                (!row.is_empty()).then(|| Limit {
                    row,
                    site: l.site.clone(),
                    allowed: l.allowed.clone(),
                })
            })
            .collect();
        // §4b.1. The element is invariant for both sequence heads.
        // A list view on a read can already have widened an array's
        // head, without changing which argument has to be shared.
        let centers: PortSet = g.ordered_items().collect();
        let captured_centers = g
            .shared
            .values
            .values()
            .copied()
            .filter(|i| centers.contains(i))
            .collect();
        Box::new(Captures {
            limits,
            captured_centers,
            roots: g.shared.clone(),
            shapes: ports.shapes,
            repeated,
            values,
            tails,
        })
    }
}

impl Captures {
    // A local declaration is checked even without a use. Its enclosing
    // component must retain the weak slots of its T3 checks. Fresh
    // arguments or local dictionary requirements do not escape here.
    pub(in super::super) fn keep_limits(&self, g: &mut Graph) {
        if !self.limits.is_empty() {
            self.open(
                g,
                &mut Instance {
                    preserve_boundary: true,
                    ..Instance::default()
                },
            );
        }
    }

    pub(in super::super) fn open(&self, g: &mut Graph, instance: &mut Instance) {
        // Bind every coordinate before replaying any edges, including
        // those from a sibling callback or a mutually recursive use.
        for (&slot, &local) in &self.roots.values {
            instance.values.insert(local, g.shared_value(slot));
        }
        g.shared
            .demanded
            .extend(self.roots.demanded.iter().copied());
        g.shared.heads.extend(self.roots.heads.iter().copied());
        // Reopen the captured element itself. A fresh output port would
        // keep only its lower bound, losing a declared row's invariant
        // presence on a list copy. Bare [] still receives fresh slots.
        for &local in &self.captured_centers {
            instance.lists.insert(local, instance.values[&local]);
        }
        for (&slot, &local) in &self.roots.tails {
            instance.tails.insert(local, g.shared_tail(slot));
        }
        for (id, shape) in &self.shapes {
            let mut target = instance.values[id];
            // Distinct shapes at two sites need an ordinary shape
            // equation. Never install two heads on the same port.
            let compatible = match shape {
                Shape::Arrow { .. } => g.is_arrow(target),
                Shape::List { kind, .. } => {
                    g.has_list(target) && g.family(target).join(*kind).is_some()
                }
                Shape::Variant { head, .. } => g
                    .variants
                    .get(&target)
                    .is_some_and(|(h, _)| h.owner == head.owner),
                Shape::Product { reads: Some(_), .. } => true,
                Shape::Product { .. } => g.has_product(target),
            };
            if !compatible && !g.leaf(target) {
                let witness = g.port();
                // A captured pattern reads the existing item. A
                // captured producer sends a new value into the cell.
                if matches!(shape, Shape::Variant { demand: true, .. }) {
                    g.flow(target, witness);
                } else {
                    g.flow(witness, target);
                }
                target = witness;
            }
            match shape {
                Shape::Arrow {
                    input,
                    output,
                    latent,
                    actions,
                    called,
                } => {
                    let a = g.materialize(target);
                    if *called {
                        g.ports[target].set_needs_arrow(true);
                    }
                    instance.bind_child(g, *input, a.input);
                    instance.bind_child(g, *output, a.output);
                    instance.tails.insert(*latent, a.latent);
                    #[cfg(test)]
                    g.shared_rows.push((target, a.latent));
                    for &r in actions {
                        let row = instance.tails.intern(r, || g.row());
                        g.add_action(a.input, row);
                    }
                }
                Shape::List {
                    center,
                    kind,
                    fixed,
                    demand,
                } => {
                    let item = g.list_center(target).unwrap_or_else(|| g.port());
                    g.insert_list(target, item);
                    g.list_sites.insert(target, !*demand);
                    if *demand || instance.lists.get(id).is_some() {
                        // ArrayVariance.reopen. Restore the producer's lower
                        // bound. Only a fixed row also supplies the reverse
                        // edge, independent of the order of the uses.
                        let head = if *fixed { kind.head() } else { *kind };
                        let row = g.sequence(item, true, head);
                        g.flow(row, target);
                        if *fixed {
                            g.flow(target, row);
                        }
                    } else {
                        g.containers
                            .entry(target)
                            .and_modify(|old| {
                                *old = old.join(*kind).expect("compatible sequence heads");
                            })
                            .or_insert(*kind);
                    }
                    instance.bind_child(g, *center, item);
                    instance.lists.insert(*center, item);
                }
                Shape::Variant {
                    head,
                    item: local,
                    demand,
                    declared,
                    open_payload,
                } => {
                    if *declared {
                        g.declared_variants.insert(target);
                    }
                    let item = if let Some((_, item)) = g.variants.get(&target) {
                        *item
                    } else {
                        let item = g.port();
                        g.insert_variant(target, (head.clone(), item));
                        g.enum_sites.insert(target, !*demand);
                        item
                    };
                    if *demand && *open_payload {
                        // A captured just (a,b) under opt _ contributes a
                        // lower bound. Reusing its product as the payload
                        // would force late arguments to have that width.
                        let lower = instance.values.intern(*local, || g.port());
                        if lower != item {
                            g.structure_bound(item, lower);
                        }
                    } else {
                        instance.bind_child(g, *local, item);
                    }
                }
                Shape::Product {
                    fields,
                    required,
                    open_tuple,
                    reads,
                    optional,
                    declaration,
                } => {
                    if let Some(row) = declaration {
                        g.declared_record_presence.insert(target, row.clone());
                    }
                    let mut items = Product::new();
                    for (key, &local) in fields {
                        let address = (target, key.clone());
                        let child = if let Some(&p) = g.shared_fields.get(&address) {
                            p
                        } else {
                            let p = g.port();
                            g.shared_fields.insert(address, p);
                            p
                        };
                        instance.bind_child(g, local, child);
                        items.insert(key.clone(), child);
                    }
                    // A captured literal supplies a tuple. Only a
                    // consumer can impose that arity on other producers.
                    // At the module boundary a later use may already
                    // carry the joint lower bound of an append.
                    if *open_tuple {
                        let witness = g.port();
                        g.product(witness, items, true);
                        if instance.preserve_boundary {
                            g.alternative(witness, target);
                        } else {
                            g.flow(witness, target);
                        }
                        continue;
                    }
                    let demand = g.port();
                    g.product(
                        demand,
                        items
                            .iter()
                            .filter(|(k, _)| required.contains(*k) || optional.contains(*k))
                            .map(|(k, &v)| (k.clone(), v))
                            .collect(),
                        false,
                    );
                    if !optional.is_empty() {
                        g.optional.insert(demand, optional.clone());
                    }
                    if let Some(sites) = reads {
                        // A projection constrains its source. It never
                        // supplies a replacement missing the unread keys.
                        g.field_reads.insert(demand, sites.clone());
                        g.pending_reads.push((target, demand));
                        continue;
                    }
                    g.flow(target, demand);
                    g.declared_input(target, demand);
                    let witness = g.port();
                    // An optional field is a possible value on both sides
                    // of the reopened row. The witness cannot promise that
                    // every producer supplies it (§3b.3).
                    if !optional.is_empty() {
                        g.optional.insert(witness, optional.clone());
                    }
                    g.product(witness, items, true);
                    g.flow(witness, target);
                }
            }
        }
        for (local, grant, _) in &self.tails {
            if let Some(grant) = grant {
                g.opened.insert(instance.tails[local], grant.clone());
            }
        }
        for (local, ty, upper) in &self.values {
            let target = instance.values[local];
            if let Some(b) = upper {
                g.require(target, *b);
            }
            if let Ty::Output(inputs, b) = ty
                && inputs.is_empty()
            {
                g.supply(target, *b);
            } else {
                let source = instance.open(g, ty, true);
                g.flow(source, target);
            }
        }
        if instance.preserve_boundary {
            for limit in &self.limits {
                let row = g.row();
                instance.open_row(g, &limit.row, (row, row), &[], &[]);
                g.limits.push(Limit {
                    row,
                    site: limit.site.clone(),
                    allowed: limit.allowed.clone(),
                });
            }
        }
        for (local, _, atoms) in &self.tails {
            instance.open_row(
                g,
                atoms,
                (instance.tails[local], instance.tails[local]),
                &[],
                self.repeated.get(local).map_or(&[], AsRef::as_ref),
            );
        }
    }
}

impl Instance<'_> {
    // Two invariant list paths can meet at the same center.
    fn bind_child(&mut self, g: &mut Graph, local: Id, child: Id) {
        let other = self.values.intern(local, || child);
        g.flow(other, child);
        g.flow(child, other);
    }
}

#[test]
fn leaf_projection_ignores_rows_and_preserves_capture_order() {
    let mut g = Graph::default();
    let tail = g.row();
    g.shared.tails.insert((0, 0), tail);
    assert_eq!(Ports::leaves(&g).collect::<Vec<_>>(), Ports::new(&g).leaves);

    let a = g.port();
    let b = g.port();
    let c = g.port();
    let hidden = g.port();
    let tuple = g.port();
    g.product(
        tuple,
        [(Field::Index(0), a), (Field::Index(1), b)].into(),
        true,
    );
    let list = g.list(tuple, true);
    let tag = g.variant(
        Head {
            owner: Nominal::Enum(0),
            name: "choice".into(),
            layout: None,
        },
        list,
        true,
    );
    let latent = g.row();
    let action = g.row();
    g.add_action(tag, action);
    let arrow = g.arrow(tag, c, latent);
    // Before shape conflicts are diagnosed the arrow still wins.
    g.insert_list(arrow, hidden);
    g.shared.values.insert((0, 0), b);
    g.shared.values.insert((0, 1), arrow);
    g.shared.values.insert((0, 2), arrow);

    let full = Ports::new(&g);
    assert_eq!(full.rows, vec![tail, latent, action]);
    assert_eq!(full.leaves, vec![c, b, a]);
    assert_eq!(Ports::leaves(&g).collect::<Vec<_>>(), full.leaves);
}

#[test]
fn leaf_projection_distinguishes_empty_products_and_cycles() {
    let mut g = Graph::default();
    let x = g.port();
    let empty = g.port();
    g.product(empty, Product::new(), true);
    let cycle = g.port();
    let list = g.list(cycle, true);
    g.product(
        cycle,
        [(Field::Index(0), list), (Field::Index(1), x)].into(),
        true,
    );
    g.shared.values.insert((0, 0), empty);
    g.shared.values.insert((0, 1), list);

    let full = Ports::new(&g);
    assert_eq!(full.leaves, vec![x]);
    assert_eq!(Ports::leaves(&g).collect::<Vec<_>>(), full.leaves);
}
