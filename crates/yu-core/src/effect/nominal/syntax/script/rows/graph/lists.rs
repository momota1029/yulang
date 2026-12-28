//! §4.7, §6.5. Literal elements flow into a fresh center. Transferring
//! an existing list links centers in both directions. Only real value
//! edges identify centers, never the shared skeleton of a hidden field.
use super::*;

impl ItemCenter {
    // Lowering can know the destination even when a function is
    // still waiting for the arity of another projection. Carry fixed
    // scalar demands through boxing, including a value whose tag is
    // determined only when the image is checked. Leave any untouched.
    pub(in super::super::super) fn check_write(&self, value: &mut Data, site: &Node) -> Check<()> {
        match (self, value) {
            (Self::Fixed(bound), Data::Scalar(base, _))
                if bound.join(Bound::scalar(*base)) != *bound =>
            {
                return Err(mismatch(site));
            }
            (Self::Fixed(bound), Data::Inferred(expr, _)) => {
                *expr = Expr::Ascribe(bound.scalars, Box::new(expr.clone()));
            }
            (Self::Product(fields), Data::Tuple(values)) => {
                if fields.len() != values.len() {
                    return Err(mismatch(site));
                }
                let values = Rc::make_mut(values);
                for (key, ty) in fields {
                    let Field::Index(i) = key else {
                        return Err(mismatch(site));
                    };
                    ty.check_write(values.get_mut(*i).ok_or_else(|| mismatch(site))?, site)?;
                }
            }
            (Self::Product(fields), Data::Record(None, values)) => {
                let values = Rc::make_mut(values);
                for (key, ty) in fields {
                    let Field::Name(name) = key else {
                        return Err(mismatch(site));
                    };
                    ty.check_write(values.get_mut(name).ok_or_else(|| mismatch(site))?, site)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn read(ty: &Ty, in_column: bool, cell: Option<(&Graph, &PortSet)>) -> Option<Self> {
        match ty {
            Ty::Top if !in_column => Some(Self::Any),
            // Only a closed sequence can be shared across graphs. Its
            // constructor remains significant even inside another row.
            Ty::List(id, item, _, ListHead::Known(kind @ (Container::List | Container::Array))) => {
                // A list field in a mutable product owns its own storage.
                // Reuse the projection of a standalone list of these rows.
                if let Some((g, products)) = cell
                    && products.contains(id)
                {
                    let paths = g.product_paths(*id, products)?;
                    let row = Rc::new(Self::read(item, false, None)?);
                    return Some(Self::ProductList(*kind, row, paths));
                }
                let element = if !in_column && matches!(item.as_ref(), Ty::Top) {
                    Self::Any
                } else {
                    // A nested sequence in a cell is selected before
                    // opening its item. Preserve the inner projection.
                    let nested = cell.filter(|_| matches!(item.as_ref(), Ty::List(..)));
                    Self::read(item, nested.is_none(), nested)?
                };
                Some(Self::List(*kind, Rc::new(element)))
            }
            Ty::Output(vars, b) if vars.is_empty() && *b != Bound::NEVER => Some(Self::Fixed(*b)),
            Ty::Product(fields, layout)
                if !layout.open && layout.optional.is_empty() && layout.spread.is_none() =>
            {
                Some(Self::Product(
                    fields
                        .iter()
                        .map(|(k, v)| Some((k.clone(), Self::read(v, in_column, cell)?)))
                        .collect::<Option<_>>()?,
                ))
            }
            _ => None,
        }
    }

    pub(in super::super::super) fn column_shape(&self) -> Option<RowShape> {
        Some(match self {
            Self::Any | Self::ProductList(..) => return None,
            Self::Fixed(Bound::UNIT) => RowShape::Unit,
            Self::Fixed(b) if !b.unit && !b.range => RowShape::Leaf,
            Self::Fixed(_) => return None,
            Self::List(_, item) => RowShape::List(Rc::new(item.column_shape()?)),
            Self::Product(fields) if product::tuple(fields) => RowShape::Tuple(
                fields
                    .values()
                    .map(Self::column_shape)
                    .collect::<Option<_>>()?,
            ),
            Self::Product(fields) => RowShape::Record(
                None,
                fields
                    .iter()
                    .map(|(key, field)| {
                        let Field::Name(name) = key else { return None };
                        Some((name.clone(), field.column_shape()?))
                    })
                    .collect::<Option<_>>()?,
            ),
        })
    }

    pub(in super::super) fn bind(&self, g: &mut Graph) -> Id {
        let id = g.port();
        match self {
            Self::Any => g.annotate_top(id),
            Self::Fixed(b) => g.annotate(id, *b),
            Self::List(kind, element) | Self::ProductList(kind, element, _) => {
                let item = element.bind(g);
                g.bind_list(id, item, true);
                g.containers.insert(id, *kind);
            }
            Self::Product(fields) => {
                let fields = fields.iter().map(|(k, v)| (k.clone(), v.bind(g))).collect();
                g.product(id, fields, false);
            }
        }
        id
    }
}

impl AnyPosition {
    pub(in super::super) fn bind_item(&self, g: &mut Graph) -> Option<Id> {
        Some(match self {
            Self::Item => ItemCenter::Any.bind(g),
            Self::ProductFields { center, .. } => center.as_ref()?.bind(g),
            Self::ListElement { kind, element } => {
                let inner = element.bind_item(g)?;
                g.sequence(inner, true, *kind)
            }
        })
    }
}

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
    pub(in super::super) fn literal_center(&mut self) -> Id {
        let id = self.port();
        self.ports[id].literal_center = true;
        id
    }

    pub(super) fn literal_centers(&self) -> PortSet {
        self.containers
            .iter()
            .filter_map(|(&id, &kind)| {
                let center = *self.lists.get(&id)?;
                (kind == Container::Literal
                    && self.ports[center].literal_center
                    && self.free_leaf(center))
                .then_some(center)
            })
            .collect()
    }

    // §4b.1, §6.5. Elements and branch arms contribute lower bounds.
    // Resolve positive any on either side of the join before imposing
    // a sibling's structural shape on those bounds.
    pub(super) fn resolve_top_joins(&mut self) {
        let mut centers = self.literal_centers();
        centers.extend(
            self.covariant_joins
                .iter()
                .copied()
                .filter(|&id| self.free_leaf(id)),
        );
        while !centers.is_empty() && self.pending.iter().any(|(_, to)| centers.contains(to)) {
            let mut probe = self.snapshot();
            probe.pending.retain(|(_, to)| !centers.contains(to));
            let mut width = width::Width::new(&mut probe);
            if probe.align_products(&mut width, None) != Some(true) || !probe.propagate_top() {
                return;
            }
            // A join of lists equates their invariant element centers.
            // Restore those edges before looking inside the literals,
            // so either arm can supply the other one's any demand.
            // A declared top at the join accepts the whole value and
            // must not inherit the list shape of a replacement.
            let mut lists: PortSet = centers
                .intersection(&self.covariant_joins)
                .filter(|&&id| !probe.ports[id].top)
                .copied()
                .collect();
            for &(from, to) in &self.pending {
                if !probe.lists.contains_key(&from) {
                    lists.remove(&to);
                }
            }
            if !lists.is_empty() {
                centers.retain(|id| !lists.contains(id));
                continue;
            }
            self.join_input_tops(&centers, &mut probe);
            self.apply_literal_tops(&centers, &probe);
            // An outer list demand exposes its inner demand only when
            // linked to its elements. Restore each such group once.
            let before = centers.len();
            centers.retain(|&id| probe.leaf(id) && !probe.ports[id].top);
            if centers.len() == before {
                return;
            }
        }
    }

    // After the cut, an indexed read or fold can resolve its own
    // element independently of the other inputs. Follow positive
    // product fields only. A list center is invariant and an arrow
    // input would reverse the direction of the bound.
    fn join_input_tops(&self, centers: &PortSet, probe: &mut Graph) {
        let mut inputs = PortMap::<ProductLinks>::default();
        for &(from, to) in &self.pending {
            if centers.contains(&to) {
                inputs.entry(to).or_default().push(from);
            }
        }
        let marked =
            probe.top_products(inputs.values().flatten().copied(), |id| probe.ports[id].top);
        let mut work: Vec<_> = inputs.into_iter().collect();
        let mut remaining = TREE_LIMIT;
        while let Some((to, sources)) = work.pop() {
            if probe.ports[to].top {
                continue;
            }
            if sources.iter().any(|&id| probe.ports[id].top) {
                if probe.free_leaf(to) {
                    probe.annotate_top(to);
                }
                continue;
            }
            let Some(&root) = sources.iter().find(|id| marked.contains(id)) else {
                continue;
            };
            // A product path needs a common skeleton. Leave width and
            // arity differences to the ordinary product solver.
            let fields = probe.products[&root].clone();
            if fields.len() > remaining
                || !sources.iter().all(|id| {
                    probe
                        .products
                        .get(id)
                        .is_some_and(|other| other.keys().eq(fields.keys()))
                })
            {
                continue;
            }
            remaining -= fields.len();
            if probe.free_leaf(to) {
                let fresh = fields
                    .keys()
                    .map(|key| (key.clone(), probe.port()))
                    .collect();
                probe.product(to, fresh, false);
            }
            if let Some(dest) = probe.products.get(&to) {
                for (key, &child) in dest {
                    if fields.contains_key(key) {
                        let from = sources.iter().map(|s| probe.products[s][key]).collect();
                        work.push((child, from));
                    }
                }
            }
        }
    }

    pub(super) fn apply_literal_tops(&mut self, centers: &PortSet, probe: &Self) {
        let marked = probe.top_products(centers.iter().copied(), |id| probe.ports[id].top);
        for &id in centers {
            if probe.ports[id].top {
                self.annotate_top(id);
            }
        }
        // Port numbers allocated by the probe are private to it. Copy
        // only the needed product skeleton and leave sibling slots free
        // for the real solver to check in both directions.
        let mut slots: PortMap<_> = centers.intersection(&marked).map(|&id| (id, id)).collect();
        let mut visit: Vec<_> = slots.keys().copied().collect();
        while let Some(id) = visit.pop() {
            let fields = probe.products[&id]
                .iter()
                .map(|(key, &child)| {
                    let field = if marked.contains(&child) {
                        *slots.entry(child).or_insert_with(|| {
                            visit.push(child);
                            self.port()
                        })
                    } else {
                        let slot = self.port();
                        if probe.ports[child].top {
                            self.annotate_top(slot);
                        }
                        slot
                    };
                    (key.clone(), field)
                })
                .collect();
            self.product(slots[&id], fields, false);
        }
        self.pending
            .retain(|&(_, to)| !(centers.contains(&to) && self.ports[to].top));
    }

    fn top_products(
        &self,
        roots: impl Iterator<Item = Id>,
        marked_field: impl Fn(Id) -> bool,
    ) -> PortSet {
        // Find paths from a fresh center to a demanded top field. Limit
        // this walk to products: it cannot cross a function input or an
        // invariant container. Shared subgraphs need only one visit.
        let mut parents = PortMap::<ProductLinks>::default();
        let mut visit = Vec::new();
        for id in roots {
            if self.products.contains_key(&id) {
                parents.entry(id).or_insert_with(|| {
                    visit.push(id);
                    ProductLinks::new()
                });
            }
        }
        let mut tops = Vec::new();
        while let Some(id) = visit.pop() {
            for &child in self.products[&id].values() {
                if marked_field(child) {
                    tops.push(id);
                } else if self.products.contains_key(&child) {
                    parents
                        .entry(child)
                        .or_insert_with(|| {
                            visit.push(child);
                            ProductLinks::new()
                        })
                        .push(id);
                }
            }
        }
        let mut marked = PortSet::default();
        while let Some(id) = tops.pop() {
            if marked.insert(id) {
                tops.extend_from_slice(&parents[&id]);
            }
        }

        marked
    }

    // A solved list of any is a concrete field. Its payload can vary,
    // but the field itself must still satisfy the list constraints.
    fn list_of_top(&self, id: Id) -> bool {
        self.lists
            .get(&id)
            .is_some_and(|&child| self.ports[child].top)
    }

    pub(in super::super) fn solve_product_position(&mut self, id: Id) -> Option<AnyPosition> {
        if !self.has_top || !self.solve()? {
            return None;
        }
        let products = self.top_products(std::iter::once(id), |i| {
            self.ports[i].top || self.list_of_top(i)
        });
        if !products.contains(&id) {
            return None;
        }
        self.top_paths(id, &products).filter(AnyPosition::closed)
    }

    // Carry field names and tuple positions, never this graph's ports,
    // to the reader of a structural list. Bound shared path expansion.
    fn product_paths(&self, root: Id, products: &PortSet) -> Option<Rc<[AnyPath]>> {
        let mut remaining = TREE_LIMIT;
        let mut work = vec![(root, Vec::new())];
        let mut paths = Vec::new();
        while let Some((id, path)) = work.pop() {
            for (key, &child) in &self.products[&id] {
                let list_element = !self.ports[child].top && self.list_of_top(child);
                if !self.ports[child].top && !list_element && !products.contains(&child) {
                    continue;
                }
                remaining = remaining.checked_sub(1)?;
                let mut next = path.clone();
                next.push(key.clone());
                if self.ports[child].top || list_element {
                    paths.push(AnyPath {
                        keys: next,
                        list_element,
                    });
                } else {
                    work.push((child, next));
                }
            }
        }
        Some(paths.into())
    }

    fn top_paths(&self, root: Id, products: &PortSet) -> Option<AnyPosition> {
        Some(AnyPosition::ProductFields {
            paths: self.product_paths(root, products)?,
            center: self.item_center(root, None),
        })
    }

    fn item_center(&self, root: Id, cell: Option<&PortSet>) -> Option<Rc<ItemCenter>> {
        let types = self.selection_types(&[root])?;
        ItemCenter::read(types.first()?, false, cell.map(|products| (self, products))).map(Rc::new)
    }

    fn list_tail(&self, mut item: Id) -> (Id, Vec<Container>) {
        let mut kinds = Vec::new();
        while !self.ports[item].top && kinds.len() < 128 {
            let Some(&child) = self.lists.get(&item) else {
                break;
            };
            let kind = self.family(item);
            if matches!(kind, Container::Matrix | Container::Vector) {
                break;
            }
            kinds.push(kind);
            item = child;
        }
        (item, kinds)
    }

    // Only a solved invariant center licenses heterogeneous storage.
    // Seeing an unrelated any elsewhere in the file is insufficient.
    pub(in super::super) fn take_top_lists(&mut self) -> Vec<(Node, AnyPosition)> {
        let mut sites = std::mem::take(&mut self.top_lists);
        if !self.has_top {
            self.list_constructions.clear();
            return sites;
        }
        // A list of lists must re-open the inner list with its own
        // projection. Stop at the first non-list or opaque item. Use
        // the column projection depth bound for cyclic or deep graphs.
        let mut cells = Vec::new();
        let mut chains = Vec::new();
        for (node, id) in std::mem::take(&mut self.list_constructions) {
            // A binding can inherit any from another location. Only the
            // solved type warrants an opaque cell, never a runtime tag.
            if node.kind() == K::IdentifierPattern {
                if self.ports[id].top {
                    self.top_cells.push((node, Rc::new(ItemCenter::Any)));
                    continue;
                }
                if self.products.contains_key(&id) {
                    cells.push((node, id));
                    continue;
                }
            }
            let Some(item) = self.lists.get(&id).copied() else {
                continue;
            };
            let (item, kinds) = self.list_tail(item);
            chains.push((node, item, kinds));
        }
        let is_top = |id: Id| self.ports[id].top || self.list_of_top(id);
        let products = if cells.is_empty() {
            self.top_products(chains.iter().map(|(_, item, _)| *item), is_top)
        } else {
            self.top_products(self.lists.values().copied(), is_top)
        };
        // A product location can hold a projected list independently
        // of its other fields. Do not propagate a field path through
        // the list boundary into its elements.
        let dynamic = self.top_products(cells.iter().map(|(_, id)| *id), |id| {
            self.ports[id].top
                || self.lists.get(&id).is_some_and(|&item| {
                    let (leaf, _) = self.list_tail(item);
                    self.ports[leaf].top || products.contains(&leaf)
                })
        });
        for (node, id) in cells {
            if dynamic.contains(&id)
                && let Some(fields) = self.item_center(id, Some(&products))
            {
                self.top_cells.push((node, fields));
            }
        }
        for (node, item, kinds) in chains {
            let mut top = if self.ports[item].top {
                AnyPosition::Item
            } else if products.contains(&item)
                && let Some(fields) = self.top_paths(item, &products)
            {
                fields
            } else {
                continue;
            };
            for kind in kinds.into_iter().rev() {
                top = AnyPosition::ListElement {
                    kind,
                    element: Rc::new(top),
                };
            }
            sites.push((node, top));
        }
        sites
    }

    pub fn empty_site(&mut self, id: Id, node: &Node) {
        if self.ports[id].result == ResultKind::Empty {
            self.column_site(node, id, None, None);
        }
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
                } else if let Some((head, _)) = shapes.variant(source)
                    && head.layout.as_ref().is_some_and(|l| l.fold.is_some())
                {
                    self.project_fold(source, head.clone(), item)?;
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
            if self.ports.len() != shapes.len() {
                // A compound associated item can introduce fresh slots.
                // Reclose after the complete wave, including prior demands.
                *shapes = self.initial_shapes();
                shapes.close_stream(self.pending.iter().copied(), &self.spreads)?;
            } else if equations.is_empty() {
                break;
            } else {
                shapes.close(equations, &self.spreads)?;
            }
        }
        Some(())
    }

    // A concrete first input does not determine a keyed dictionary.
    // A scheme may retain a closed scalar while the key stays open.
    pub(super) fn fixed_receiver(&self, lower: Bound, key: Option<&Selector>) -> bool {
        let Some(selector) = key else { return false };
        let role = selector.role_id();
        lower
            .scalars
            .sole_atom()
            .is_some_and(|b| lower == Bound::scalar(b) && self.scalar_methods.has_receiver(b, role))
    }

    // §6.2, Qualified.unique_exact. A missing implementation on a
    // closed receiver is an error even if the function is never used.
    // Only a concrete producer can close the demand, never an upper bound.
    pub(super) fn resolve_scalar_elements(&mut self) -> Option<bool> {
        // A later instantiation cannot replace an Index dictionary with
        // an unrelated structural field of the same name (§6.4).
        for (source, key, _) in &mut self.elements {
            let Some(selector) = key else { continue };
            if self.products.contains_key(source) || self.ports[*source].arrow.is_some() {
                return Some(false);
            }
            // A nominal argument carries its layout. Once its shape is
            // known, a binary method needs no scalar dispatch site in
            // the stored interface. Unary sites also own diagnostics.
            if selector.unary().is_none() && self.variants.contains_key(&selector.port) {
                selector.member = None;
            }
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
                if !open
                    && lower != Bound::NEVER
                    && !lower.scalars.contains(Base::Str)
                    && !self.fixed_receiver(lower, key.as_ref())
                {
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

    pub(in super::super) fn list_center(&self, id: Id) -> Option<Id> {
        self.lists.get(&id).copied()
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

    pub fn pin_list_annotation(&mut self, d: &Driver<'_>, id: Id, item: Bound, site: &Node) {
        self.pin_list(id, item, false);
        self.demand_site(d, self.lists[&id], item, site, OriginKind::TypeAnnotation);
    }
}

#[derive(Default)]
pub(super) struct Centers {
    parent: PortMap<Id>,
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
