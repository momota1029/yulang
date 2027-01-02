//! §4.7, §6.5. Literal elements flow into a fresh center. Transferring
//! an existing list links centers in both directions. Only real value
//! edges identify centers, never the shared skeleton of a hidden field.
use super::*;

mod centers;
#[cfg(test)]
mod declarations;
mod elements;

#[derive(Clone, Copy)]
pub(super) enum ListRead {
    Item,
    Slice,
    Indices(Id),
}

impl ListRead {
    pub(super) fn resolve(
        key: Option<&Selector>,
        shapes: &mut shape::Classes,
        ranges: &PortSet,
    ) -> Self {
        match key {
            Some(k) if ranges.contains(&k.port) => Self::Slice,
            Some(k) => {
                let root = shapes.root(k.port);
                shapes.list(root).map_or(Self::Item, Self::Indices)
            }
            None => Self::Item,
        }
    }

    pub(super) fn output(self, source: Id, element: Id) -> Id {
        match self {
            Self::Item => element,
            Self::Slice | Self::Indices(_) => source,
        }
    }
}

impl Scheme {
    pub(in super::super::super) fn returns_any_list(&self, arity: usize) -> bool {
        matches!(self.after_inputs(arity), Some(Ty::List(_, item, _, ListHead::Known(kind, _)))
            if !kind.numeric() && matches!(item.as_ref(), Ty::Top))
    }
}

impl ItemCenter {
    pub(in super::super::super) fn scalar_target(&self) -> Option<Base> {
        match self {
            Self::Fixed(b) if !b.unit && !b.range => b.scalars.sole_atom(),
            _ => None,
        }
    }

    // A missing optional field supplies no expression to allocate
    // registers from. Use its closed type only to choose the slots.
    // Nothing from this template is observable on the absent path.
    pub(in super::super::super) fn inactive_item(
        &self,
        d: &mut Driver<'_>,
        site: &Node,
    ) -> Check<Data> {
        Ok(match self {
            Self::Any | Self::Union(_) | Self::Fixed(Bound::UNIT) => Data::unit(),
            Self::Opt(owner, _) => {
                let [_, nil] = d
                    .lib
                    .option_tags()
                    .filter(|[_, k]| k.owner == *owner)
                    .ok_or_else(|| mismatch(site))?;
                Data::Symbol(Tag::Enum(nil), None)
            }
            Self::Fixed(b) => Data::literal(Driver::filler(
                b.scalars.sole_atom().ok_or_else(|| unsupported(site))?,
            )),
            Self::List(_, item) => match item.column_shape() {
                Some(tree) if tree != RowShape::Leaf => d.empty_columns(tree),
                _ => Data::Sequence(d.pack(Vec::new(), site)?),
            },
            Self::Product(fields, _) if product::tuple(fields) => Data::Tuple(
                fields
                    .values()
                    .map(|ty| ty.inactive_item(d, site))
                    .collect::<Check<_>>()?,
            ),
            Self::Product(fields, _) => {
                let mut values = Fields::with_capacity(fields.len());
                for (key, ty) in fields {
                    let Field::Name(name) = key else {
                        return Err(mismatch(site));
                    };
                    values.insert(name.clone(), ty.inactive_item(d, site)?);
                }
                Data::Record(None, Rc::new(values))
            }
        })
    }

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
            (Self::Product(fields, _), Data::Tuple(values)) => {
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
            (Self::Product(fields, optional), Data::Record(None, values)) => {
                let values = Rc::make_mut(values);
                for (key, ty) in fields {
                    let Field::Name(name) = key else {
                        return Err(mismatch(site));
                    };
                    let Some(value) = values.get_mut(name) else {
                        if optional.contains(key) {
                            continue;
                        }
                        return Err(mismatch(site));
                    };
                    match value {
                        Data::Optional(pair) if optional.contains(key) => {
                            ty.check_write(&mut Rc::make_mut(pair).1, site)?;
                        }
                        value => ty.check_write(value, site)?,
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    // The last parameter of a mapper can occur at several depths
    // in its result. Substitute a closed item only for that exact
    // dependency. A join or an independent variable stays unresolved.
    pub(super) fn read(
        ty: &Ty,
        input: Option<(Id, &AnyPosition)>,
        option: Option<usize>,
    ) -> Option<Self> {
        Self::layout(ty, option, false, &|vars, b| {
            if let Some((id, position)) = input
                && super::columns::layout_input(vars, b) == Some(id)
            {
                return position.center();
            }
            (vars.is_empty() && b != Bound::NEVER).then_some(Self::Fixed(b))
        })
    }
}

impl ItemLeaf for Bound {
    fn shape(&self) -> Option<RowShape> {
        match *self {
            Bound::UNIT => Some(RowShape::Unit),
            b if !b.unit && !b.range => Some(RowShape::Leaf),
            _ => None,
        }
    }
    fn opaque(parts: Option<&Rc<[ItemCenter]>>) -> AnyPosition {
        match parts {
            Some(parts) => AnyPosition::Alternatives(Some(parts.clone())),
            None => AnyPosition::Item,
        }
    }
    fn product(center: Rc<ItemCenter>) -> ProductLayout {
        ProductLayout::Solved(center)
    }
}

impl ItemLeaf for RowShape {
    fn shape(&self) -> Option<RowShape> {
        Some(self.clone())
    }
    fn opaque(_: Option<&Rc<[ItemCenter<Self>]>>) -> AnyPosition {
        AnyPosition::Alternatives(None)
    }
    fn product(center: Rc<ItemCenter<Self>>) -> ProductLayout {
        ProductLayout::Open(center)
    }
}

impl Ty {
    // A user enum and all its leading prelude options travel as
    // one tagged value. An option above a list still owns its tag.
    fn stored_tag(&self, option: Option<usize>) -> bool {
        let mut ty = self;
        while let Ty::Enum(head, item) = ty {
            match head.owner {
                Nominal::Enum(id) if Some(id) == option => ty = item,
                _ => return head.list_input_payload(),
            }
        }
        false
    }

    pub(super) fn has_stored_tag(&self, option: Option<usize>) -> bool {
        match self {
            Self::Product(fields, _) => fields.values().any(|p| p.has_stored_tag(option)),
            Self::List(_, item, ..) => item.has_stored_tag(option),
            Self::Enum(head, item) if matches!(head.owner, Nominal::Enum(id) if Some(id)==option) => {
                item.has_stored_tag(option)
            }
            _ => self.stored_tag(option),
        }
    }
}

impl<L: ItemLeaf> ItemCenter<L> {
    pub(super) fn layout(
        ty: &Ty,
        option: Option<usize>,
        open: bool,
        output: &impl Fn(&[Id], Bound) -> Option<Self>,
    ) -> Option<Self>
    where
        L: PartialEq,
    {
        let read = |ty: &Ty| Self::layout(ty, option, open, output);
        match ty {
            Ty::Top => Some(Self::Any),
            Ty::Union(members) => {
                // Several rows can refer to the very same invariant
                // sequence. Avoid a tag around repeated views only if
                // their heads, centers and actual layouts all agree.
                let key = |ty: &Ty| match ty {
                    Ty::List(id, _, upper, ListHead::Known(kind, origin)) => {
                        Some((*id, *upper, *kind, *origin))
                    }
                    _ => None,
                };
                let repeated = members
                    .first()
                    .and_then(key)
                    .is_some_and(|k| members[1..].iter().all(|ty| key(ty) == Some(k)));
                if open && !repeated {
                    return Some(Self::Any);
                }
                let Some(mut rows) = members.iter().map(read).collect::<Option<Vec<_>>>() else {
                    return open.then_some(Self::Any);
                };
                if repeated && rows.windows(2).all(|w| w[0] == w[1]) {
                    rows.pop()
                } else if open {
                    Some(Self::Any)
                } else {
                    Some(Self::Union(rows.into()))
                }
            }
            // Only the open layout is an encoding. The type of the
            // stored value still carries its declared constructor.
            Ty::Enum(..) if open && ty.stored_tag(option) => Some(Self::Any),
            Ty::Enum(head, item)
                if let Nominal::Enum(id) = head.owner
                    && option == Some(id) =>
            {
                Some(Self::Opt(id, Rc::new(read(item)?)))
            }
            Ty::Output(vars, b) => output(vars, *b),
            // The literal head is an array lower bound. Retain that
            // direction without introducing a new array requirement.
            Ty::List(_, item, _, ListHead::Known(kind, _)) if !kind.numeric() => {
                Some(Self::List(*kind, Rc::new(read(item)?)))
            }
            Ty::Product(fields, layout) if !layout.open && layout.spread.is_none() => {
                Some(Self::Product(
                    fields
                        .iter()
                        .map(|(k, v)| Some((k.clone(), read(v)?)))
                        .collect::<Option<_>>()?,
                    layout.optional.clone(),
                ))
            }
            _ => None,
        }
    }

    // A solved center has already passed the depth and tree budget
    // of selection_types. Keep an independent projection at every list
    // boundary, including those reached through tuple or record fields.
    pub(in super::super::super) fn position(self: &Rc<Self>) -> Option<AnyPosition> {
        if !matches!(self.as_ref(), Self::Product(..)) {
            return self.field_position();
        }
        let mut paths = Vec::new();
        self.collect_fields(&mut Vec::new(), &mut paths);
        (!paths.is_empty()).then(|| AnyPosition::ProductFields {
            paths: paths.into(),
            layout: L::product(self.clone()),
        })
    }

    fn field_position(&self) -> Option<AnyPosition> {
        match self {
            Self::Any => Some(L::opaque(None)),
            Self::Union(parts) => Some(L::opaque(Some(parts))),
            Self::Opt(owner, item) => Some(AnyPosition::OptionPayload {
                owner: *owner,
                payload: Rc::new(item.position()?),
            }),
            Self::List(kind, item) => Some(AnyPosition::ListElement {
                kind: *kind,
                element: Rc::new(item.position()?),
            }),
            Self::Fixed(_) | Self::Product(..) => None,
        }
    }

    fn collect_fields(&self, keys: &mut Vec<(Field, bool)>, paths: &mut Vec<AnyPath>) {
        if let Self::Product(fields, optional) = self {
            for (key, child) in fields {
                keys.push((key.clone(), optional.contains(key)));
                child.collect_fields(keys, paths);
                keys.pop();
            }
        } else if let Some(position) = self.field_position() {
            paths.push(AnyPath {
                keys: keys.clone(),
                position,
            });
        }
    }

    pub(in super::super::super) fn column_shape(&self) -> Option<RowShape> {
        Some(match self {
            Self::Any | Self::Union(_) => return None,
            Self::Opt(_, item) => RowShape::Opt(Rc::new(item.column_shape()?)),
            Self::Fixed(b) => b.shape()?,
            Self::List(_, item) => RowShape::List(Rc::new(item.column_shape()?)),
            Self::Product(fields, _) if product::tuple(fields) => RowShape::Tuple(
                fields
                    .values()
                    .map(Self::column_shape)
                    .collect::<Option<_>>()?,
            ),
            Self::Product(fields, optional) => RowShape::Record(
                None,
                fields
                    .iter()
                    .map(|(key, field)| {
                        let Field::Name(name) = key else { return None };
                        let shape = field.column_shape()?;
                        Some((
                            name.clone(),
                            if optional.contains(key) {
                                RowShape::OptionalField(Rc::new(shape))
                            } else {
                                shape
                            },
                        ))
                    })
                    .collect::<Option<_>>()?,
            ),
        })
    }
}
impl ItemCenter {
    pub(in super::super) fn bind(&self, g: &mut Graph) -> Id {
        self.bind_at(g, false)
    }

    fn bind_at(&self, g: &mut Graph, invariant: bool) -> Id {
        let id = g.port();
        self.bind_to(g, id, invariant);
        id
    }

    fn bind_to(&self, g: &mut Graph, id: Id, invariant: bool) {
        match self {
            Self::Any => g.annotate_top(id),
            Self::Union(parts) => {
                for part in parts.iter() {
                    let value = part.bind_at(g, invariant);
                    if matches!(part, Self::Product(..)) {
                        g.provided.insert(value);
                    }
                    g.alternative(value, id);
                }
            }
            Self::Opt(owner, payload) => {
                let item = payload.bind_at(g, invariant);
                g.annotate_variant(
                    id,
                    Head {
                        owner: Nominal::Enum(*owner),
                        name: "opt".into(),
                        layout: None,
                    },
                    item,
                );
            }
            Self::Fixed(b) => g.annotate(id, *b),
            Self::List(kind, element) => {
                let item = element.bind_at(g, true);
                // This is the closed type of the location. A write
                // must supply a list even under an optional field.
                g.bind_list(id, item, false);
                g.containers.insert(id, *kind);
            }
            Self::Product(fields, optional) => {
                let fields = fields
                    .iter()
                    .map(|(k, v)| (k.clone(), v.bind_at(g, invariant)))
                    .collect();
                if !optional.is_empty() {
                    g.optional.insert(id, optional.clone());
                }
                // A copied list reopens with exactly the same item
                // fields, including the flags for optional values.
                if invariant {
                    g.record_presence(id, &fields);
                }
                g.product(id, fields, false);
            }
        }
    }
}

impl AnyPosition {
    pub(in super::super::super) fn center(&self) -> Option<ItemCenter> {
        Some(match self {
            Self::Item => ItemCenter::Any,
            Self::Alternatives(parts) => ItemCenter::Union(parts.clone()?),
            Self::OptionPayload { owner, payload } => {
                ItemCenter::Opt(*owner, Rc::new(payload.center()?))
            }
            Self::ProductFields {
                layout: ProductLayout::Solved(center),
                ..
            } => center.as_ref().clone(),
            Self::ProductFields { .. } => return None,
            Self::ListElement { kind, element } => {
                ItemCenter::List(*kind, Rc::new(element.center()?))
            }
        })
    }

    pub(in super::super) fn bind_item(&self, g: &mut Graph) -> Option<Id> {
        Some(match self {
            Self::Item => ItemCenter::Any.bind(g),
            Self::Alternatives(_) | Self::OptionPayload { .. } => self.center()?.bind_at(g, true),
            Self::ProductFields {
                layout: ProductLayout::Solved(center),
                ..
            } => center.bind_at(g, true),
            Self::ProductFields { .. } => return None,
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
        self.ports[id].set_literal_center(true);
        self.ports[id].item_origin = ItemOrigin::Construction;
        id
    }

    pub(in super::super) fn reopen_item(&mut self, id: Id, origin: ItemOrigin, fresh: bool) {
        let source = &mut self.ports[id].item_origin;
        *source = (*source).max(origin);
        if fresh && *source == ItemOrigin::Construction {
            self.note_branch_join(id);
        }
    }

    pub(super) fn literal_centers(&self) -> PortSet {
        self.containers
            .iter()
            .filter_map(|(&id, &kind)| {
                let center = self.list_center(id)?;
                (kind == Container::Literal
                    && self.ports[center].literal_center()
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
                .values()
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
                .iter()
                .filter(|&&id| self.branch_join(id) && !probe.ports[id].top())
                .copied()
                .collect();
            for &(from, to) in &self.pending {
                if !probe.has_list(from) {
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
            centers.retain(|&id| probe.leaf(id) && !probe.ports[id].top());
            if centers.len() == before {
                return;
            }
        }
    }

    // After the cut, an indexed read or fold can resolve its own
    // element independently of the other inputs. Follow positive
    // product fields and option payloads. A list center is invariant
    // and an arrow input would reverse the direction of the bound.
    fn join_input_tops(&self, centers: &PortSet, probe: &mut Graph) {
        let mut inputs = joins::JoinMap::<ProductLinks>::default();
        for &(from, to) in &self.pending {
            if centers.contains(&to) {
                inputs.entry(self.join_key(to)).or_default().push(from);
            }
        }
        let marked = probe.top_paths_from(inputs.values().flatten().copied(), false);
        let mut work: Vec<_> = inputs.into_iter().map(|(k, v)| (k.port, v)).collect();
        let mut remaining = TREE_LIMIT;
        while let Some((to, sources)) = work.pop() {
            if probe.ports[to].top() {
                continue;
            }
            if sources.iter().any(|&id| probe.ports[id].top()) {
                if probe.free_leaf(to) {
                    probe.annotate_top(to);
                }
                continue;
            }
            let Some(&root) = sources.iter().find(|id| marked.contains(id)) else {
                continue;
            };
            if let Some((head, _)) = probe.variants.get(&root).cloned() {
                if remaining == 0
                    || !sources.iter().all(|id| {
                        probe
                            .variants
                            .get(id)
                            .is_some_and(|(h, _)| h.owner == head.owner)
                    })
                {
                    continue;
                }
                remaining -= 1;
                if probe.free_leaf(to) {
                    let arg = probe.port();
                    probe.annotate_variant(to, head.clone(), arg);
                }
                if let Some((other, out)) = probe.variants.get(&to)
                    && head.owner == other.owner
                {
                    work.push((*out, sources.iter().map(|s| probe.variants[s].1).collect()));
                }
                continue;
            }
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

    // Empty lists can occur inside calls. A cell gives the result a
    // single instance, including the case of a named empty producer.
    pub(super) fn construction_centers(&self) -> PortSet {
        let Some(i) = self.inferred_cell else {
            return self.literal_centers();
        };
        let value = self.list_constructions[i].1;
        self.list_pairs()
            .filter_map(|(id, item)| {
                let p = &self.ports[item];
                let candidate = id == value
                    || self.ports[id].result == ResultKind::Empty
                    || p.literal_center() && self.containers.get(&id) == Some(&Container::Literal);
                (candidate && !p.top() && self.free_leaf(item)).then_some(item)
            })
            .collect()
    }

    // A re-opened function can already expose the item structure
    // without fixing its fields. Its existing shape has to be checked
    // against the consumer rather than replaced with a fresh skeleton.
    pub(super) fn structured_cell(&self) -> bool {
        self.inferred_cell
            .and_then(|i| self.list_center(self.list_constructions[i].1))
            .is_some_and(|item| {
                !self.declared_record_presence.contains_key(&item)
                    && (self.has_product(item) || self.has_list(item))
            })
    }

    // Follow the same producers as scalar dictionary selection. A
    // method on an unrelated value cannot fix this cell's weak element.
    fn role_uses(&self, item: Id) -> bool {
        let Some(inputs) = self.cell_role_inputs.as_ref().filter(|s| !s.is_empty()) else {
            return false;
        };
        let mut seen = PortSet::default();
        let mut todo: Vec<_> = inputs.iter().copied().collect();
        while let Some(i) = todo.pop() {
            if seen.insert(i) {
                todo.extend_from_slice(&self.before[i]);
            }
        }
        let mut checked = PortSet::default();
        todo.push(item);
        while let Some(i) = todo.pop() {
            if seen.contains(&i) {
                return true;
            }
            if !self.ports[i].top() && checked.insert(i) {
                todo.extend(self.list_center(i));
                if let Some(fields) = self.products.get(&i) {
                    todo.extend(fields.values());
                }
            }
        }
        false
    }

    // §4b.1, §6.5. Carry over a solved scalar representation only
    // for a numeric conversion or dictionary use. A scalar ceiling
    // supplies no evidence. A declared product also decides the layout
    // when the first rows omit a field.
    pub(super) fn restore_cell_row(&mut self, d: &Driver<'_>, centers: &mut PortSet, probe: &Self) {
        let Some(i) = self.inferred_cell else { return };
        let result = self.list_constructions[i].1;
        let Some(item) = probe.list_center(result) else {
            return;
        };
        // A call can return one of its arguments. The consumer's
        // declaration may have become the representative in the
        // probe, so recover a shared construction by its list head.
        let open = centers.get(&item).copied().or_else(|| {
            self.list_pairs()
                .filter_map(|(id, slot)| {
                    (centers.contains(&slot) && probe.list_center(id) == Some(item)).then_some(slot)
                })
                .min()
        });
        if self.has_list(result) && open.is_none() && !self.structured_cell() {
            return;
        }
        let (leaf, _) = probe.list_tail(item);
        let role = probe.role_uses(item);
        let solved = if probe.ports[item].top() {
            Rc::new(ItemCenter::Any)
        } else if probe.leaf(item)
            && let Some(key) = probe.fixed_scalar_reader(std::iter::empty())(item)
            && (matches!(key, Base::Float | Base::Rat) || role)
        {
            Rc::new(ItemCenter::Fixed(Bound::scalar(key)))
        } else if (probe.declared_record_presence.contains_key(&leaf)
            || item != leaf && probe.ports[leaf].top()
            || role && !probe.leaf(item))
            && let Some(center) = probe.item_center(item)
        {
            center
        } else {
            let head = self.list_constructions[i].0.clone();
            self.reserve_fields(d, head, probe, item);
            return;
        };
        // The probe can choose the annotation as its representative
        // or acquire its first list witness through a pending method.
        // Only bind directly to an open port in the original graph.
        if let Some(id) = open {
            solved.bind_to(self, id, true);
            centers.remove(&id);
        } else {
            let center = solved.bind_at(self, true);
            let expected = self.list(center, false);
            self.flow(result, expected);
        }
    }

    pub(super) fn apply_literal_tops(&mut self, centers: &PortSet, probe: &Self) {
        let marked = probe.top_paths_from(centers.iter().copied(), false);
        for &id in centers {
            if probe.ports[id].top() {
                self.annotate_top(id);
            }
        }
        // The probe owns its port numbers. Copy only the skeleton
        // leading to a top leaf. Keep each sibling open for checking.
        let mut slots: PortMap<_> = centers.intersection(&marked).map(|&id| (id, id)).collect();
        let mut visit: Vec<_> = slots.keys().copied().collect();
        while let Some(id) = visit.pop() {
            let target = slots[&id];
            let mut child_slot = |child: Id| {
                if marked.contains(&child) {
                    *slots.entry(child).or_insert_with(|| {
                        visit.push(child);
                        self.port()
                    })
                } else {
                    let slot = self.port();
                    if probe.ports[child].top() {
                        self.annotate_top(slot);
                    }
                    slot
                }
            };
            if let Some((head, item)) = probe.variants.get(&id) {
                let arg = child_slot(*item);
                self.annotate_variant(target, head.clone(), arg);
                continue;
            }
            let fields = probe.products[&id]
                .iter()
                .map(|(key, &child)| (key.clone(), child_slot(child)))
                .collect();
            self.ports[target].set_top_skeleton(true);
            // A solved annotation also determines which dynamic
            // fields can be absent, even when no initial row has one.
            if let Some(row) = probe.declared_record_presence.get(&id) {
                self.declared_record_presence.insert(target, row.clone());
                if let Some(keys) = probe.optional.get(&id) {
                    self.optional.insert(target, keys.clone());
                }
            }
            self.product(target, fields, false);
        }
        self.pending
            .retain(|&(_, to)| !(centers.contains(&to) && self.ports[to].top()));
    }

    pub(super) fn option_payload(&self, id: Id) -> Option<Id> {
        let (head, item) = self.variants.get(&id)?;
        self.option_head(head).then_some(*item)
    }

    pub(super) fn projects_top(&self, id: Id) -> bool {
        self.has_product(id) || self.option_payload(id).is_some()
    }

    // Joins follow positive fields and option payloads. Only storage
    // can descend into invariant lists once their centers are solved.
    pub(super) fn top_paths_from(&self, roots: impl Iterator<Item = Id>, storage: bool) -> PortSet {
        self.paths_from(roots, storage, |id| self.ports[id].top())
    }

    pub(in super::super) fn stored_leaf(&self, id: Id) -> bool {
        self.variants
            .get(&id)
            .is_some_and(|(head, _)| !self.option_head(head) && head.list_input_payload())
    }

    // Trace nested tags once for all candidates, including shared
    // subproducts. An ordinary option needs no additional tag table.
    pub(in super::super) fn stored_paths(&self, roots: impl Iterator<Item = Id>) -> PortSet {
        if !self.variants.keys().any(|&id| self.stored_leaf(id)) {
            return PortSet::default();
        }
        self.paths_from(roots, true, |id| self.stored_leaf(id))
    }

    fn paths_from(
        &self,
        roots: impl Iterator<Item = Id>,
        storage: bool,
        leaf: impl Fn(Id) -> bool,
    ) -> PortSet {
        let branch = |id| self.projects_top(id) || storage && self.has_list(id);
        let mut parents = PortMap::<ProductLinks>::default();
        let mut visit = Vec::new();
        for id in roots {
            if branch(id) {
                parents.entry(id).or_insert_with(|| {
                    visit.push(id);
                    ProductLinks::new()
                });
            }
        }
        let mut tops = Vec::new();
        while let Some(id) = visit.pop() {
            let fields = self
                .products
                .get(&id)
                .into_iter()
                .flat_map(|xs| xs.values());
            let items = self.list_center(id).filter(|_| storage);
            for child in fields.copied().chain(items).chain(self.option_payload(id)) {
                if leaf(child) {
                    tops.push(id);
                } else if branch(child) {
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

    // A declared enum needs its own tag table. Only the storage
    // projection is opaque. Never export it as an unrestricted type.
    pub(in super::super) fn stored_position(&self, id: Id) -> Option<AnyPosition> {
        let types = self.selection_types(&[id])?;
        let layout =
            ItemCenter::<RowShape>::layout(types.first()?, self.option_owner, true, &|vars, b| {
                if !vars.is_empty() || b == Bound::NEVER {
                    return None;
                }
                b.shape().map(ItemCenter::Fixed)
            })?;
        Rc::new(layout).position()
    }

    pub(in super::super) fn solve_item_position(&mut self, id: Id) -> Option<AnyPosition> {
        if !self.has_top || !self.solve()? || !self.projects_top(id) {
            return None;
        }
        self.item_center(id)?.position()
    }

    pub(super) fn item_center(&self, root: Id) -> Option<Rc<ItemCenter>> {
        let types = self.selection_types(&[root])?;
        ItemCenter::read(types.first()?, None, self.option_owner).map(Rc::new)
    }

    fn top_paths(&self, root: Id, dynamic: &PortSet) -> Option<AnyPosition> {
        if let Some(center) = self.item_center(root) {
            return center.position();
        }
        // For an open product, preserve just the known paths without
        // exporting the unsolved sibling types to another graph.
        let mut remaining = TREE_LIMIT;
        let mut work = vec![(root, Vec::new())];
        let mut paths = Vec::new();
        while let Some((id, path)) = work.pop() {
            for (key, &child) in self.products.get(&id)? {
                if !self.ports[child].top() && !dynamic.contains(&child) {
                    continue;
                }
                remaining = remaining.checked_sub(1)?;
                let mut keys = path.clone();
                keys.push((key.clone(), self.is_optional(id, key)));
                let position = if self.ports[child].top() {
                    AnyPosition::Item
                } else if self.has_list(child) || self.has_variant(child) {
                    self.item_center(child)?.position()?
                } else {
                    work.push((child, keys));
                    continue;
                };
                paths.push(AnyPath { keys, position });
            }
        }
        Some(AnyPosition::ProductFields {
            paths: paths.into(),
            layout: ProductLayout::Unknown,
        })
    }

    fn list_tail(&self, mut item: Id) -> (Id, Vec<Container>) {
        let mut kinds = Vec::new();
        while !self.ports[item].top() && kinds.len() < 128 {
            let Some(child) = self.list_center(item) else {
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

    // A branch or a spread can carry an established tuple list
    // even when there is no arithmetic operator in this probe.
    pub(super) fn tuple_join_conflict(&self, shapes: &shape::Classes) -> bool {
        let joined: PortSet = self
            .list_joins()
            .filter(|&id| shapes.list(id).is_some())
            .map(|id| shapes.representative(id))
            .collect();
        !joined.is_empty()
            && self.list_pairs().any(|(id, item)| {
                joined.contains(&shapes.representative(id))
                    && matches!(shapes.head(item), shape::Shape::Conflict)
                    && self
                        .products
                        .get(&item)
                        .is_some_and(|fields| product::tuple(fields))
                    && self.ports[item].item_origin == ItemOrigin::Declaration
            })
    }

    // §6.5. Competing construction bounds can still form a union.
    // A shared sequence with an established item must preserve its
    // fixed heads. Follow the fields of the declared view only.
    pub(super) fn sequence_conflict(&self, shapes: &shape::Classes) -> bool {
        let receivers: PortSet = self
            .operators
            .iter()
            .filter_map(|&(id, _, op)| {
                (op == Arithmetic::Add && shapes.list(id).is_some())
                    .then(|| shapes.representative(id))
            })
            .collect();
        let established = |item: Id| {
            let mut left = TREE_LIMIT;
            self.ports[item].item_origin == ItemOrigin::Declaration
                || (self.enum_sites.get(&item) == Some(&false)
                    && self.option_payload(item).is_some())
                || self.pinned_item(item, 0, &mut left, &|_| None).is_some()
        };
        let mut todo = Vec::new();
        if self.list_heads.len() > 1 {
            todo = self.shared_centers(shapes, &established);
            todo.retain(|&item| established(item));
        }
        if !receivers.is_empty() {
            for (id, item) in self.list_pairs() {
                if receivers.contains(&shapes.representative(id)) && established(item) {
                    todo.push(item);
                }
            }
        }
        let mut seen = PortSet::default();
        while let Some(item) = todo.pop() {
            if !seen.insert(item) || self.ports[item].top() {
                continue;
            }
            if matches!(shapes.head(item), shape::Shape::Conflict) {
                return true;
            }
            if let Some(row) = self.declared_record_presence.get(&item) {
                todo.extend(
                    row.written
                        .keys()
                        .filter_map(|k| self.declared_field_port(item, k)),
                );
            } else if let Some(fields) = self.products.get(&item) {
                todo.extend(fields.values().copied());
            }
            if let Some(child) = self.list_center(item) {
                todo.push(child);
            } else if let Some((head, child)) = self.variants.get(&item)
                && self.option_head(head)
                && !(self.enum_sites.get(&item) == Some(&false)
                    && self.ports[item].item_origin == ItemOrigin::Construction)
            {
                todo.push(*child);
            }
        }
        false
    }

    // Reopened weak rows own their fields separately from the
    // structural ports allocated by width alignment.
    fn declared_field_port(&self, id: Id, key: &Field) -> Option<Id> {
        self.shared_fields
            .get(&(id, key.clone()))
            .or_else(|| self.products.get(&id)?.get(key))
            .copied()
    }

    fn pinned_item(
        &self,
        id: Id,
        depth: usize,
        left: &mut usize,
        scalar: &impl Fn(Id) -> Option<Base>,
    ) -> Option<()> {
        if depth > 128 {
            return None;
        }
        *left = left.checked_sub(1)?;
        let p = &self.ports[id];
        if p.top()
            || (p.upper == Some(p.lower) && p.lower != Bound::NEVER)
            // The invariant representative can be a sibling of the
            // annotation. Require an actual producer at that bound.
            || p.upper.is_some_and(|b| scalar(id).map(Bound::scalar) == Some(b))
            || self.declared_record_presence.contains_key(&id)
            // An established nominal head is fixed even when its
            // declaration has no scalar type arguments.
            || self.variants.get(&id).is_some_and(|(head, _)| {
                matches!(head.owner, Nominal::Projected(_) | Nominal::Struct { .. })
            })
        {
            Some(())
        } else if let Some(item) = self.list_center(id) {
            self.pinned_item(item, depth + 1, left, scalar)
        } else if let Some((head, item)) = self.variants.get(&id)
            && self.option_head(head)
        {
            self.pinned_item(*item, depth + 1, left, scalar)
        } else {
            let fields = self.products.get(&id)?;
            // Common fields alone do not close a row. In particular,
            // two disjoint records have no common keys, not an explicit
            // demand for the empty record. Preserve the source layout.
            if fields.is_empty()
                || !product::tuple(fields)
                    && !self.closed_product(id)
                    && !self.fixed_record_sources(id)
            {
                return None;
            }
            for &field in fields.values() {
                self.pinned_item(field, depth + 1, left, scalar)?;
            }
            Some(())
        }
    }

    // §4b.1, ArrayVariance.reopen. A fresh mutable binding can keep
    // an established element type across roots. The source constructor
    // remains only a lower bound. Never seal a literal's weak variable
    // just because the initializer has a concrete scalar tag.
    fn copied_sequence(&self, kind: Container, item: Id) -> Option<Rc<ItemCenter>> {
        let p = &self.ports[item];
        let center = if p.top() {
            Rc::new(ItemCenter::Any)
        } else if let Some(b) = p.upper
            && b != Bound::NEVER
            && p.lower == b
        {
            Rc::new(ItemCenter::Fixed(b))
        } else if self.projects_top(item) || self.has_list(item) {
            let mut left = TREE_LIMIT;
            let pinned = self
                .pinned_item(
                    item,
                    0,
                    &mut left,
                    &self.fixed_scalar_reader(std::iter::empty()),
                )
                .is_some();
            if !pinned && !self.has_top {
                return None;
            }
            let center = self.item_center(item)?;
            if !pinned {
                center.position()?;
            }
            center
        } else {
            return None;
        };
        Some(Rc::new(ItemCenter::List(kind, center)))
    }

    // §3c.6, §4b.1, ArrayVariance.copy_iff. A mutable location gets
    // one instance even for []. Keep an open element coordinate across
    // statement graphs, just as for an ordinary nonempty literal.
    pub(in super::super) fn share_cell(
        &mut self,
        root: &Node,
        store: &mut stored::Store,
        groups: &mut weak::Groups,
    ) {
        let Some(i) = self.inferred_cell.take() else {
            return;
        };
        let (_, id) = self.list_constructions[i];
        let Some(item) = self.list_center(id) else {
            return;
        };
        if Some(id) != self.initializer {
            return;
        }
        let kind = match self.family(id) {
            Container::List => Container::List,
            Container::Array | Container::Literal => Container::Literal,
            _ => return,
        };
        if let Some(center) = self.copied_sequence(kind, item) {
            let (head, _) = self.list_constructions.swap_remove(i);
            self.top_cells.push((head, center));
            // Top can have been inferred from a later use of a weak
            // construction. Choosing its packet layout must not sever
            // the original element coordinate.
            if !self.ports[item].top() {
                return;
            }
        }
        self.bind_value(id);
        if let Some(slot) = self.share_list(id, groups) {
            store.cell_items.insert(root.clone(), (slot, kind));
        }
    }

    pub(in super::super) fn list_join_site(&mut self, site: &Node, id: Id, any: bool) {
        // A list of options can also need distinct payload layouts,
        // e.g. just xs and just 0, without any product in the graph.
        if any
            || self.list_heads.len() >= 2
                && (!self.products.is_empty() || !self.variants.is_empty())
        {
            self.list_constructions.push((site.clone(), id));
        }
    }

    // Only a solved invariant center licenses heterogeneous storage.
    // Seeing an unrelated any elsewhere in the file is insufficient.
    pub(in super::super) fn take_top_lists(&mut self) -> Vec<(Node, AnyPosition)> {
        let mut sites = std::mem::take(&mut self.top_lists);
        if !self.has_top && self.product_bounds.is_empty() {
            self.list_constructions.clear();
            return sites;
        }
        // A list of lists must re-open the inner list with its own
        // projection. Stop at the first non-list or opaque item. Use
        // the column projection depth bound for cyclic or deep graphs.
        let mut cells = Vec::new();
        let mut chains = Vec::new();
        for (node, id) in std::mem::take(&mut self.list_constructions) {
            if !self.has_top && node.kind() != K::IdentifierPattern && !self.branch_join(id) {
                continue;
            }
            // A binding can inherit any from another location. Only the
            // solved type warrants an opaque cell, never a runtime tag.
            if node.kind() == K::IdentifierPattern {
                if self.ports[id].top() {
                    self.top_cells.push((node, Rc::new(ItemCenter::Any)));
                    continue;
                }
                if self.projects_top(id) {
                    cells.push((node, id));
                    continue;
                }
            }
            let Some(item) = self.list_center(id) else {
                continue;
            };
            let (item, kinds) = self.list_tail(item);
            chains.push((node, item, kinds));
        }
        let dynamic = if self.has_top {
            self.top_paths_from(
                cells
                    .iter()
                    .map(|(_, id)| *id)
                    .chain(chains.iter().map(|(_, item, _)| *item)),
                true,
            )
        } else {
            PortSet::default()
        };
        for (node, id) in cells {
            if dynamic.contains(&id)
                && let Some(fields) = self.item_center(id)
            {
                self.top_cells.push((node, fields));
            }
        }
        for (node, item, kinds) in chains {
            // A mutable copy of an unannotated list needs tags too.
            // Recover those paths from the solved finite alternatives.
            let mut top = if self.ports[item].top() {
                AnyPosition::Item
            } else if dynamic.contains(&item)
                && let Some(fields) = self.top_paths(item, &dynamic)
            {
                fields
            } else if !self.product_bounds.is_empty()
                && let Some(fields) = self.item_center(item).and_then(|c| c.position())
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
    pub(super) fn share_list(&mut self, id: Id, groups: &mut weak::Groups) -> Option<stored::Slot> {
        let center = self.list_center(id)?;
        if self.ports[id].result == ResultKind::Empty || self.ports[center].upper.is_some() {
            return None;
        }
        if let Some((&slot, _)) = self.shared.values.iter().find(|&(_, &i)| i == center) {
            return Some(slot);
        }
        let slot = (groups.shared_center(), center);
        self.shared.values.insert(slot, center);
        Some(slot)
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

    // §3.2. A range selects a slice. Calls may still have their argument
    // edges in pending when shape closure asks which result to connect.
    // Follow value flow only: common shapes cannot supply a range key.
    pub(super) fn range_keys(&self) -> PortSet {
        let mut keys = PortSet::default();
        let mut unresolved = false;
        for (_, key, _) in &self.elements {
            let Some(k) = key.as_ref().filter(|k| k.declaration.is_none()) else {
                continue;
            };
            let p = &self.ports[k.port];
            if p.lower.range || p.upper == Some(Bound::RANGE) {
                keys.insert(k.port);
            } else if p.lower == Bound::NEVER {
                unresolved = true;
            }
        }
        if !unresolved {
            return keys;
        }
        let mut work: Vec<_> = self
            .positive_ports()
            .filter_map(|(i, p)| p.lower.range.then_some(i))
            .collect();
        if !work.is_empty() {
            let mut next = PortMap::<ProductLinks>::default();
            for (from, to) in self.before.edges().chain(self.pending.iter().copied()) {
                next.entry(from).or_default().push(to);
            }
            let mut reached = PortSet::default();
            while let Some(i) = work.pop() {
                if reached.insert(i)
                    && let Some(row) = next.get(&i)
                {
                    work.extend_from_slice(row);
                }
            }
            for (_, key, _) in &self.elements {
                if let Some(key) = key
                    && reached.contains(&key.port)
                {
                    keys.insert(key.port);
                }
            }
        }
        keys
    }

    // Neither for nor Index fixes a receiver's constructor. A resolved
    // element may supply a list witness for a subsequent demand.
    pub(super) fn connect_element(
        &mut self,
        source: Id,
        key: Option<&Selector>,
        item: Id,
        read: ListRead,
    ) {
        if let Some(key) = key {
            debug_assert!(key.declaration.is_none());
            let int = Bound::scalar(Base::Int);
            match read {
                ListRead::Slice => self.require(key.port, Bound::RANGE),
                ListRead::Indices(center) => {
                    let center = self.list_or_insert(key.port, center);
                    let bit = Bound::scalar(Base::Bool);
                    if self.ports[center].upper == Some(bit) || self.receiver_bound(center) == bit {
                        self.retain_role_key(item, key, Base::Bool);
                    }
                    self.require(center, int.join(bit));
                }
                ListRead::Item => self.require(key.port, int),
            }
            if !matches!(read, ListRead::Item) {
                self.flow(source, item);
                return;
            }
            #[cfg(test)]
            self.reads.push((source, key.port, item));
        }
        self.sequence_consumers.insert(source);
        // Only the shape is shared. The demand at this receiver uses
        // its actual center, preserving width and value direction.
        let center = self.list_or_insert(source, item);
        self.flow(center, item);
    }

    // In xs[groups[i]] the inner read can supply a list head for the
    // outer key. Wait for that equation before defaulting to an integer.
    pub(super) fn pending_list_keys(
        &self,
        shapes: &mut shape::Classes,
        ranges: &PortSet,
    ) -> PortSet {
        let mut outputs = PortSet::default();
        if self.elements.len() < 2 {
            return outputs;
        }
        // Only positive list evidence may delay another read. An open
        // scalar output (for example a loop counter) is not such evidence.
        for (source, key, item) in &self.elements {
            if key.as_ref().is_some_and(|k| k.declaration.is_some()) {
                continue;
            }
            let source = shapes.root(*source);
            if let Some(child) = shapes.list(source) {
                let child = shapes.root(child);
                if shapes.list(child).is_some()
                    || key.as_ref().is_some_and(|k| {
                        let root = shapes.root(k.port);
                        ranges.contains(&k.port) || shapes.list(root).is_some()
                    })
                {
                    outputs.insert(shapes.root(*item));
                }
            }
        }
        if outputs.is_empty() {
            return outputs;
        }
        // Follow a chain of reads such as p[p[p[..1]]] in either order.
        let mut consumers = PortMap::<ProductLinks>::default();
        for (source, key, item) in &self.elements {
            if let Some(k) = key
                && k.declaration.is_none()
            {
                let source = shapes.root(*source);
                let root = shapes.root(k.port);
                if shapes.list(source).is_some() && shapes.unstructured(root) {
                    consumers.entry(root).or_default().push(shapes.root(*item));
                }
            }
        }
        let mut todo: Vec<_> = outputs.iter().copied().collect();
        while let Some(root) = todo.pop() {
            if let Some(items) = consumers.get(&root) {
                todo.extend(items.iter().copied().filter(|item| outputs.insert(*item)));
            }
        }
        outputs
    }

    pub(super) fn resolve_elements(&mut self, shapes: &mut shape::Classes) -> Option<()> {
        let ranges = self.range_keys();
        while !self.elements.is_empty()
            && (!self.list_heads.is_empty() || !self.variants.is_empty())
        {
            let mut equations = VecDeque::new();
            let outputs = self.pending_list_keys(shapes, &ranges);
            for (source, key, item) in std::mem::take(&mut self.elements) {
                if let Some(element) = shapes.list(source) {
                    // The list's Index impl cannot discharge an unrelated role.
                    if key.as_ref().is_some_and(|k| {
                        k.declaration.is_some()
                            || !outputs.is_empty()
                                && shapes.unstructured(k.port)
                                && outputs.contains(&shapes.representative(k.port))
                    }) {
                        self.elements.push((source, key, item));
                        continue;
                    }
                    let read = ListRead::resolve(key.as_ref(), shapes, &ranges);
                    let result = read.output(source, element);
                    self.connect_element(source, key.as_ref(), item, read);
                    equations.push_back((result, item));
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
                    let actual = self.variant_or_insert(source, || (head.clone(), item));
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

    // Both built-in text reads select the str implementation. Keep the
    // choice at the subscript and in any reopened dictionary slot, since
    // the physical scalar read from a computed list may have no tag.
    fn retain_text_index(&mut self, source: Id, key: &Selector, item: Id) {
        if let Some(site) = self.direct_inputs.get(&(source, key.port, item))
            && site.kind() == K::IndexTail
        {
            self.inner_representations.push((site.clone(), Base::Str));
        }
        self.retain_role_key(item, key, Base::Str);
    }

    // Calls may still have value edges in pending when their result
    // is first probed. A shape alone cannot distinguish text and lists.
    pub(super) fn resolve_characters(&mut self) -> bool {
        if self.elements.is_empty()
            || !self.elements.iter().any(|(source, key, _)| {
                self.leaf(*source) && key.as_ref().is_some_and(|k| k.declaration.is_none())
            })
            || !self
                .positive_ports()
                .any(|(_, p)| p.lower.scalars.contains(Base::Str))
        {
            return false;
        }
        let mut inputs = PortMap::<ProductLinks>::default();
        for (from, to) in self.before.edges().chain(self.pending.iter().copied()) {
            inputs.entry(to).or_default().push(from);
        }
        let mut table = Cones::default();
        let mut value = |g: &Graph, i| {
            table.read(
                i,
                |p| inputs.get(&p).map_or(&[][..], |v| &v[..]),
                |p| g.ports[p].lower,
                |a, b| *a = a.join(b),
            )
        };
        let text = Bound::scalar(Base::Str);
        let int = Bound::scalar(Base::Int);
        let mut changed = false;
        for (source, key, item) in std::mem::take(&mut self.elements) {
            if let Some(k) = &key
                && k.declaration.is_none()
                && self.leaf(source)
                && value(self, source) == text
                && value(self, k.port) == int
            {
                self.retain_text_index(source, k, item);
                self.require(source, text);
                self.require(k.port, int);
                let result = source::opaque(self, text::CHAR, true);
                self.flow(result, item);
                changed = true;
            } else {
                self.elements.push((source, key, item));
            }
        }
        changed
    }

    // A range alone cannot distinguish text from a list. Consume only
    // built-in Index demands with a known string producer, including
    // demands reopened at the call of a polymorphic indexing function.
    pub(super) fn resolve_text_indices(&mut self) {
        self.resolve_characters();
        let ranges = self.range_keys();
        if ranges.is_empty() {
            return;
        }
        let text = Bound::scalar(Base::Str);
        for (source, key, item) in std::mem::take(&mut self.elements) {
            if let Some(k) = &key
                && k.declaration.is_none()
                && ranges.contains(&k.port)
                && self.leaf(source)
                && self.receiver_bound(source) == text
            {
                self.retain_text_index(source, k, item);
                self.require(source, text);
                self.require(k.port, Bound::RANGE);
                self.supply(item, text);
                continue;
            }
            self.elements.push((source, key, item));
        }
    }

    // A matching field was already selected before a dictionary
    // request was emitted. Neither an open row demand nor a mere
    // product skeleton is evidence of a concrete receiver.
    fn missing_element_method(&self, source: Id) -> bool {
        self.variants
            .get(&source)
            .is_some_and(|(head, _)| self.option_head(head) && head.layout.is_none())
            || self.has_product(source) && self.known_record_sources(source)
    }

    // §6.2, Qualified.unique_exact. A missing implementation on a
    // closed receiver is an error even if the function is never used.
    // Only a concrete producer can close the demand, never an upper bound.
    pub(super) fn resolve_scalar_elements(&mut self) -> Option<bool> {
        if self.elements.is_empty() {
            return Some(true);
        }
        // A later instantiation cannot replace a selected Index or Fold
        // dictionary with a field of the same name (§6.4).
        if self.elements.iter().any(|(source, key, _)| {
            key.as_ref().is_none_or(|k| k.declaration.is_none())
                && self.missing_element_method(*source)
        }) {
            return Some(false);
        }
        for (source, key, _) in &mut self.elements {
            let Some(selector) = key else { continue };
            if self.ports[*source].has_product() || self.ports[*source].arrow.is_some() {
                return Some(false);
            }
            // A nominal argument carries its layout. Once its shape is
            // known, a binary method needs no scalar dispatch site in
            // the stored interface. Unary sites also own diagnostics.
            if selector.unary().is_none()
                && self.ports.get(selector.port).is_some_and(Port::has_variant)
            {
                selector.member = None;
            }
        }
        self.scalar_wave()
    }

    pub(in super::super) fn list_center(&self, id: Id) -> Option<Id> {
        let p = self.ports.get(id)?;
        self.wide_items.read(id, p.item)
    }

    #[inline]
    pub(super) fn has_list(&self, id: Id) -> bool {
        self.ports.get(id).is_some_and(|p| p.item.is_some())
    }

    pub(in super::super) fn pattern_list(&mut self, center: Id) -> Id {
        let id = self.list(center, false);
        self.ports[id].set_explicit_item_reads_only(true);
        id
    }

    pub fn list(&mut self, center: Id, provided: bool) -> Id {
        let id = self.port();
        self.bind_list(id, center, provided);
        id
    }

    pub fn bind_list(&mut self, id: Id, center: Id, provided: bool) {
        self.containers.entry(id).or_insert(Container::List);
        self.insert_list(id, center);
        self.list_sites.insert(id, provided);
    }

    pub fn pin_list(&mut self, id: Id, item: Bound, input: bool) {
        // A declared scalar element supplies an exact type. Like a
        // scalar field, it can select its operator before a call.
        let center = self.port();
        self.annotate(center, item);
        self.ports[center].set_list_pin(true);
        self.bind_list(id, center, input);
    }

    pub fn pin_list_annotation(&mut self, d: &Driver<'_>, id: Id, item: Bound, site: &Node) {
        self.pin_list(id, item, false);
        self.demand_site(
            d,
            self.list_center(id).unwrap(),
            item,
            site,
            OriginKind::TypeAnnotation,
        );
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
        expanded: &mut Expansion,
    ) -> Option<()> {
        let item = match (g.list_center(from), g.list_center(to)) {
            (Some(a), Some(b)) => {
                let (x, y) = (self.root(a), self.root(b));
                if x != y {
                    // §4.3, §4b.1. A closed row supplies the layout of
                    // the invariant item. An earlier producer can omit
                    // optional fields or carry hidden ones. Forwarding
                    // only the presence flags loses their payload ports.
                    let order = |id| (!g.declared_record_presence.contains_key(&id), id);
                    let (root, child) = if order(x) < order(y) { (x, y) } else { (y, x) };
                    self.parent.insert(child, root);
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
            (Some(a), None) | (None, Some(a)) => a,
            (None, None) => {
                if expanded.charged() >= TREE_LIMIT {
                    return None;
                }
                expanded.ports.push(element);
                g.port()
            }
        };
        g.insert_list(from, item);
        g.insert_list(to, item);
        Some(())
    }

    pub(super) fn finish(mut self, g: &mut Graph) -> bool {
        if self.parent.is_empty() {
            return true;
        }
        #[cfg(test)]
        let before = declarations::before(g, &self);
        let mut rows = Vec::new();
        // SingleTable.Agree.sweep. Each owner occurs once. A shared
        // target may itself be an owner, but its slot is not followed.
        for &owner in g.list_heads.values() {
            let item = g.list_center(owner).unwrap();
            let root = self.root(item);
            if root != item {
                g.ports[root].item_origin =
                    g.ports[root].item_origin.max(g.ports[item].item_origin);
            }
            if root != item
                && (g.declared_record_presence.contains_key(&item)
                    || g.declared_variants.contains(&item))
            {
                rows.push((item, root));
            }
            if root != item
                && !g.shared.is_empty()
                && (g.declared_record_presence.contains_key(&root)
                    || g.declared_variants.contains(&root))
            {
                rows.push((root, item));
            }
            if root != item {
                g.ports[owner].item = g.wide_items.store(owner, root);
            }
        }
        // §4b.1. Width applies when constructing each item. Joining two
        // declared element types must preserve every written key and
        // its presence, through tuples and nested records alike.
        let mut seen = HashSet::new();
        while let Some((from, to)) = rows.pop() {
            if from == to || !seen.insert((from, to)) {
                continue;
            }
            // A list annotation fixes the owner of every written
            // variant even where an option has no live payload. Carry
            // the declaration to the shared product before capturing
            // its fields for another root.
            if g.declared_variants.contains(&from)
                && let (Some((a, x)), Some((b, y))) = (g.variants.get(&from), g.variants.get(&to))
                && a.owner == b.owner
            {
                g.declared_variants.insert(to);
                rows.push((*x, *y));
            }
            let Some(row) = g.declared_record_presence.get(&from).cloned() else {
                continue;
            };
            let declared = g
                .declared_record_presence
                .entry(to)
                .or_insert_with(|| row.clone());
            if !Arc::ptr_eq(declared, &row) && declared.written != row.written {
                return false;
            }
            for key in row.written.keys() {
                let Some(x) = g.declared_field_port(from, key) else {
                    continue;
                };
                if !g.declared_record_presence.contains_key(&x) && !g.declared_variants.contains(&x)
                {
                    continue;
                }
                // A reopened weak record can have two field ports. The
                // original one carries the declaration, but the aligned
                // one is what the next capture will save.
                let original = g.declared_field_port(to, key);
                if let Some(y) = original {
                    rows.push((x, y));
                }
                if let Some(&y) = g.products.get(&to).and_then(|p| p.get(key))
                    && Some(y) != original
                {
                    rows.push((x, y));
                }
            }
        }
        #[cfg(test)]
        if let Some(before) = before {
            before.finish(g);
        }
        true
    }
}

#[test]
fn direct_stages_do_not_change_which_product_fits_the_top_budget() {
    fn selected(skip: bool, count: usize) -> [bool; 2] {
        let mut g = Graph::default();
        let top = g.port();
        g.annotate_top(top);
        let source = g.port();
        let fields = (0..=TREE_LIMIT / 2)
            .map(|i| (Field::Index(i), top))
            .collect();
        g.product(source, fields, true);
        let mut centers = PortSet::default();
        let first = g.port();
        let latent = g.row();
        for _ in 0..count {
            if skip {
                g.direct_stage(Arrow {
                    input: top,
                    output: source,
                    latent,
                });
            } else {
                g.arrow(top, source, latent);
            }
        }
        let second = g.port();
        for dest in [first, second] {
            centers.insert(dest);
            g.flow(source, dest);
        }
        let mut probe = g.snapshot();
        g.join_input_tops(&centers, &mut probe);
        [first, second].map(|i| probe.products.contains_key(&i))
    }
    for count in 1..=4 {
        let expected = selected(false, count);
        assert_ne!(expected[0], expected[1]);
        assert_eq!(selected(true, count), expected);
    }
}
