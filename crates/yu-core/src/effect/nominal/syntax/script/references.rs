//! §3c.6. A reference selects the identity of one live binding. Keep
//! the possible destinations flat even after repeated conditional picks.
//! The selected identity is a scalar VM value, fixed before any update.
use super::*;
use std::{collections::BTreeMap, rc::Weak};
mod assignment;
#[cfg(test)]
mod centers;
mod columns;
mod products;
pub(super) use assignment::{Access, Change, Patch};
pub(super) use columns::{ChildLayout, ItemShape, ItemShapes, Layouts, Planning};
use products::CopyCell;

/// Runtime representation promised at a checked reference boundary.
#[derive(Clone, PartialEq, Eq)]
pub(super) enum Center {
    Scalar(Base),
    Sequence(arrays::Container, Rc<Center>),
    FlatTuple(Rc<[Base]>),
}

#[derive(Clone)]
pub(super) struct RunChoice {
    center: Option<Center>,
    all_checked: bool,
    locations: BTreeMap<usize, Rc<Location>>,
    pub(super) callee: Data,
}

impl Center {
    fn from_storage(d: &Driver<'_>, loc: &Location, slots: &Data) -> Option<Self> {
        if matches!(slots, Data::Sequence(_) | Data::Columns(_))
            && let Some(ty) = &loc.annotation
            && let Some(value @ Self::Sequence(..)) = d.reference_contents(ty, 0)
        {
            return Some(value);
        }
        if let Data::Tuple(items) = slots {
            let bases = items
                .iter()
                .map(Data::upper_tag)
                .collect::<Option<Vec<_>>>()?;
            return Some(Self::FlatTuple(bases.into()));
        }
        slots.upper_tag().map(Self::Scalar)
    }

    fn columns(&self, fields: &mut Vec<Option<Base>>) -> lists::RowShape {
        use lists::RowShape;
        match self {
            Self::Scalar(b) => {
                fields.push(Some(*b));
                RowShape::Leaf
            }
            Self::FlatTuple(bs) => RowShape::Tuple(
                bs.iter()
                    .map(|b| Self::Scalar(*b).columns(fields))
                    .collect(),
            ),
            Self::Sequence(_, item) => {
                fields.push(None);
                RowShape::List(Rc::new(item.columns(fields)))
            }
        }
    }

    fn check_location(
        &self,
        d: &mut Driver<'_>,
        loc: &Location,
        site: &Node,
        annotation: &Node,
    ) -> Check<()> {
        let slots = loc.get(site)?;
        let given = Self::from_storage(d, loc, slots);
        if let Self::Sequence(kind, _) = self {
            if let Some(id) = arrays::Uses::sequence_register(slots)
                && given.as_ref().is_none_or(|x| x == self)
            {
                // The outer head of a fresh mutable binding is a
                // variable. An update callback can both consume and
                // supply it, even when this call only reads. Retain
                // both constraints at the location across later roots.
                d.arrays.observe(
                    id,
                    site.clone(),
                    *kind == arrays::Container::List,
                    *kind == arrays::Container::Array,
                );
                d.reference_center_value(slots.clone(), self, site)?;
                #[cfg(test)]
                if let Some(actual) = &given {
                    centers::observe(actual, self);
                }
                return Ok(());
            }
        } else if given.as_ref() == Some(self) {
            return Ok(());
        }
        let mut error = mismatch(site);
        error.origins = self.storage_origins(d, annotation, loc);
        Err(error)
    }

    // Only describe known representations. The witness is the entire stored
    // initializer, which need not itself be a tuple literal.
    fn storage_origins(
        &self,
        d: &Driver<'_>,
        annotation: &Node,
        loc: &Location,
    ) -> Option<Box<TypeOrigins>> {
        fn name(center: &Center) -> String {
            if let Center::Sequence(kind, base) = center {
                let item = name(base);
                return if matches!(&**base, Center::Sequence(..)) {
                    format!("{} ({item})", kind.name())
                } else {
                    format!("{} {item}", kind.name())
                };
            }
            let Center::FlatTuple(bases) = center else {
                let Center::Scalar(base) = center else {
                    unreachable!()
                };
                return base.name().to_owned();
            };
            let names = bases
                .iter()
                .map(|b| b.name())
                .collect::<Vec<_>>()
                .join(", ");
            if bases.len() == 1 {
                format!("({names},)")
            } else {
                format!("({names})")
            }
        }
        let origin = |node: &Node, kind, ty| {
            Some(TypeOrigin {
                source: d.link?.source_of(node)?,
                range: super::super::origin_range(node)?,
                kind,
                ty,
            })
        };
        Some(Box::new(TypeOrigins {
            expected: origin(annotation, OriginKind::TypeAnnotation, name(self))?,
            actual: origin(
                &loc.initializer,
                OriginKind::Expression,
                name(&Self::from_storage(d, loc, &loc.slots)?),
            )?,
            callee: None,
        }))
    }
}

#[derive(Clone)]
pub(super) struct Reference {
    pub(super) selected: Expr,
    targets: BTreeMap<usize, Rc<Location>>,
}

pub(super) struct Storage<'a> {
    pub id: usize,
    pub origin: &'a Node,
    pub slots: &'a Data,
    pub ty: Option<&'a Node>,
    pub projection: Option<&'a rows::ItemCenter>,
}

impl Reference {
    pub(super) fn column_view(&self) -> lists::Completion {
        if self
            .targets
            .values()
            .all(|loc| loc.column_view() == lists::Completion::Annotated)
        {
            lists::Completion::Annotated
        } else {
            lists::Completion::Literal
        }
    }

    pub(super) fn single_storage(&self, site: &Node) -> Option<Storage<'_>> {
        if self.targets.len() != 1 {
            return None;
        }
        let (&id, loc) = self.targets.first_key_value()?;
        Some(Storage {
            id,
            origin: &loc.initializer,
            slots: loc.get(site).ok()?,
            ty: loc.annotation.as_ref(),
            projection: loc.projection.as_deref(),
        })
    }
}

struct Location {
    owner: Weak<()>,
    slots: Data,
    pending: Option<Box<columns::Pending>>,
    initializer: Node,
    annotation: Option<Node>,
    projection: Option<Rc<rows::ItemCenter>>,
    // A written numeric center is a representation promise, unlike the
    // tag of the first value in an unannotated location.
    numeric_center: Option<Base>,
}

impl Location {
    fn column_view(&self) -> lists::Completion {
        if self.annotation.is_some() || self.projection.is_some() {
            lists::Completion::Annotated
        } else {
            lists::Completion::Literal
        }
    }
}

fn tag(id: usize) -> Expr {
    Expr::Literal(Value::Num(id.into()))
}

pub(super) fn cell_identifier(head: &Node) -> bool {
    head.kind() == K::IdentifierPattern
        && spellings(&head.green())
            .next()
            .is_some_and(|(k, text)| k == K::SigilIdentifier && text.starts_with('$'))
}

// Both spellings address the same binding. Bare names remain separate.
pub(super) fn key(id: &Node) -> Option<String> {
    let green = id.green();
    let (K::SigilIdentifier, text) = spellings(&green).next()? else {
        return None;
    };
    super::super::surface::reference::sigil(text)
        .strip_prefix('&')
        .map(|s| format!("${s}"))
}

// This owner is created only by the standard reference constructor.
// The tag cannot be obtained by qualifying a user-written declaration.
// Public type names come from the graph's Nominal::Reference, not this tag.
pub(super) const OWNER: &str = "\0std::prelude::ref";

impl Data {
    pub(super) fn is_reference(&self) -> bool {
        matches!(self, Data::Cell(_)) || matches!(self,Data::Record(Some(name),_) if name == OWNER)
    }

    // Inspect slot types without invoking a user-defined run or taking
    // a snapshot. The graph checks the private run of a non-local ref.
    pub(super) fn check_reference_center(
        mut self,
        d: &mut Driver<'_>,
        center: Center,
        site: &Node,
        annotation: &Node,
    ) -> Check<Self> {
        match &mut self {
            Self::Cell(place) => {
                for loc in place.targets.values() {
                    center.check_location(d, loc, site, annotation)?;
                }
            }
            Self::Record(Some(owner), fields) if owner == OWNER => {
                let run = Rc::make_mut(fields)
                    .get_mut("run")
                    .ok_or_else(|| mismatch(site))?;
                if let Some(locations) = run.run_locations() {
                    for loc in locations.values() {
                        center.check_location(d, loc, site, annotation)?;
                    }
                }
                let (previous, checked) = match run {
                    Self::CheckedRun(previous, _) => (Some(&*previous), true),
                    Self::SelectedRun(choice) => (choice.center.as_ref(), choice.all_checked),
                    _ => (None, false),
                };
                if previous.is_some_and(|previous| *previous != center) {
                    return Err(mismatch(site));
                }
                if !checked {
                    *run = Self::CheckedRun(center, Rc::new(run.clone()));
                }
            }
            _ => return Err(mismatch(site)),
        }
        Ok(self)
    }

    fn run_locations(&self) -> Option<&BTreeMap<usize, Rc<Location>>> {
        let mut run = self;
        loop {
            match run {
                Self::CheckedRun(_, next) => run = next,
                Self::SelectedRun(choice) => return Some(&choice.locations),
                _ => return None,
            }
        }
    }

    pub(super) fn reference_run(&self) -> Option<Data> {
        let Data::Record(Some(owner), fields) = self else {
            return None;
        };
        if owner != OWNER {
            return None;
        }
        fields.get("run").cloned()
    }
}

pub(super) fn unit(value: Data, site: &Node) -> Check<Data> {
    match value {
        Data::Never(_) => Ok(value),
        Data::Tuple(ref items) if items.is_empty() => Ok(value),
        _ => Err(mismatch(site)),
    }
}

pub(super) fn from_record(value: Data, site: &Node) -> Check<Data> {
    let Data::Record(None, fields) = value else {
        return Err(mismatch(site));
    };
    if fields.len() != 1 || !fields.get("run").is_some_and(Data::callable) {
        return Err(mismatch(site));
    }
    Ok(Data::Record(Some(OWNER.into()), fields))
}

// Keep the type witness outside the choice packet. Reusing an already
// selected run needs no extra callback boundary. A new alternative keeps
// the original wrapper, just as it would when selected via .run.
fn reference_alternative(
    d: &Driver<'_>,
    value: Data,
    center: &mut Option<Center>,
    all_checked: &mut bool,
    locations: &mut BTreeMap<usize, Rc<Location>>,
    site: &Node,
) -> Check<Data> {
    let mut check_center = |previous: &Center| match center {
        Some(expected) if expected != previous => Err(mismatch(site)),
        Some(_) => Ok(()),
        None => {
            *center = Some(previous.clone());
            Ok(())
        }
    };
    if let Data::Cell(place) = &value {
        for (&id, loc) in &place.targets {
            let provided =
                Center::from_storage(d, loc, loc.get(site)?).ok_or_else(|| mismatch(site))?;
            check_center(&provided)?;
            locations.insert(id, loc.clone());
        }
        return Ok(Data::ReferenceRun(Rc::new(value)));
    }
    let run = value.reference_run().ok_or_else(|| mismatch(site))?;
    if let Some(witnesses) = run.run_locations() {
        locations.extend(witnesses.iter().map(|(&id, loc)| (id, loc.clone())));
    }
    let (previous, checked, selected) = match &run {
        Data::CheckedRun(center, _) => (Some(center), true, None),
        Data::SelectedRun(choice) => (
            choice.center.as_ref(),
            choice.all_checked,
            Some(&choice.callee),
        ),
        _ => (None, false, None),
    };
    *all_checked &= checked;
    if let Some(previous) = previous {
        check_center(previous)?;
    }
    Ok(match selected {
        Some(run) => run.clone(),
        None => Data::ReferenceRun(Rc::new(value)),
    })
}

fn run_fields(
    callee: Data,
    center: Option<Center>,
    all_checked: bool,
    locations: BTreeMap<usize, Rc<Location>>,
) -> Rc<Fields> {
    let run = Data::SelectedRun(Rc::new(RunChoice {
        center,
        all_checked,
        locations,
        callee,
    }));
    Rc::new(Fields::from([("run".into(), run)]))
}

impl Driver<'_> {
    pub(super) fn merge_reference(
        &mut self,
        branch: usize,
        left: &Rc<Fields>,
        right: &Rc<Fields>,
        site: &Node,
    ) -> Check<Rc<Fields>> {
        self.merge_reference_values(
            branch,
            Data::Record(Some(OWNER.into()), left.clone()),
            Data::Record(Some(OWNER.into()), right.clone()),
            site,
        )
    }

    pub(super) fn merge_reference_values(
        &mut self,
        branch: usize,
        left: Data,
        right: Data,
        site: &Node,
    ) -> Check<Rc<Fields>> {
        let mut center = None;
        let mut all_checked = true;
        let mut locations = BTreeMap::new();
        let mut take = |value| {
            reference_alternative(
                self,
                value,
                &mut center,
                &mut all_checked,
                &mut locations,
                site,
            )
        };
        let left = take(left)?;
        let right = take(right)?;
        let run = self.join_boxed(branch, left, right, site)?;
        Ok(run_fields(run, center, all_checked, locations))
    }

    pub(super) fn merge_reference_arms(
        &mut self,
        fallback: Data,
        arms: impl Iterator<Item = (usize, usize, Data)>,
        site: &Node,
    ) -> Check<Data> {
        let mut center = None;
        let mut all_checked = true;
        let mut locations = BTreeMap::new();
        let mut take = |value| {
            reference_alternative(
                self,
                value,
                &mut center,
                &mut all_checked,
                &mut locations,
                site,
            )
        };
        let mut runs = vec![(None, take(fallback)?)];
        for (_, skip, value) in arms {
            runs.push((Some(skip), take(value)?));
        }
        let run = self.join_produced_closures(runs, site)?;
        Ok(Data::Record(
            Some(OWNER.into()),
            run_fields(run, center, all_checked, locations),
        ))
    }

    pub(super) fn reference_center_value(
        &mut self,
        value: Data,
        center: &Center,
        site: &Node,
    ) -> Check<Data> {
        match (center, value) {
            (Center::Scalar(base), value) => self.reference_value(value, *base, site),
            (Center::Sequence(kind, item), value @ (Data::Sequence(_) | Data::Columns(_))) => {
                let result = if let Center::Scalar(base) = &**item {
                    let Data::Sequence(id) = value else {
                        return Err(mismatch(site));
                    };
                    Data::Sequence(self.pin_list(id, *base, site)?)
                } else {
                    let mut fields = Vec::new();
                    let shape = item.columns(&mut fields);
                    let mut cols = self.column_view(value, &shape, site)?;
                    if fields.len() != cols.slots.len() {
                        return Err(mismatch(site));
                    }
                    for (slot, field) in Rc::make_mut(&mut cols.slots).iter_mut().zip(fields) {
                        if let Some(base) = field {
                            *slot = self.pin_list(*slot, base, site)?;
                        }
                    }
                    Data::Columns(cols)
                };
                if *kind == arrays::Container::Array
                    && let Some(slot) = arrays::Uses::sequence_register(&result)
                {
                    self.arrays.observe(slot, site.clone(), false, true);
                }
                Ok(result)
            }
            (_, never @ Data::Never(_)) => Ok(never),
            (Center::FlatTuple(bases), Data::Tuple(items)) => {
                if items.len() != bases.len() {
                    return Err(error(site, Cause::Arity));
                }
                let items = items
                    .iter()
                    .zip(bases.iter())
                    .map(|(item, base)| self.reference_value(item.clone(), *base, site))
                    .collect::<Check<Vec<_>>>()?;
                Ok(Data::Tuple(items.into()))
            }
            _ => Err(mismatch(site)),
        }
    }

    // A custom run may offer an int at a float center. Materialize the
    // conversion on every crossing, including the first nonlocal return.
    pub(super) fn reference_value(&mut self, value: Data, base: Base, site: &Node) -> Check<Data> {
        let value = self.scalar_input(value, site);
        match value {
            Data::Never(_) => Ok(value),
            Data::Scalar(actual, _) if actual == base => Ok(value),
            Data::Scalar(actual, e) if actual.below(base) => {
                Ok(self.store(base, Expr::Ascribe(Union::atom(base), Box::new(e))))
            }
            _ => Ok(self.store(base, value.require(base, site)?)),
        }
    }

    pub(super) fn read_reference(&mut self, env: &Env, v: &Data, site: &Node) -> Check<Data> {
        if matches!(v, Data::Never(_)) {
            return Ok(v.clone());
        }
        if let Data::Cell(cell) = v {
            return self.read_cell(cell, site);
        }
        let run = v.reference_run().ok_or_else(|| mismatch(site))?;
        if let Some(c) = &mut self.cps {
            c.custom_read(site);
        }
        // §4.6. The first call exits the lexical sub before run can
        // store the returned value. Only normal fallthrough aborts.
        let id = self.open();
        let result = self.supply(env, run, Data::ReadFirst(id), site)?;
        if !matches!(unit(result, site)?, Data::Never(_)) {
            let message = Expr::Literal(Value::Text(
                "ref.get: run returned without calling the callback".into(),
            ));
            self.push(Expr::Abort(Box::new(message)), Event::Private);
        }
        self.close(id, Data::Never(None), site)
    }

    fn cell_snapshot(&mut self, value: &Data, site: &Node) -> Check<Data> {
        if value.callable() {
            self.snapshot_function(value, site)
        } else {
            self.snapshot(value, site)
        }
    }

    fn option_cell_payload(&self, ty: &Node) -> Option<Node> {
        let grouped = product::transparent_type_group(ty, false);
        let ty = grouped.as_ref().unwrap_or(ty);
        let alias = super::super::aliases::atomic(ty)
            .then(|| self.types_at(ty).aliases.declared_at(ty))
            .flatten();
        self.option_column_argument(alias.as_ref().unwrap_or(ty))
    }

    pub(super) fn cell(
        &mut self,
        env: &Env,
        value: &Data,
        site: &Node,
        initializer: &Node,
        annotation: Option<&Node>,
    ) -> Check<Data> {
        let owner = Rc::downgrade(self.region.get_or_insert_default());
        let planned = annotation.is_none()
            && self.decisions.float_cells.get(site) == Some(&true)
            && matches!(value, Data::Scalar(from, _) if from.below(Base::Float));
        let storage;
        let value = if planned {
            storage = self.reference_value(value.clone(), Base::Float, initializer)?;
            &storage
        } else {
            value
        };
        // Allocate the solved row width before the first read, even
        // when no iteration executes. A computed list keeps its slots.
        let top_list = if annotation.is_some_and(|ty| self.top_list_annotation(ty)) {
            Some(rows::AnyPosition::Item)
        } else {
            let source = value.list_position();
            let solved = self.decisions.top_lists.get(site);
            if annotation.is_none()
                && source
                    .zip(solved)
                    .is_some_and(|(existing, plan)| existing.keeps_product_slots(plan))
            {
                source.cloned()
            } else {
                solved.or(source).cloned()
            }
        };
        // An open sibling has no portable type for the next root.
        // Keep its existing column or per-position storage in that case.
        let declared = annotation.and_then(|ty| {
            let arg = self.annotation_list_argument(ty).ok()?;
            self.stored_item_position(&one(&arg, K::TypeExpression).ok()?)
        });
        let top_list = declared
            .or_else(|| top_list.filter(rows::AnyPosition::closed))
            .or_else(|| {
                if annotation.is_some() {
                    return None;
                }
                // An empty seed may only have the item layout inferred
                // from its later writes. With an actual seed, preserve
                // an existing view or recover the stored literal layout.
                self.decisions
                    .column_plans
                    .get(site)
                    .and_then(|plan| plan.list_position(None, None, &|_| None, |_| None))
                    .or_else(|| {
                        value
                            .list_position()
                            .filter(|position| !position.whole_item() && position.has_slots())
                            .cloned()
                    })
                    .or_else(|| self.stored_literal_position(value, site))
            });
        let projection = self.decisions.top_cells.get(site).cloned().or_else(|| {
            let ty = annotation?;
            let grouped = product::transparent_type_group(ty, false);
            if self.denotes_top(grouped.as_ref().unwrap_or(ty)) {
                Some(Rc::new(rows::ItemCenter::Any))
            } else {
                self.option_cell_payload(ty)?;
                self.annotated_item_position(ty)?.center().map(Rc::new)
            }
        });
        let (shape, pending) = if projection.is_some() || top_list.is_some() {
            (None, None)
        } else {
            self.cell_columns(env, site, value, annotation)
        };
        let slots = if let Some(center) = &projection {
            self.copy_cell_value(value, center, CopyCell::Allocate, site)?
        } else if let Some(top) = top_list {
            self.boxed_list_cell(value, top, site)?
        } else if annotation.is_some_and(|ty| self.stored_list_annotation(ty))
            || matches!(shape, Some(columns::First::Stored))
            || annotation.is_none() && self.stored_writers(value)
        {
            self.boxed_list_cell(value, rows::AnyPosition::Alternatives(None), site)?
        } else if let Some(columns::First::Row(shape)) = shape {
            // Preserve nonempty tag and length columns. Only a literal
            // empty child can acquire its shape from a later assignment.
            let columns = if let Data::Columns(cols) = value {
                let mut cols = cols.clone();
                cols.complete(self, &shape).ok_or_else(|| mismatch(site))?;
                Data::Columns(cols)
            } else {
                self.empty_columns(shape)
            };
            self.snapshot(&columns, site)?
        } else if let Some(ty) = annotation
            && matches!(
                value,
                Data::Symbol(..) | Data::Variant(..) | Data::Record(None, _) | Data::Tuple(_)
            )
            && let Some(shape) = self.option_cell_shape(ty)
        {
            let slots = self.item_slots(&shape, site)?;
            // Seed the transfer slots of non-option siblings too. Unlike
            // snapshot registers they have no initializer supplying a type.
            self.write_joined(&slots, value.clone(), site)?;
            slots
        } else if value.callable() {
            self.declare_function_cell(value, site)?
        } else {
            self.snapshot_for_update(value, site)?
        };
        if let Some(ty) = annotation {
            self.arrays.annotation(&slots, ty, site, true);
        }
        let numeric_center = annotation.and_then(|ty| {
            let grouped = product::transparent_type_group(ty, false);
            let ty = grouped.as_ref().unwrap_or(ty);
            if !super::super::aliases::atomic(ty) || !has_tokens(ty, [K::Identifier]) {
                return None;
            }
            let base = self
                .types_at(ty)
                .aliases
                .primitive_at(ty, &identifier(ty).ok()?)?;
            (matches!(base, Base::Rat | Base::Float) && slots.upper_tag() == Some(base))
                .then_some(base)
        });
        let id = self.next_cell;
        self.next_cell += 1;
        Ok(Data::Cell(Rc::new(Reference {
            selected: tag(id),
            targets: BTreeMap::from([(
                id,
                Rc::new(Location {
                    owner,
                    pending,
                    slots,
                    numeric_center,
                    projection,
                    initializer: initializer.clone(),
                    annotation: annotation.cloned(),
                }),
            )]),
        })))
    }

    // Each top-level statement has its own source graph. When an earlier
    // declaration is a captured cell, use that location's written type.
    // A selected reference has this view only if all targets agree.
    pub(super) fn written_field_center(&self, target: &Data, path: &[Node]) -> Option<Base> {
        let Data::Cell(reference) = target else {
            return None;
        };
        let center = |loc: &Location| {
            let ty = self.required_written_field(loc.annotation.as_ref()?, path)?;
            if !super::super::aliases::atomic(&ty) || !has_tokens(&ty, [K::Identifier]) {
                return None;
            }
            let base = self
                .types_at(&ty)
                .aliases
                .primitive_at(&ty, &identifier(&ty).ok()?)?;
            matches!(base, Base::Rat | Base::Float).then_some(base)
        };
        let mut targets = reference.targets.values();
        let base = center(targets.next()?)?;
        targets.all(|loc| center(loc) == Some(base)).then_some(base)
    }

    pub(super) fn pick(&mut self, branch: usize, yes: Rc<Reference>, no: Rc<Reference>) -> Data {
        if Rc::ptr_eq(&yes, &no) {
            return Data::Cell(yes);
        }
        let Step::Unless { test, .. } = self.steps[branch] else {
            unreachable!()
        };
        let selected = self.push(
            Expr::Branch(
                Box::new(Expr::Read(test + 1)),
                Box::new(yes.selected.clone()),
                Box::new(no.selected.clone()),
            ),
            Event::Private,
        );
        let mut targets = yes.targets.clone();
        targets.extend(no.targets.iter().map(|(&k, v)| (k, v.clone())));
        Data::Cell(Rc::new(Reference { selected, targets }))
    }

    fn selected(&mut self, place: &Reference, key: usize, site: &Node) -> Check<usize> {
        let test = self.store(
            Base::Bool,
            Expr::Binary(Op::Eq, Box::new(place.selected.clone()), Box::new(tag(key))),
        );
        self.unless(test, site)
    }

    pub(super) fn read_cell(&mut self, place: &Reference, site: &Node) -> Check<Data> {
        let mut slots = place.targets.iter();
        let (_, first) = slots.next().expect("a reference has a target");
        let mut result = self.read_location(first, site)?;
        for (&key, loc) in slots {
            let branch = self.selected(place, key, site)?;
            let value = self.read_location(loc, site)?;
            self.patch(branch);
            result = self.merge(branch, value, result, site)?;
        }
        Ok(result)
    }

    fn write_cell(
        &mut self,
        dst: &Data,
        mut rhs: Data,
        whole: Option<&Location>,
        site: &Node,
    ) -> Check<()> {
        // A patch supplies a whole new product. Check the written view
        // at the storage boundary, including list versus array fields
        // and numeric widths, even for an inlined updater.
        if let Some(ty) = whole.and_then(|loc| loc.annotation.as_ref())
            && (matches!(dst, Data::Tuple(_) | Data::Record(None, _))
                || matches!(dst, Data::Columns(c) if lists::has_record_view(&c.shape))
                || matches!(dst, Data::Variant(..))
                    && matches!(rhs, Data::Symbol(..) | Data::Variant(..) | Data::Choice(_))
                    && self.option_cell_payload(ty).is_some())
        {
            rhs = self.expect(rhs, ty, site)?;
        }
        if whole.is_some_and(|loc| loc.projection.is_some()) {
            return self.write_projected_cell(dst, rhs, site);
        }
        let numeric_center = whole.and_then(|loc| {
            loc.numeric_center.or_else(|| match (dst, &rhs) {
                // Keep the existing scalar register when widening a write.
                (Data::Scalar(base @ (Base::Rat | Base::Float), _), Data::Scalar(from, _))
                    if from != base && from.below(*base) =>
                {
                    Some(*base)
                }
                _ => None,
            })
        });
        if let Some(base) = numeric_center
            && match &rhs {
                Data::Scalar(from, _) => *from != base && from.below(base),
                // A captured value may have no layout yet. Use the same checked
                // scalar crossing rather than copying its register unconverted.
                Data::Inferred(..) | Data::Pending(_) => true,
                _ => false,
            }
        {
            rhs = self.reference_value(rhs, base, site)?;
        }
        match dst {
            Data::Closure(to) if rhs.callable() => self.write_function(*to, rhs, site),
            _ => self.write(dst, rhs, site),
        }
    }

    pub(super) fn update(
        &mut self,
        place: &Reference,
        index: Option<(&[Access], Expr)>,
        rhs: Data,
        site: &Node,
    ) -> Check<()> {
        for (&key, loc) in &place.targets {
            if loc.pending.is_some() {
                self.first_write(loc, &rhs, index.is_none(), site)?;
            }
            let dst = loc.get(site)?;
            let gate = (place.targets.len() > 1)
                .then(|| self.selected(place, key, site))
                .transpose()?;
            if let Some((path, i)) = &index {
                if path.is_empty()
                    && matches!(
                        loc.projection.as_deref(),
                        Some(rows::ItemCenter::Any | rows::ItemCenter::Product(..))
                    )
                {
                    return Err(mismatch(site));
                }
                let field = self.writable_field(dst, path, site)?;
                self.write_item(field, i.clone(), rhs.clone(), loc.column_view(), site)?;
            } else if let Data::Segments(parts) = dst {
                self.write_boxed_list(parts, None, rhs.clone(), site)?;
            } else if gate.is_none() {
                return self.write_cell(dst, rhs, Some(loc), site);
            } else {
                self.write_cell(dst, rhs.clone(), Some(loc), site)?;
            }
            if let Some(gate) = gate {
                self.patch(gate);
            }
        }
        Ok(())
    }
}

impl Location {
    fn get(&self, site: &Node) -> Check<&Data> {
        // Block handlers are live for the enclosing elaboration only.
        // Passing an alias through an intervening call does not rebind it.
        self.owner
            .upgrade()
            .ok_or_else(|| error(site, Cause::UnhandledReference))?;
        Ok(self
            .pending
            .as_ref()
            .and_then(|p| p.slots())
            .unwrap_or(&self.slots))
    }
}
