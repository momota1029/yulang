//! A structural list stores values (including protected closures) with
//! their original representations. Pattern tails share the backing array.
use super::super::super::children;
use super::*;

/// A scalar beside a recursive child. Its position is part of the
/// element type even when a list is empty.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in super::super) struct Entry {
    pub base: Base,
    pub scalar: usize,
}

impl Entry {
    pub(in super::super) fn split<'a>(&self, value: &'a Data) -> Option<(&'a Data, &'a Data)> {
        let Data::Tuple(pair) = value else {
            return None;
        };
        (pair.len() == 2).then(|| (&pair[self.scalar], &pair[1 - self.scalar]))
    }

    pub(in super::super) fn pair<T>(&self, key: T, value: T) -> [T; 2] {
        if self.scalar == 0 {
            [key, value]
        } else {
            [value, key]
        }
    }
}

#[derive(Clone)]
pub(in super::super) struct Items {
    storage: Rc<[Data]>,
    range: std::ops::Range<usize>,
    owner: Option<TreeFamily>,
    // A finite fold starting at [] has no established column layout.
    collecting: bool,
    pub(in super::super) top: Option<rows::AnyPosition>,
    pub(in super::super) entry: Option<Entry>,
}

impl std::ops::Deref for Items {
    type Target = [Data];

    fn deref(&self) -> &[Data] {
        &self.storage[self.range.clone()]
    }
}

impl Items {
    pub(super) fn new(values: Vec<Data>, owner: Option<TreeFamily>) -> Self {
        Self {
            range: 0..values.len(),
            storage: values.into(),
            owner,
            collecting: false,
            entry: None,
            top: None,
        }
    }

    pub(super) fn literal(values: Vec<Data>, top: Option<rows::AnyPosition>) -> Self {
        Self {
            top,
            ..Self::new(values, None)
        }
    }

    pub(in super::super) fn accumulator() -> Self {
        Self {
            collecting: true,
            ..Self::new(Vec::new(), None)
        }
    }

    pub(in super::super) fn owner(&self) -> Option<TreeFamily> {
        self.owner
    }

    pub(super) fn trim(&self, front: usize, back: usize) -> Self {
        debug_assert!(front + back <= self.len());
        Self {
            range: self.range.start + front..self.range.end - back,
            ..self.clone()
        }
    }

    pub(in super::super) fn join(
        &self,
        other: &Self,
        values: Vec<Data>,
        site: &Node,
    ) -> Check<Data> {
        let owner = match (self.owner, other.owner) {
            (Some(a), Some(b)) if a != b || self.entry != other.entry => {
                return Err(mismatch(site));
            }
            (a, b) if a == b => a,
            _ => None,
        };
        let mut result = Self::new(values, owner);
        result.collecting = self.collecting && other.collecting;
        if self.top == other.top {
            result.top = self.top.clone();
        }
        if owner.is_some() {
            result.entry = self.entry;
        }
        Ok(Data::List(result))
    }

    pub(in super::super) fn rebuild(&self, values: Vec<Data>) -> Self {
        let mut items = Self::new(values, self.owner);
        items.collecting = self.collecting;
        items.entry = self.entry;
        items.top = self.top.clone();
        items
    }
}

impl Data {
    // Slices of immutable rows and dynamic runs carry the same solved
    // projection, even when a surrounding tuple owns the branch site.
    pub(in super::super) fn list_position(&self) -> Option<&rows::AnyPosition> {
        match self {
            Data::List(xs) => xs.top.as_ref(),
            Data::Segments(parts) => parts.first()?.top.as_ref(),
            _ => None,
        }
    }

    fn item_field_mut(
        &mut self,
        path: &rows::AnyPath,
        site: &Node,
        mut guard: impl FnMut(Data) -> Check<()>,
    ) -> Check<Option<&mut Data>> {
        let mut field = self;
        for (key, optional) in &path.keys {
            field = match (field, key) {
                (Data::Tuple(xs), rows::Field::Index(i)) => Rc::make_mut(xs).get_mut(*i),
                (Data::Record(_, xs), rows::Field::Name(k)) => {
                    match (*optional, Rc::make_mut(xs).get_mut(k)) {
                        (true, None) => return Ok(None),
                        (true, Some(Data::Optional(pair))) => {
                            let (flag, child) = Rc::make_mut(pair);
                            match flag {
                                Data::Scalar(_, Expr::Literal(Value::Bit(false))) => {
                                    return Ok(None);
                                }
                                Data::Scalar(_, Expr::Literal(Value::Bit(true))) => (),
                                _ => guard(flag.clone())?,
                            }
                            Some(child)
                        }
                        (_, other) => other,
                    }
                }
                _ => None,
            }
            .ok_or_else(|| mismatch(site))?;
        }
        Ok(Some(field))
    }

    pub(in super::super) fn elements(&self) -> &[Data] {
        match self {
            Data::List(xs) => xs,
            Data::Tuple(xs) => xs,
            Data::Constructor(_, xs) => xs,
            _ => unreachable!("positional product"),
        }
    }

    pub(in super::super) fn elements_mut(&mut self) -> &mut [Data] {
        match self {
            Data::List(xs) => {
                if xs.len() != xs.storage.len() && Rc::strong_count(&xs.storage) > 1 {
                    *xs = xs.rebuild(xs.to_vec());
                }
                &mut Rc::make_mut(&mut xs.storage)[xs.range.clone()]
            }
            Data::Tuple(xs) => Rc::make_mut(xs),
            Data::Constructor(_, xs) => Rc::make_mut(xs).as_mut_slice(),
            _ => unreachable!("positional product"),
        }
    }
}

impl Driver<'_> {
    // A heterogeneous concatenation cannot use one column layout.
    // Only expand rows whose outer length follows from an immutable
    // writer. The expressions that supplied them have already run.
    pub(super) fn item_count(&self, value: &Data) -> Option<usize> {
        if let Data::List(xs) = value {
            return Some(xs.len());
        }
        let first = arrays::Uses::sequence_register(value)?;
        let mut stack = smallvec::SmallVec::<[usize; 4]>::from_slice(&[first]);
        let mut len: usize = 0;
        let mut left = rows::TREE_LIMIT;
        while let Some(slot) = stack.pop() {
            left = left.checked_sub(1)?;
            let writer = self.list_writer(slot)?;
            if matches!(writer, Writer::Empty | Writer::EmptyBuild(_)) {
                continue;
            }
            let pc = writer.builder()?;
            let Step::List(inst) = &self.steps[pc] else {
                return None;
            };
            match &inst.op {
                ListOp::Pack(items) | ListOp::Lengths(items) => {
                    len = len.checked_add(items.len())?
                }
                ListOp::Alias(src) if matches!(writer, Writer::View(_)) && *src < slot => {
                    stack.push(*src);
                }
                ListOp::Append(a, b) if *a < slot && *b < slot => stack.extend([*a, *b]),
                _ => return None,
            }
        }
        Some(len)
    }

    pub(in super::super) fn append_items(
        &mut self,
        a: &Data,
        b: &Data,
        site: &Node,
    ) -> Check<Data> {
        let mut result = self.combine_items(a, b, site)?;
        // §6.5. Addition shares the element bound of both operands,
        // even for an empty stored sequence. A spread calls combine_items
        // directly to construct a fresh array with its own bounds.
        if matches!(result, Data::List(_)) {
            for input in [a, b] {
                if let Data::List(xs) = input
                    && let Some(owner) = xs.owner
                {
                    result = self.demand_children(result, owner, xs.entry, site)?;
                }
            }
        }
        Ok(result)
    }

    pub(super) fn combine_items(&mut self, a: &Data, b: &Data, site: &Node) -> Check<Data> {
        let top = self
            .decisions
            .top_lists
            .get(site)
            .or_else(|| a.list_position())
            .or_else(|| b.list_position())
            .cloned();
        let collecting = matches!(a, Data::List(xs) if xs.collecting)
            || matches!(b, Data::List(xs) if xs.collecting);
        let (Some(left), Some(right)) = (self.item_count(a), self.item_count(b)) else {
            return self.append_segments(a, b, top, site);
        };
        // A chain of self-appends can double the expanded tree at each step.
        if left.saturating_add(right) > rows::TREE_LIMIT {
            return self.append_segments(a, b, top, site);
        }
        let mut values = Vec::with_capacity(left + right);
        for (value, len) in [(a, left), (b, right)] {
            if let Data::List(items) = value {
                values.extend_from_slice(items);
                continue;
            }
            for i in 0..len {
                let key = Expr::Literal(Value::Num(i.into()));
                values.push(match value {
                    Data::Sequence(xs) => self.list_index(*xs, key),
                    Data::Columns(cols) => {
                        let key = self.slot(key);
                        cols.read(self, key, false, site)?
                    }
                    _ => return Err(mismatch(site)),
                });
            }
        }
        // A finite structural result can keep each item directly.
        // The list gets no new any projection from concatenation.
        Ok(Data::List(Items {
            collecting,
            ..Items::literal(values, top)
        }))
    }

    // §2.1. An indexed function is a value. Reuse the protected
    // producer join so that only the selected item's environment moves
    // to the result. Neither reading the list nor indexing calls it.
    pub(super) fn index_items(&mut self, items: &Items, index: Expr, site: &Node) -> Check<Data> {
        let number = |i: usize| Expr::Literal(Value::Num(i.into()));
        let lo = self.slot(number(0));
        let hi = self.slot(number(items.len()));
        let key = self.slot(index);
        let offset = self.element(ListOp::CheckedOffset { lo, hi, key }, number(0));
        // The bounds check above remains live even for [] or [x].
        match &**items {
            [] => return Ok(Data::Never(None)),
            [item] => return Ok(item.clone()),
            _ => {}
        }
        let index = self.slot(offset);
        let dispatch = self.steps.len();
        self.steps.push(Step::Jump(usize::MAX));
        let mut targets = Vec::with_capacity(items.len());
        let mut producers = Vec::with_capacity(items.len());
        for item in items.iter() {
            let entry = self.steps.len();
            targets.push(entry);
            self.steps.push(Step::Jump(usize::MAX));
            producers.push((Some(entry), item.clone()));
        }
        self.steps[dispatch] = Step::Switch {
            index,
            targets: targets.into_boxed_slice(),
        };
        self.join_items(producers, items.top.as_ref(), site)
    }

    // An indexed list of lists may itself need a selection of columns.
    // Keep the selected member's length and bounds for the next index.
    pub(super) fn join_items(
        &mut self,
        producers: Vec<(Option<usize>, Data)>,
        top: Option<&rows::AnyPosition>,
        site: &Node,
    ) -> Check<Data> {
        if let Some(top) = top {
            let value = self.join_produced_choices(producers, site)?;
            return self.project_item(value, top, site);
        }
        if let Some((_, first)) = producers.first()
            && producers.iter().all(|(_, v)| v.is_sequence())
            && producers.iter().any(|(_, v)| match (first, v) {
                (Data::Columns(a), Data::Columns(b)) => a.shape != b.shape,
                (Data::Sequence(_), Data::Sequence(_)) => false,
                _ => true,
            })
        {
            let pos = producers
                .iter()
                .find_map(|(_, v)| v.list_position().cloned());
            let producers = producers
                .into_iter()
                .map(|(pc, v)| (pc, self.freeze_list(v, pos.as_ref())))
                .collect();
            let value = self.join_produced_choices(producers, site)?;
            return self.selected_list(value, pos, site);
        }
        self.join_produced_closures(producers, site)
    }

    // A captured field loses its writer just like a captured nested
    // list. Freeze a known empty sequence before closing the entire row.
    pub(in super::super) fn freeze_item(
        &self,
        mut value: Data,
        top: &rows::AnyPosition,
        site: &Node,
    ) -> Check<Data> {
        match top {
            rows::AnyPosition::ListElement { element, .. } => {
                return Ok(self.freeze_list(value, Some(element)));
            }
            rows::AnyPosition::ProductFields { paths, .. } => {
                for path in paths.iter() {
                    let rows::AnyPosition::ListElement { element, .. } = &path.position else {
                        continue;
                    };
                    if let Some(field) = value.item_field_mut(path, site, |_| Ok(()))? {
                        *field = self.freeze_list(field.clone(), Some(element));
                    }
                }
            }
            rows::AnyPosition::Item
            | rows::AnyPosition::Alternatives(_)
            | rows::AnyPosition::OptionPayload { .. } => {}
        }
        Ok(value)
    }

    // Capture an opaque payload only when all its enclosing keys
    // are present. A missing field has no registers to inspect.
    fn project_field(
        &mut self,
        row: &mut Data,
        path: &rows::AnyPath,
        site: &Node,
        project: impl FnOnce(&mut Self, Data) -> Check<Data>,
    ) -> Check<()> {
        let mut guards = Vec::new();
        if let Some(field) = row.item_field_mut(path, site, |flag| {
            guards.push(self.unless(flag, site)?);
            Ok(())
        })? {
            *field = project(self, field.clone())?;
        }
        for gate in guards.into_iter().rev() {
            self.patch(gate);
        }
        Ok(())
    }

    // Keep the tag outside its packet. Restore a projected row or nested
    // list only in the arm where a payload was actually written.
    pub(in super::super) fn project_option(
        &mut self,
        value: Data,
        owner: usize,
        payload: &rows::AnyPosition,
        site: &Node,
    ) -> Check<Data> {
        let check = |d: &mut Self, v: Data| {
            let Data::Symbol(Tag::Enum(k), x) = v else {
                return Err(mismatch(site));
            };
            if k.owner != owner {
                return Err(mismatch(site));
            }
            let x = x
                .map(|item| {
                    let v = d.choice_value(Rc::unwrap_or_clone(item), site)?;
                    d.project_item(v, payload, site).map(Rc::new)
                })
                .transpose()?;
            Ok(Data::Symbol(Tag::Enum(k), x))
        };
        match value {
            Data::Variant(i, origin) => self.dispatch_variant(i, origin, site, check),
            _ => check(self, value),
        }
    }

    pub(super) fn project_item(
        &mut self,
        value: Data,
        top: &rows::AnyPosition,
        site: &Node,
    ) -> Check<Data> {
        match top {
            rows::AnyPosition::Item | rows::AnyPosition::Alternatives(_) => Ok(value),
            rows::AnyPosition::OptionPayload { owner, payload } => {
                let Data::Choice(slot) = value else {
                    return Err(mismatch(site));
                };
                self.dispatch(slot, site, |d, v| {
                    d.project_option(v, *owner, payload, site)
                })
            }
            rows::AnyPosition::ListElement { element, .. } => {
                self.selected_list(value, Some(element.as_ref().clone()), site)
            }
            rows::AnyPosition::ProductFields { paths, .. } => {
                let Data::Choice(slot) = value else {
                    return Err(mismatch(site));
                };
                let mut row = self.dispatch(slot, site, |d, mut value| {
                    // Pack fields independently before merging rows. A list
                    // field keeps its own length and physical layout.
                    for path in paths.iter() {
                        d.project_field(&mut value, path, site, |d, v| d.choice_value(v, site))?;
                    }
                    Ok(value)
                })?;
                for path in paths.iter() {
                    if !path.position.whole_item() {
                        self.project_field(&mut row, path, site, |d, v| {
                            d.project_item(v, &path.position, site)
                        })?;
                    }
                }
                Ok(row)
            }
        }
    }

    // Structural tags are stored as the selected value, without the
    // nominal owner or the fixed fields of a product column.
    pub(in super::super) fn demand_symbol_list(
        &mut self,
        arg: Data,
        tags: &Node,
        site: &Node,
        caller: Option<&Env>,
    ) -> Check<Data> {
        let items = match arg {
            Data::List(xs) if xs.owner.is_none() => xs
                .iter()
                .map(|x| match x {
                    Data::Never(_) => Ok(x.clone()),
                    _ => self.symbol_argument(x.clone(), tags, site, caller),
                })
                .collect::<Check<_>>()?,
            Data::Sequence(i) if self.general_empty(i) => Vec::new(),
            _ => return Err(mismatch(site)),
        };
        Ok(Data::List(Items::new(items, None)))
    }

    // StoredLists.sound. Inspect only the owner. Opening fields here
    // would risk changing the visibility of a stored callback.
    pub(in super::super) fn demand_enum_list(
        &self,
        arg: Data,
        owner: usize,
        site: &Node,
    ) -> Check<Data> {
        self.demand_family_list(arg, TreeFamily::Enum(owner), site)
    }

    pub(in super::super) fn demand_family_list(
        &self,
        arg: Data,
        owner: TreeFamily,
        site: &Node,
    ) -> Check<Data> {
        self.demand_children(arg, owner, None, site)
    }

    pub(in super::super) fn demand_children(
        &self,
        arg: Data,
        owner: TreeFamily,
        entry: Option<Entry>,
        site: &Node,
    ) -> Check<Data> {
        match arg {
            Data::Packed(xs) if xs.owner == owner && xs.entry == entry => {
                return Ok(Data::Packed(xs));
            }
            Data::List(mut xs) => {
                let valid = match xs.owner {
                    Some(other) => other == owner && xs.entry == entry,
                    None => xs.iter().all(|v| {
                        let v = if let Some(entry) = entry {
                            let Some((key, child)) = entry.split(v) else {
                                return false;
                            };
                            if key.clone().require(entry.base, site).is_err() {
                                return false;
                            }
                            child
                        } else {
                            v
                        };
                        matches!(v, Data::Never(_))
                            || match owner {
                                TreeFamily::Enum(id) => self.all_tags(
                                    v,
                                    |tag| matches!(tag, Tag::Enum(k) if k.owner == id),
                                ),
                                TreeFamily::Struct(id) => self.tree_record_id(v) == Some(id),
                            }
                    }),
                };
                if valid {
                    xs.owner = Some(owner);
                    xs.entry = entry;
                    return Ok(Data::List(xs));
                }
            }
            Data::Sequence(i) if Completion::Annotated.accepts(self, i) => {
                let mut xs = Items::new(Vec::new(), Some(owner));
                xs.entry = entry;
                return Ok(Data::List(xs));
            }
            _ => (),
        }
        Err(mismatch(site))
    }

    pub(in super::super) fn entry_type(&self, item: &Node) -> Option<(TreeFamily, Entry)> {
        let group = one(item, K::ParenthesizedTypeGroup).ok()?;
        let args = children(&group, [K::TypeExpression; 2]).ok()?;
        for scalar in [0, 1] {
            let key = ungroup_element(args[scalar].clone()).ok()?;
            let child = ungroup_element(args[1 - scalar].clone()).ok()?;
            if !super::super::super::aliases::atomic(&key) {
                continue;
            }
            let Some(base) = self
                .types_at(&key)
                .aliases
                .primitive_at(&key, &identifier(&key).ok()?)
            else {
                continue;
            };
            let owner = if let Some(id) = self.closed_enum_annotation(&child) {
                TreeFamily::Enum(id)
            } else {
                let linked = self.link.and_then(|l| l.structure_annotation(&child));
                if linked.is_none() && child.first_child().is_some() {
                    continue;
                }
                let name = identifier(&child).ok()?;
                let layout = self
                    .attached
                    .layouts
                    .get(self.annotated_layout(&child, &name))?;
                if !layout.recursive || layout.arity != 0 {
                    continue;
                }
                TreeFamily::Struct(layout.id)
            };
            return Some((owner, Entry { base, scalar }));
        }
        None
    }
}
