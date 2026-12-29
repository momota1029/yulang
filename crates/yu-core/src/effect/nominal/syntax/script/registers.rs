//! Scalar locations for control joins and non-escaping mutable locals.
//! Snapshot each leaf on a read, so subsequent writes cannot affect aliases.
use super::*;

mod nominal;
#[cfg(test)]
mod observations;

// DispatchRegisters.Tag. An upper bound is enough for dictionary selection.
// Only an exact representation can be used without a conversion.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ScalarTag {
    Exact(Base),
    Upper(Option<Base>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Write {
    Assign,
    ProjectedCell,
    Join,
    Packet,
}

// Runtime shapes a join can tell apart. A join within one family keeps its
// own shared representation; different families keep the selected member.
#[derive(PartialEq, Eq)]
enum Family<'a> {
    Scalar,
    Nominal(&'a str),
    Record,
    Enum,
    Tuple(usize),
    List,
    Function,
    Choice,
}

impl Data {
    // DispatchRegisters.Tag.{recover_maximal,unchanged}. The selection
    // is a pure table read. Only missing or widenable tags need it.
    #[inline]
    pub(super) fn recover_representation(&mut self, select: impl FnOnce() -> Option<Base>) {
        match self {
            Self::Scalar(b, _) | Self::Inferred(_, Some(b)) => match b {
                Base::Bool | Base::Str | Base::Float => return,
                Base::Int | Base::Rat => (),
            },
            Self::Inferred(_, None) => (),
            _ => return,
        }
        if let Some(key) = select() {
            self.apply_scalar_key(key);
        }
    }

    // Keep the move of the payload out of the common lookup miss.
    #[inline(never)]
    fn apply_scalar_key(&mut self, key: Base) {
        let tag = self.scalar_tag();
        let next = tag.recover(Some(key));
        if next != tag
            && let Self::Scalar(_, expr) | Self::Inferred(expr, _) = self
        {
            *self = next.data(std::mem::replace(expr, Expr::Read(0)));
        }
    }

    pub(super) fn needs_choice(&self, other: &Self) -> bool {
        matches!((self.family(), other.family()), (Some(a), Some(b)) if a != b || a == Family::Choice)
    }

    // None for a value whose shape is still open or which has its own rule
    // at a join, such as a reference or an optional field.
    fn family(&self) -> Option<Family<'_>> {
        Some(match self {
            Self::Choice(_) => Family::Choice,
            Self::Scalar(..) | Self::Inferred(..) => Family::Scalar,
            v if v.is_reference() => return None,
            Self::Record(Some(owner), _) => Family::Nominal(owner),
            Self::Range(_) => Family::Nominal("range"),
            Self::Record(None, _) => Family::Record,
            Self::Symbol(..) | Self::Variant(..) => Family::Enum,
            Self::Tuple(xs) => Family::Tuple(xs.len()),
            Self::List(_)
            | Self::Segments(_)
            | Self::ListView(_)
            | Self::Packed(_)
            | Self::Sequence(_)
            | Self::Dense(_)
            | Self::Columns(_) => Family::List,
            Self::Restricted(_, value) if !matches!(value.family(), Some(Family::Function)) => {
                return None;
            }
            v if v.dispatchable() => Family::Function,
            _ => return None,
        })
    }
}

impl ScalarTag {
    fn bound(self) -> Option<Base> {
        match self {
            Self::Exact(b) => Some(b),
            Self::Upper(b) => b,
        }
    }

    // DispatchRegisters.missing_iff. A computed scalar may no longer
    // carry a tag. Only a key from the solved table can fill that gap.
    pub(super) fn recover(self, selected: Option<Base>) -> Self {
        match selected {
            Some(target)
                if self
                    .bound()
                    .is_none_or(|old| old != target && old.below(target)) =>
            {
                Self::Upper(Some(target))
            }
            _ => self,
        }
    }

    // A dictionary body is specialized to its selection. Ordinary
    // recursive functions can receive different tags on the next call.
    pub(super) fn prepare(self, fixed: bool) -> Self {
        if fixed { self } else { Self::Upper(None) }
    }

    // DispatchRegisters.Tag.reentrant. A back edge can bring a payload of
    // this key which has not been converted yet. The entry value alone
    // cannot promise that every later one is already rat or float.
    pub(super) fn reentrant(self) -> Self {
        match self {
            Self::Exact(b @ (Base::Rat | Base::Float)) => Self::Upper(Some(b)),
            tag => tag,
        }
    }

    // DispatchRegisters.Tag.completed. A projection or arithmetic can
    // lose the tag of a payload. If the solved table forces no wider key
    // either, only the key fixed at the entry is left. int, str and bool
    // have no narrower payload, so the caller can check that kind without
    // converting anything.
    pub(super) fn completes(self, incoming: Self) -> Option<Base> {
        self.bound()
            .filter(|b| matches!(b, Base::Int | Base::Str | Base::Bool))
            .filter(|_| matches!(incoming, Self::Upper(None)))
    }

    // DispatchRegisters.Tag.accepts_iff. Keep exact storage distinct
    // from a key whose payload still needs conversion at the use.
    pub(super) fn accepts(self, incoming: Self) -> bool {
        match self {
            Self::Exact(a) => matches!(incoming, Self::Exact(b) if a == b),
            Self::Upper(Some(a)) => incoming.bound() == Some(a),
            Self::Upper(None) => true,
        }
    }

    pub(super) fn join(self, other: Self) -> Self {
        if let (Self::Exact(a), Self::Exact(b)) = (self, other)
            && a == b
        {
            return self;
        }
        Self::Upper(
            self.bound()
                .zip(other.bound())
                .and_then(|(a, b)| Union::atom(a).join(Union::atom(b)).canonical().sole_atom()),
        )
    }

    pub(super) fn data(self, expr: Expr) -> Data {
        match self {
            Self::Exact(b) => Data::Scalar(b, expr),
            Self::Upper(b) => Data::Inferred(expr, b),
        }
    }
}

impl Driver<'_> {
    // A branch or a handler return may supply different keys on each
    // path. Only keys present on both sides need a payload join.
    fn merge_records(
        &mut self,
        branch: usize,
        a: Rc<Fields>,
        b: Rc<Fields>,
        site: &Node,
    ) -> Check<Data> {
        let mut fields = Fields::new();
        let mut keys: Vec<_> = a.keys().chain(b.keys()).collect();
        keys.sort_unstable();
        keys.dedup();
        for key in keys {
            let value = match (a.get(key), b.get(key)) {
                (Some(x), Some(y)) => self.merge(branch, x.clone(), y.clone(), site)?,
                (x, y) => self.merge_optional(branch, x, y, site)?,
            };
            fields.insert(key.clone(), value);
        }
        Ok(Data::Record(None, Rc::new(fields)))
    }

    // ScriptFieldJoin.transfer. A field with just one producer keeps its
    // original storage. The other path has no payload to copy or inspect.
    // A later join can have two producers but still select an absent field.
    fn merge_optional(
        &mut self,
        branch: usize,
        x: Option<&Data>,
        y: Option<&Data>,
        site: &Node,
    ) -> Check<Data> {
        fn split(v: Option<&Data>) -> (Data, Option<&Data>) {
            match v {
                Some(Data::Optional(pair)) => (pair.0.clone(), Some(&pair.1)),
                _ => (Data::literal(Value::Bit(v.is_some())), v),
            }
        }
        let (p, x) = split(x);
        let (q, y) = split(y);
        let present = self.merge(branch, p, q, site)?;
        let value = match (x, y) {
            (Some(x), Some(y)) => {
                let gate = self.unless(present.clone(), site)?;
                let value = self.merge(branch, x.clone(), y.clone(), site)?;
                self.patch(gate);
                value
            }
            (Some(v), None) | (None, Some(v)) => v.clone(),
            (None, None) => unreachable!("key from the union of both records"),
        };
        Ok(Data::optional(present, value))
    }

    pub(super) fn slot(&mut self, e: Expr) -> usize {
        if let Expr::Read(i) = e {
            return i - 1;
        }
        self.push(e, Event::Private);
        self.cells.len() - 1
    }

    // §6.5 and Fresh.Interval.UnionFlow.ScriptJoin. The test is a stable
    // slot. Only the selected branch has populated its result cells.
    // Emit a lazy read for each leaf; do not force either tag on the other.
    pub(super) fn merge(
        &mut self,
        branch: usize,
        mut yes: Data,
        mut no: Data,
        site: &Node,
    ) -> Check<Data> {
        if let Some(xs) = self.gather_children(&yes, &no, Some(branch), site)? {
            return Ok(xs);
        }
        self.align_selected_columns(&mut yes, &mut no, Some(branch));
        if matches!(yes, Data::Record(Some(_), _) | Data::Variant(..))
            && let Some(id) = self.tree_record_id(&yes)
            && self.tree_record_id(&no) == Some(id)
        {
            return self.join_boxed(branch, yes, no, site);
        }
        if yes.is_sequence()
            && no.is_sequence()
            // The solved any may be an entire item, a field of it,
            // or the element of a nested list. Keep that projection
            // when selection has to preserve different list layouts.
            && (matches!(yes, Data::Segments(_)) || matches!(no, Data::Segments(_))
                || matches!(&yes, Data::List(xs) if xs.owner().is_none())
                || matches!(&no, Data::List(xs) if xs.owner().is_none())
                || self.decisions.top_lists.contains_key(site))
            && !matches!((&yes, &no), (Data::Sequence(_), Data::Sequence(_)))
            && !matches!((&yes, &no), (Data::Columns(a), Data::Columns(b)) if a.shape == b.shape)
        {
            return self.select_segments(branch, yes, no, site);
        }
        if yes.needs_choice(&no) {
            return self.join_choice(branch, yes, no, site);
        }
        match (yes, no) {
            (Data::Never(_), x) | (x, Data::Never(_)) => Ok(x),
            (x @ Data::Optional(_), y) | (x, y @ Data::Optional(_)) => {
                self.merge_optional(branch, Some(&x), Some(&y), site)
            }
            (Data::Record(Some(owner), a), Data::Record(Some(other), b)) if owner == other => {
                let fields = self.merge_nominal(branch, &owner, &a, &b, site)?;
                Ok(Data::Record(Some(owner), fields))
            }
            (Data::Record(None, a), Data::Record(None, b)) => {
                self.merge_records(branch, a, b, site)
            }
            (
                a @ (Data::Symbol(..) | Data::Variant(..)),
                b @ (Data::Symbol(..) | Data::Variant(..)),
            ) => self.join_boxed(branch, a, b, site),
            (Data::Callback(a), Data::Callback(b)) if Rc::ptr_eq(&a, &b) => {
                // Both branch bodies have already been lowered. Preserve
                // their effects, but do not repack the same callable: its
                // captured entry and handler window are already shared.
                Ok(Data::Callback(a))
            }
            (a, b) if a.dispatchable() && b.dispatchable() => self.join_boxed(branch, a, b, site),
            (Data::ListView(a), Data::ListView(b)) => {
                let items =
                    self.merge(branch, Rc::unwrap_or_clone(a), Rc::unwrap_or_clone(b), site)?;
                Ok(Data::ListView(Rc::new(items)))
            }
            (Data::Dense(a), Data::Dense(b)) => {
                let Step::Unless { test, .. } = self.steps[branch] else {
                    unreachable!()
                };
                let rows = match (a.rows, b.rows) {
                    (Some(x), Some(y)) => Some(self.select_list(test, x, y)),
                    (None, None) => None,
                    _ => return Err(mismatch(site)),
                };
                let data = self.select_list(test, a.data, b.data);
                self.weak.ties.extend([(data, a.data), (data, b.data)]);
                Ok(Data::Dense(dense::Operand { data, rows }))
            }
            // An open element can have a column layout on only one
            // branch. Select its segments before reading the join.
            (x @ Data::Columns(_), y @ Data::Sequence(_))
            | (x @ Data::Sequence(_), y @ Data::Columns(_)) => {
                self.select_segments(branch, x, y, site)
            }
            (Data::Columns(a), Data::Columns(b)) => {
                if a.shape != b.shape {
                    // Optional fields can have different payload layouts
                    // in the two arms. Keep each set of columns together,
                    // just as for an indexed selection of nested lists.
                    return self.select_segments(branch, Data::Columns(a), Data::Columns(b), site);
                }
                let Step::Unless { test, .. } = self.steps[branch] else {
                    unreachable!()
                };
                let mut cols = Vec::with_capacity(a.len());
                for (&x, &y) in a.iter().zip(b.iter()) {
                    cols.push(self.select_list(test, x, y));
                }
                Ok(Data::Columns(lists::Columns {
                    shape: a.shape,
                    slots: cols.into(),
                }))
            }
            (Data::Pending(a), Data::Pending(b)) => {
                let Step::Unless { test, .. } = self.steps[branch] else {
                    unreachable!()
                };
                self.delayed_binary(a, b, Some(test), site)
            }
            (x @ Data::Sequence(_), y) | (x, y @ Data::Sequence(_)) => {
                let (Data::Sequence(a), Data::Sequence(b)) =
                    (self.list_input(x), self.list_input(y))
                else {
                    return Err(mismatch(site));
                };
                let Step::Unless { test, .. } = self.steps[branch] else {
                    unreachable!()
                };
                Ok(Data::Sequence(self.select_list(test, a, b)))
            }
            (Data::Range(x), Data::Range(y)) => {
                let Step::Unless { test, .. } = self.steps[branch] else {
                    unreachable!()
                };
                let mut select = |a: Expr, b: Expr| {
                    self.push(
                        Expr::Branch(Box::new(Expr::Read(test + 1)), Box::new(a), Box::new(b)),
                        Event::Private,
                    )
                };
                let edges = x.edges.filter(|_| x.edges == y.edges);
                // Equal finite edges with two static ends need no runtime
                // flag. Keep that evidence for the finite list-spread path.
                let fixed_end = matches!(
                    edges,
                    Some([_, flow::Edge::Included | flow::Edge::Excluded])
                ) && x.end.is_some()
                    && y.end.is_some()
                    && x.bounded.is_none()
                    && y.bounded.is_none();
                let checked_start = edges
                    .is_none()
                    .then(|| select(x.index_start(), y.index_start()));
                let [a, flag, b] = Rc::unwrap_or_clone(x).fields();
                let [c, other, d] = Rc::unwrap_or_clone(y).fields();
                Ok(Data::Range(Rc::new(flow::Range {
                    edges,
                    start: select(a, c),
                    bounded: (!fixed_end).then(|| select(flag, other)),
                    end: Some(select(b, d)),
                    checked_start: checked_start.map(|expr| self.slot(expr)),
                })))
            }
            (Data::Cell(x), Data::Cell(y)) => Ok(self.pick(branch, x, y)),
            (left @ Data::Cell(_), right) | (left, right @ Data::Cell(_))
                if left.is_reference() && right.is_reference() =>
            {
                let fields = self.merge_reference_values(branch, left, right, site)?;
                Ok(Data::Record(Some(references::OWNER.into()), fields))
            }
            (Data::Label(x), Data::Label(y)) if x == y => Ok(Data::Label(x)),
            (Data::Abstract(x), Data::Abstract(y)) if x == y => Ok(Data::Abstract(x)),
            (a @ Data::Tuple(_), b @ Data::Tuple(_)) | (a @ Data::List(_), b @ Data::List(_)) => {
                let (left, right) = (a.elements(), b.elements());
                if left.len() != right.len() {
                    return Err(mismatch(site));
                }
                let items = left
                    .iter()
                    .zip(right.iter())
                    .map(|(x, y)| self.merge(branch, x.clone(), y.clone(), site))
                    .collect::<Check<Vec<_>>>()?;
                match (a, b) {
                    (Data::List(x), Data::List(y)) => x.join(&y, items, site),
                    _ => Ok(Data::Tuple(items.into())),
                }
            }
            (x, y) => {
                let x = self.scalar_input(x, site);
                let y = self.scalar_input(y, site);
                let Step::Unless { test, .. } = self.steps[branch] else {
                    unreachable!()
                };
                self.select_scalar(test, x, y, site)
            }
        }
    }

    pub(super) fn select_scalar(
        &mut self,
        test: usize,
        x: Data,
        y: Data,
        site: &Node,
    ) -> Check<Data> {
        let tag = x.scalar_tag().join(y.scalar_tag());
        let (_, left) = x.scalar(site)?;
        let (_, right) = y.scalar(site)?;
        let expr = Expr::Branch(
            Box::new(Expr::Read(test + 1)),
            Box::new(left),
            Box::new(right),
        );
        Ok(tag.data(self.push(expr, Event::Private)))
    }

    pub(super) fn snapshot(&mut self, v: &Data, site: &Node) -> Check<Data> {
        self.snapshot_with(v, site, &mut Self::freeze_choice)
    }

    pub(super) fn snapshot_for_update(&mut self, v: &Data, site: &Node) -> Check<Data> {
        self.snapshot_with(v, site, &mut Self::declare_choice)
    }

    pub(super) fn snapshot_accumulator(&mut self, v: &Data, site: &Node) -> Check<Data> {
        // FoldChoice.tagged_private. Only the private fold accumulator
        // may allocate a packet from an already captured choice here.
        // Ordinary references still need their own storage decision.
        self.snapshot_with(v, site, &mut |d, field, site| match field {
            Data::Choice(_) => d.any_cell(field.clone(), site),
            _ => d.declare_choice(field, site),
        })
    }

    fn snapshot_with(
        &mut self,
        v: &Data,
        site: &Node,
        choice: &mut impl FnMut(&mut Self, &Data, &Node) -> Check<Data>,
    ) -> Check<Data> {
        match v {
            Data::Symbol(..) | Data::Variant(..) | Data::Choice(_) => choice(self, v, site),
            Data::Packed(xs) => self.freeze_window(xs, site),
            // An unchanged function field is part of the static
            // environment. A different capture or protection is not
            // interchangeable on the back edge.
            Data::Function(_)
            | Data::Partial(_)
            | Data::Lambda(..)
            | Data::Callback(_)
            | Data::Label(_) => Ok(v.clone()),
            Data::Optional(pair) => {
                let flag = self.snapshot_with(&pair.0, site, choice)?;
                let gate = self.unless(flag.clone(), site)?;
                let payload = self.snapshot_with(&pair.1, site, choice)?;
                self.patch(gate);
                Ok(Data::optional(flag, payload))
            }
            Data::Record(owner, fields) => {
                // Use the same stable order for snapshots and writes, even
                // across aliases with independently constructed field maps.
                let mut items: Vec<_> = fields.iter().collect();
                items.sort_unstable_by_key(|(name, _)| *name);
                let copy = items
                    .into_iter()
                    .map(|(k, v)| Ok((k.clone(), self.snapshot_with(v, site, choice)?)))
                    .collect::<Check<Fields>>()?;
                Ok(Data::Record(owner.clone(), Rc::new(copy)))
            }
            Data::Dense(v) => {
                let data = self.copy_list(v.data);
                self.weak.ties.push((data, v.data));
                Ok(Data::Dense(dense::Operand {
                    data,
                    rows: v.rows.map(|i| self.copy_list(i)),
                }))
            }
            Data::Sequence(i) => Ok(Data::Sequence(self.copy_list(*i))),
            Data::Columns(xs) => Ok(Data::Columns(lists::Columns {
                shape: xs.shape.clone(),
                slots: xs.iter().map(|&x| self.copy_list(x)).collect(),
            })),
            Data::Pending(i) => Ok(self.delayed_copy(*i)),
            Data::Inferred(e, _) => Ok(self.inferred(e.clone())),
            Data::Scalar(ty, e) => Ok(self.store(*ty, e.clone())),
            Data::Tuple(_) | Data::List(_) => {
                let ys = v
                    .elements()
                    .iter()
                    .map(|x| self.snapshot_with(x, site, choice))
                    .collect::<Check<Vec<_>>>()?;
                Ok(if let Data::List(xs) = v {
                    Data::List(xs.rebuild(ys))
                } else {
                    Data::Tuple(ys.into())
                })
            }
            _ => Err(unsupported(site)),
        }
    }

    pub(super) fn write(&mut self, target: &Data, value: Data, site: &Node) -> Check<()> {
        self.write_value(target, value, site, Write::Assign)
    }

    // The target is the storage of a solved product or any location.
    // Only its dynamic fields accept a new representation on each write.
    pub(super) fn write_projected_cell(
        &mut self,
        target: &Data,
        value: Data,
        site: &Node,
    ) -> Check<()> {
        self.write_value(target, value, site, Write::ProjectedCell)
    }

    // Back edges and constructor captures constrain the same scalar
    // center on every path, including inside a tuple or record.
    pub(super) fn write_joined(&mut self, target: &Data, value: Data, site: &Node) -> Check<()> {
        self.write_value(target, value, site, Write::Join)
    }

    // Fields of a packet for any are private transfer slots. Two lists
    // sharing a representation need not have the same element type.
    pub(super) fn write_packet(&mut self, target: &Data, value: Data, site: &Node) -> Check<()> {
        self.write_value(target, value, site, Write::Packet)
    }

    // NestedColumns.optional_packet_update. Absence updates only the
    // bit. The previous payload is inaccessible until a present write.
    pub(super) fn write_optional_field(
        &mut self,
        slot: &(Data, Data),
        value: Option<&Data>,
        site: &Node,
        write: impl FnOnce(&mut Self, &Data, &Data) -> Check<()>,
    ) -> Check<()> {
        let (flag, payload) = match value {
            Some(Data::Optional(p)) => (p.0.clone(), Some(&p.1)),
            _ => (Data::literal(Value::Bit(value.is_some())), value),
        };
        self.write_packet(&slot.0, flag.clone(), site)?;
        if let Some(payload) = payload {
            let gate = self.unless(flag, site)?;
            write(self, &slot.1, payload)?;
            self.patch(gate);
        }
        Ok(())
    }

    fn write_value(&mut self, target: &Data, value: Data, site: &Node, mode: Write) -> Check<()> {
        match (target, value) {
            (
                Data::Inferred(Expr::Read(i), _),
                v @ (Data::Scalar(..) | Data::Inferred(..) | Data::Pending(_)),
            ) if matches!(mode, Write::Join | Write::Packet) => {
                // A polymorphic reply can still be awaiting its layout.
                // Include it in the back edge before checking Step::Set.
                let (_, e) = self.scalar_input(v, site).scalar(site)?;
                let from = self.slot(e);
                self.exit_flow(from, i - 1);
                self.steps.push(Step::Set { to: i - 1, from });
            }
            (Data::Choice(to), v) if matches!(mode, Write::ProjectedCell | Write::Join) => {
                self.write_any_cell(*to, v, site)?
            }
            (Data::Segments(parts), v) if mode == Write::ProjectedCell => {
                self.write_boxed_list(parts, None, v, site)?
            }
            (Data::Variant(to, _), v) => self.assign_choice(*to, v, site)?,
            (Data::Packed(xs), v) => self.write_window(xs, &v, site)?,
            (Data::Pending(to), v) | (Data::Sequence(to), v @ Data::Pending(_)) => {
                let from = match v {
                    Data::Pending(i) | Data::Sequence(i) => i,
                    _ => self.slot(v.scalar(site)?.1),
                };
                self.same_layout(*to, from, site)?;
                self.weak.ties.push((*to, from));
                self.steps.push(Step::Set { to: *to, from });
            }
            (
                Data::Scalar(_, Expr::Read(i)) | Data::Inferred(Expr::Read(i), _),
                v @ Data::Pending(_),
            ) => {
                let (_, e) = self.scalar_input(v, site).scalar(site)?;
                let from = self.slot(e);
                self.steps.push(Step::Set { to: i - 1, from });
            }
            (Data::Columns(to), Data::Sequence(i)) if self.general_empty(i) => {
                let empty = self.empty_columns(to.shape.clone());
                self.write(target, empty, site)?;
            }
            (Data::Columns(to), Data::List(items))
                if items.owner().is_none()
                    && (lists::has_optional_field(&to.shape)
                        || mode == Write::ProjectedCell && lists::has_record_view(&to.shape)) =>
            {
                let from = self.pack_as(&to.shape, &mut items.to_vec(), site)?;
                self.write_value(target, Data::Columns(from), site, mode)?;
            }
            (Data::Columns(to), Data::Columns(mut from)) => {
                if mode == Write::ProjectedCell
                    && to.shape != from.shape
                    && lists::has_record_view(&to.shape)
                {
                    from = self.column_view(Data::Columns(from), &to.shape, site)?;
                } else {
                    from.complete(self, &to.shape)
                        .ok_or_else(|| mismatch(site))?;
                }
                for (&to, &from) in to.iter().zip(from.iter()) {
                    self.write_value(&Data::Sequence(to), Data::Sequence(from), site, mode)?;
                }
            }
            (Data::Dense(to), Data::Dense(from)) => {
                match (to.rows, from.rows) {
                    (Some(a), Some(b)) => {
                        self.write(&Data::Sequence(a), Data::Sequence(b), site)?
                    }
                    (None, None) => (),
                    _ => return Err(mismatch(site)),
                }
                self.write(&Data::Sequence(to.data), Data::Sequence(from.data), site)?;
            }
            (Data::Sequence(to), Data::Sequence(from)) => {
                if mode == Write::Packet {
                    self.packet_list_flow(from, *to);
                } else {
                    self.weak.ties.push((*to, from));
                }
                self.steps.push(Step::Set { to: *to, from });
            }
            (Data::Function(x), Data::Function(y)) if Rc::ptr_eq(x, &y) => (),
            (Data::Partial(x), Data::Partial(y)) if Rc::ptr_eq(x, &y) => (),
            (Data::Lambda(x, s, i), Data::Lambda(y, t, j))
                if Rc::ptr_eq(x, &y) && *s == t && *i == j =>
            {
                ()
            }
            (Data::Callback(x), Data::Callback(y)) if Rc::ptr_eq(x, &y) || x.same_field(&y) => (),
            (Data::Label(x), Data::Label(y)) if *x == y => (),
            (
                Data::Scalar(_, Expr::Read(i)) | Data::Inferred(Expr::Read(i), _),
                Data::Scalar(_, x) | Data::Inferred(x, _),
            ) => {
                let from = self.slot(x);
                self.steps.push(Step::Set { to: i - 1, from });
            }
            (Data::Record(owner, xs), Data::Record(other, ys))
                if *owner == other
                    && (xs.len() == ys.len()
                        || owner.is_none() && ys.keys().all(|k| xs.contains_key(k))) =>
            {
                let mut items: Vec<_> = xs.iter().collect();
                items.sort_unstable_by_key(|(name, _)| *name);
                for (key, dest) in items {
                    if let Data::Optional(pair) = dest {
                        self.write_optional_field(
                            pair,
                            ys.get(key),
                            site,
                            |d, target, payload| d.write_value(target, payload.clone(), site, mode),
                        )?;
                    } else {
                        let v = ys.get(key).ok_or_else(|| mismatch(site))?;
                        self.write_value(dest, v.clone(), site, mode)?;
                    }
                }
            }
            (Data::List(_), src @ Data::List(_)) | (Data::Tuple(_), src @ Data::Tuple(_))
                if target.elements().len() == src.elements().len() =>
            {
                for (dst, v) in target.elements().iter().zip(src.elements()) {
                    self.write_value(dst, v.clone(), site, mode)?
                }
            }
            _ => return Err(mismatch(site)),
        }
        Ok(())
    }
}
