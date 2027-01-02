//! Keep the product tree across packing, indexed updates and handler
//! capture. The registers are always ordered by the leaves of that tree.
use super::*;
mod empty;
mod optional;
use crate::recursive::branch::lists::{LengthPath, RowWindow};
pub(in super::super) use empty::{Completion, packet_shape};

#[derive(Clone, PartialEq, Eq)]
pub(in super::super) struct Columns {
    pub(in super::super) shape: RowShape,
    pub(in super::super) slots: Rc<[usize]>,
}

impl std::ops::Deref for Columns {
    type Target = [usize];
    fn deref(&self) -> &[usize] {
        &self.slots
    }
}

// Restrict packing to visible, closed named products with ordinary
// structural rendering. Never expose a private field through list debug.
impl Driver<'_> {
    // Projections can describe a wider class of records than the
    // physical list representation. Reuse the same admission test
    // when allocating a recursive list before it has any elements.
    pub(in super::super) fn column_layout(&self, shape: &RowShape) -> bool {
        match shape {
            RowShape::Tuple(xs) => xs.iter().all(|x| self.column_layout(x)),
            RowShape::Record(name, fields) => {
                name.as_deref()
                    .is_none_or(|n| self.column_record(n).is_some())
                    && fields.iter().all(|(_, x)| self.column_layout(x))
            }
            RowShape::Opt(x) | RowShape::List(x) | RowShape::OptionalField(x) => {
                self.column_layout(x)
            }
            _ => true,
        }
    }

    fn column_record(&self, name: &str) -> Option<&attached::Shape> {
        self.row_declaration(name, LayoutUse::Column)
    }

    fn row_declaration(&self, name: &str, usage: LayoutUse) -> Option<&attached::Shape> {
        let layout = self.attached.layouts.get(name)?;
        if layout.recursive {
            return None;
        }
        let decl = self.shapes.get(name)?;
        if layout.arity != 0 {
            // Reopening a scheme requires the parameter map. Packets
            // also accept this existing first-order representation.
            if usage != LayoutUse::Column
                && !layout.positional
                && !layout.nested()
                && layout.fields.is_some()
            {
                return Some(decl);
            }
            // NamedPacket.restore. A packet stores one checked value.
            // Its fields can be visited directly in declaration order.
            if usage != LayoutUse::Packet || layout.arrows {
                return None;
            }
        }
        (!decl.positional
            && !decl.ordered.is_empty()
            && self.bundled.public_layout(name)
            && layout.debug.is_none())
        .then_some(decl)
    }
}

pub(in super::super) fn shape(driver: &Driver<'_>, value: &Data, site: &Node) -> Option<RowShape> {
    layout_of(driver, value, site, LayoutUse::Column)
}

// Reopening a scheme and describing a stored packet use the field
// order of a concrete receiver. Neither makes it a homogeneous column.
pub(in super::super) fn argument_shape(
    driver: &Driver<'_>,
    value: &Data,
    site: &Node,
) -> Option<RowShape> {
    layout_of(driver, value, site, LayoutUse::Argument)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LayoutUse {
    Column,
    Argument,
    Packet,
}

fn layout_of(driver: &Driver<'_>, value: &Data, site: &Node, usage: LayoutUse) -> Option<RowShape> {
    match value {
        Data::Scalar(..) | Data::Inferred(..) | Data::Pending(_) | Data::Never(_) => {
            Some(RowShape::Leaf)
        }
        Data::Tuple(xs) if xs.is_empty() => Some(RowShape::Unit),
        Data::Tuple(xs) => Some(RowShape::Tuple(
            xs.iter()
                .map(|v| layout_of(driver, v, site, usage))
                .collect::<Option<_>>()?,
        )),
        Data::Sequence(_) => Some(RowShape::List(Rc::new(RowShape::Leaf))),
        Data::Columns(cols) => Some(RowShape::List(Rc::new(cols.shape.clone()))),
        Data::Symbol(..) | Data::Variant(..) => optional::shape(driver, value, site, usage),
        Data::Record(Some(owner), fields) => {
            if let Some(shape) = opaque_shape(owner) {
                return Some(shape);
            }
            let decl = driver.row_declaration(owner, usage)?;
            let columns = decl
                .ordered
                .iter()
                .map(|(k, _)| Some((k.clone(), layout_of(driver, fields.get(k)?, site, usage)?)))
                .collect::<Option<_>>()?;
            Some(RowShape::Record(Some(owner.clone()), columns))
        }
        Data::Record(None, fields) => {
            // The written order is not part of a structural type. A
            // projected optional field keeps its zero-or-one layout.
            let mut keys: Vec<_> = fields.keys().collect();
            keys.sort_unstable();
            let columns = keys
                .into_iter()
                .map(|k| {
                    let layout = match &fields[k] {
                        Data::Optional(pair) => RowShape::OptionalField(Rc::new(layout_of(
                            driver, &pair.1, site, usage,
                        )?)),
                        value => layout_of(driver, value, site, usage)?,
                    };
                    Some((k.clone(), layout))
                })
                .collect::<Option<_>>()?;
            Some(RowShape::Record(None, columns))
        }
        _ => None,
    }
}

pub(in super::super) fn opaque_shape(name: &str) -> Option<RowShape> {
    match name {
        text::CHAR => Some(RowShape::Char),
        text::BYTES => Some(RowShape::Bytes),
        text::PATH => Some(RowShape::Path),
        _ => None,
    }
}

fn octets<'a>(shape: &RowShape, value: &'a Data) -> Option<&'a Data> {
    let mut bytes = value;
    if *shape == RowShape::Path {
        let Data::Record(Some(name), fields) = value else {
            return None;
        };
        if name != text::PATH {
            return None;
        }
        bytes = fields.get("raw")?;
    }
    let Data::Record(Some(name), fields) = bytes else {
        return None;
    };
    let data = fields.get("data")?;
    (name == text::BYTES && matches!(data, Data::Sequence(_))).then_some(data)
}

fn visit(
    tree: &RowShape,
    value: &Data,
    view: empty::Completion,
    f: &mut impl FnMut(Data),
) -> Option<()> {
    match (tree, value) {
        (
            RowShape::Leaf,
            Data::Scalar(..) | Data::Inferred(..) | Data::Pending(_) | Data::Never(_),
        ) => f(value.clone()),
        (RowShape::Unit, Data::Tuple(xs)) if xs.is_empty() => {
            f(Data::Scalar(Base::Bool, Expr::Literal(Value::Bit(false))))
        }
        (RowShape::Char, Data::Record(Some(owner), items)) if owner == text::CHAR => {
            f(items.get("text")?.clone())
        }
        (ty @ (RowShape::Bytes | RowShape::Path), value) => f(octets(ty, value)?.clone()),
        (RowShape::Tuple(fields), Data::Tuple(xs)) if fields.len() == xs.len() => {
            for (field, item) in fields.iter().zip(xs.iter()) {
                visit(field, item, view, f)?;
            }
        }
        (RowShape::Record(owner, fields), Data::Record(name, items))
            if name == owner
                && (items.len() == fields.len()
                    || owner.is_none() && matches!(view, empty::Completion::Annotated)) =>
        {
            if fields.is_empty() {
                f(Data::literal(Value::Num(0.into())));
            }
            for (key, field) in fields.iter() {
                visit(field, items.get(key)?, view, f)?;
            }
        }
        (
            RowShape::List(child) | RowShape::Opt(child) | RowShape::OptionalField(child),
            Data::Columns(cols),
        ) if child.as_ref() == &cols.shape => f(value.clone()),
        (
            RowShape::List(child) | RowShape::Opt(child) | RowShape::OptionalField(child),
            Data::Sequence(_),
        ) if **child == RowShape::Leaf => f(value.clone()),
        _ => return None,
    }
    Some(())
}

// A length belongs to the parent coordinate system. Only the columns
// under that length need to descend through it. Siblings do not inherit
// each other's lengths, even in products with ragged fields.
fn visit_slots(
    tree: &RowShape,
    slots: &mut impl Iterator<Item = usize>,
    path: &mut LengthPath,
    f: &mut impl FnMut(&LengthPath, usize),
) {
    match tree {
        RowShape::Leaf | RowShape::Unit | RowShape::Char => {
            f(path, slots.next().expect("one register per leaf"))
        }
        RowShape::Tuple(fields) => {
            for field in fields.iter() {
                visit_slots(field, slots, path, f);
            }
        }
        RowShape::Record(_, fields) => {
            if fields.is_empty() {
                f(path, slots.next().expect("one empty record marker"));
            }
            for (_, field) in fields.iter() {
                visit_slots(field, slots, path, f);
            }
        }
        RowShape::Bytes
        | RowShape::Path
        | RowShape::List(_)
        | RowShape::Opt(_)
        | RowShape::OptionalField(_) => {
            let lengths = slots.next().expect("one length per list");
            f(path, lengths);
            path.push(lengths);
            let inner = match tree {
                RowShape::List(inner) | RowShape::Opt(inner) | RowShape::OptionalField(inner) => {
                    inner.as_ref()
                }
                _ => &RowShape::Leaf,
            };
            visit_slots(inner, slots, path, f);
            path.pop();
        }
    }
}

pub(super) fn project(
    driver: &mut Driver<'_>,
    path: &LengthPath,
    window: RowWindow,
    source: usize,
) -> usize {
    let op = match window {
        RowWindow::Trim(front, back) if path.is_empty() => ListOp::Trim {
            source,
            front,
            back,
        },
        RowWindow::Half(right) if path.is_empty() => ListOp::Half { source, right },
        _ => ListOp::Segment {
            lengths: path.clone(),
            window,
            values: source,
        },
    };
    let init = match window {
        RowWindow::Replace { with, .. } => center(&[source, with]),
        _ => Expr::Read(source + 1),
    };
    let to = driver.emit_list(op, init);
    driver.list_links.push((source, to));
    if let RowWindow::Replace { with, .. } = window {
        driver.list_links.push((with, to));
    }
    to
}

impl Columns {
    pub(super) fn window(&self, driver: &mut Driver<'_>, window: RowWindow) -> Data {
        self.projected(|path, source, _| project(driver, path, window, source))
    }

    fn projected(&self, mut f: impl FnMut(&LengthPath, usize, usize) -> usize) -> Data {
        let mut slots = Vec::with_capacity(self.len());
        visit_slots(
            &self.shape,
            &mut self.iter().copied(),
            &mut LengthPath::new(),
            &mut |path, source| slots.push(f(path, source, slots.len())),
        );
        Data::Columns(Columns {
            shape: self.shape.clone(),
            slots: slots.into(),
        })
    }

    // Compute all windows in the old coordinate system. A replacement
    // can change both the number of children and their widths. Publish
    // the new lengths and payloads only after every read has succeeded.
    pub(in super::super) fn update(
        &self,
        d: &mut Driver<'_>,
        index: Expr,
        row: &Data,
        view: Completion,
        site: &Node,
    ) -> Check<()> {
        if self.shape.flat() {
            let mut leaves = Vec::with_capacity(self.len());
            // NestedColumns.field_view_update. Read one value for
            // each stored key, including in a wider replacement.
            visit(&self.shape, row, view, &mut |v| leaves.push(v)).ok_or_else(|| mismatch(site))?;
            let key = d.slot(index);
            for (&xs, v) in self.iter().zip(leaves) {
                d.list_update(xs, Expr::Read(key + 1), v, site)?;
            }
            return Ok(());
        }
        let replacement = if view == Completion::Annotated && has_record_view(&self.shape) {
            d.pack_as(&self.shape, &mut [row.clone()], site)?
        } else {
            let mut cols = d
                .pack_columns(&mut [row.clone()], site)?
                .ok_or_else(|| mismatch(site))?;
            cols.complete(d, &self.shape)
                .ok_or_else(|| mismatch(site))?;
            cols
        };
        let index = d.slot(index);
        let result = self.projected(|path, source, i| {
            project(
                d,
                path,
                RowWindow::Replace {
                    index,
                    with: replacement[i],
                },
                source,
            )
        });
        d.write(&Data::Columns(self.clone()), result, site)
    }

    // A flat product has one equally long column per leaf, including
    // the markers for units and empty records. A nonempty subrange
    // therefore performs the original checked index, at the same site.
    pub(in super::super) fn flat_part<'a>(
        &'a self,
        offset: usize,
        part: &'a RowShape,
    ) -> Option<ColumnView<'a>> {
        let width = part.width();
        if width == 0 || !self.shape.flat() {
            return None;
        }
        Some(ColumnView {
            shape: part,
            slots: self.slots.get(offset..offset + width)?,
        })
    }

    pub(in super::super) fn read(
        &self,
        driver: &mut Driver<'_>,
        key: usize,
        walk: bool,
        site: &Node,
    ) -> Check<Data> {
        ColumnView {
            shape: &self.shape,
            slots: &self.slots,
        }
        .read_at(driver, key, walk, site)
    }
}

pub(in super::super) struct ColumnView<'a> {
    shape: &'a RowShape,
    slots: &'a [usize],
}

impl ColumnView<'_> {
    pub(in super::super) fn read(
        self,
        driver: &mut Driver<'_>,
        key: usize,
        site: &Node,
    ) -> Check<Data> {
        self.read_at(driver, key, false, site)
    }

    fn read_at(self, driver: &mut Driver<'_>, key: usize, walk: bool, site: &Node) -> Check<Data> {
        fn row(
            tree: &RowShape,
            driver: &mut Driver<'_>,
            slots: &mut impl Iterator<Item = usize>,
            key: usize,
            walk: bool,
            site: &Node,
        ) -> Check<Data> {
            fn slot(slots: &mut impl Iterator<Item = usize>) -> usize {
                slots.next().expect("one register per leaf")
            }
            let read = |driver: &mut Driver<'_>, src| {
                let index = Expr::Read(key + 1);
                if walk {
                    driver.list_step(src, index)
                } else {
                    driver.list_index(src, index)
                }
            };
            Ok(match tree {
                RowShape::Unit | RowShape::Leaf | RowShape::Char => {
                    let item = read(driver, slot(slots));
                    match tree {
                        RowShape::Unit => Data::unit(),
                        RowShape::Char => text::character(item),
                        _ => item,
                    }
                }
                RowShape::Tuple(xs) => Data::Tuple(
                    xs.iter()
                        .map(|x| row(x, driver, slots, key, walk, site))
                        .collect::<Check<_>>()?,
                ),
                RowShape::Record(name, fields) if fields.is_empty() => {
                    read(driver, slot(slots));
                    Data::Record(name.clone(), Rc::default())
                }
                RowShape::Record(name, fields) => Data::Record(
                    name.clone(),
                    Rc::new(
                        fields
                            .iter()
                            .map(|(label, x)| {
                                Ok((label.clone(), row(x, driver, slots, key, walk, site)?))
                            })
                            .collect::<Check<_>>()?,
                    ),
                ),
                RowShape::Bytes | RowShape::Path => {
                    let path = LengthPath::from_slice(&[slot(slots)]);
                    let source = project(driver, &path, RowWindow::Item(key), slot(slots));
                    if *tree == RowShape::Path {
                        effects::path(source)
                    } else {
                        effects::bytes(source)
                    }
                }
                RowShape::List(inner) | RowShape::Opt(inner) | RowShape::OptionalField(inner) => {
                    let mut path = LengthPath::from_slice(&[slot(slots)]);
                    let window = RowWindow::Item(key);
                    let segment = if **inner == RowShape::Leaf {
                        Data::Sequence(project(driver, &path, window, slot(slots)))
                    } else {
                        let mut result = Vec::with_capacity(inner.width());
                        visit_slots(inner, slots, &mut path, &mut |path, source| {
                            result.push(project(driver, path, window, source));
                        });
                        Data::Columns(Columns {
                            shape: (**inner).clone(),
                            slots: result.into(),
                        })
                    };
                    if matches!(tree, RowShape::Opt(_)) {
                        return optional::decode(driver, segment, site);
                    }
                    if matches!(tree, RowShape::OptionalField(_)) {
                        return optional::decode_field(driver, segment, site);
                    }
                    segment
                }
            })
        }
        row(
            self.shape,
            driver,
            &mut self.slots.iter().copied(),
            key,
            walk,
            site,
        )
    }
}

// Transpose after evaluating all expressions exactly once.
fn transpose(tree: &RowShape, values: &[Data]) -> Option<Vec<Vec<Data>>> {
    let mut columns = Vec::new();
    for value in values {
        let mut i = 0;
        visit(tree, value, empty::Completion::Literal, &mut |v| {
            if i == columns.len() {
                columns.push(Vec::with_capacity(values.len()));
            }
            columns[i].push(v);
            i += 1;
        })?;
    }
    Some(columns)
}

pub(in super::super) fn has_optional_field(tree: &RowShape) -> bool {
    match tree {
        RowShape::OptionalField(_) => true,
        RowShape::Tuple(fields) => fields.iter().any(has_optional_field),
        RowShape::Record(_, fields) => fields.iter().any(|(_, x)| has_optional_field(x)),
        RowShape::List(x) | RowShape::Opt(x) => has_optional_field(x),
        _ => false,
    }
}

// A known record layout may hide fields on any of its rows. This
// applies at construction and replacement, after evaluating every field.
pub(in super::super) fn has_record_view(tree: &RowShape) -> bool {
    match tree {
        RowShape::Record(None, _) | RowShape::OptionalField(_) => true,
        RowShape::Tuple(fields) => fields.iter().any(has_record_view),
        RowShape::Record(_, fields) => fields.iter().any(|(_, x)| has_record_view(x)),
        RowShape::List(x) | RowShape::Opt(x) => has_record_view(x),
        _ => false,
    }
}

impl Driver<'_> {
    pub(in super::super) fn pack_columns(
        &mut self,
        values: &mut [Data],
        site: &Node,
    ) -> Check<Option<Columns>> {
        if matches!(
            self.decisions.top_lists.get(site),
            Some(rows::AnyPosition::OptionPayload { .. })
        ) {
            return Ok(None);
        }
        let Some(tree) = values.first().and_then(|v| shape(self, v, site)) else {
            return Ok(None);
        };
        if tree == RowShape::Leaf {
            return Ok(None);
        }
        let (tree, columns) = if let Some(cols) = transpose(&tree, values) {
            (tree, cols)
        } else {
            // A mismatch anywhere in an any item (including inside a
            // product) can be a real value, not a missing payload.
            if self.decisions.top_lists.contains_key(site) {
                return Ok(None);
            }
            let Some(tree) = empty::complete_rows(self, values, tree, site) else {
                return Ok(None);
            };
            for value in values.iter_mut() {
                optional::encode(self, &tree, value, site)?;
            }
            let columns = transpose(&tree, values).ok_or_else(|| mismatch(site))?;
            (tree, columns)
        };
        self.store_columns(tree, columns, site).map(Some)
    }

    // A declared record may supply the layout of values whose keys
    // differ. Pack each item against that layout before transposition.
    pub(in super::super) fn pack_as(
        &mut self,
        tree: &RowShape,
        values: &mut [Data],
        site: &Node,
    ) -> Check<Columns> {
        if values.is_empty() {
            let Data::Columns(cols) = self.empty_columns(tree.clone()) else {
                unreachable!()
            };
            return Ok(cols);
        }
        for value in values.iter_mut() {
            empty::complete_row(self, tree, value, empty::Completion::Annotated, site)
                .ok_or_else(|| mismatch(site))?;
            optional::encode(self, tree, value, site)?;
        }
        let columns = transpose(tree, values).ok_or_else(|| mismatch(site))?;
        self.store_columns(tree.clone(), columns, site)
    }

    fn store_columns(
        &mut self,
        tree: RowShape,
        columns: Vec<Vec<Data>>,
        site: &Node,
    ) -> Check<Columns> {
        let mut slots = Vec::with_capacity(tree.width());
        for column in columns {
            if !matches!(column.first(), Some(Data::Sequence(_) | Data::Columns(_))) {
                slots.push(self.pack(column, site)?);
                continue;
            }
            // All rows have already run. Their intermediate prefixes are
            // private and have no readers outside this concatenation.
            let rows = column
                .iter()
                .map(|value| match value {
                    Data::Sequence(i) => Ok(std::slice::from_ref(i)),
                    Data::Columns(xs) => Ok(xs.slots.as_ref()),
                    _ => Err(mismatch(site)),
                })
                .collect::<Check<Vec<_>>>()?;
            let lengths = rows.iter().map(|row| row[0]).collect();
            slots.push(self.emit_list(
                ListOp::Lengths(lengths),
                Expr::Literal(Value::Num(0.into())),
            ));
            for i in 0..rows[0].len() {
                slots.push(match rows.as_slice() {
                    [a] => a[i],
                    _ if self.general_empty(rows[0][i])
                        && rows[1..].iter().all(|r| self.general_empty(r[i])) =>
                    {
                        rows[0][i]
                    }
                    [a, b] => self.append_list(a[i], b[i]),
                    _ => self.concat_column(rows.iter().map(|r| r[i]).collect()),
                });
            }
        }
        Ok(Columns {
            shape: tree,
            slots: slots.into(),
        })
    }

    fn concat_column(&mut self, sources: Vec<usize>) -> usize {
        // Contract only internal append nodes. The remaining element
        // centers still belong to one connected component (§6.5).
        let to = self.cells.len();
        self.list_links.extend(sources.iter().map(|&i| (to, i)));
        let ty = center(&sources);
        self.emit_list(ListOp::Concat(sources), ty)
    }

    pub(in super::super) fn demand_columns(
        &mut self,
        value: Data,
        item: &Node,
        site: &Node,
        header: bool,
    ) -> Check<Data> {
        let mut fields = Vec::new();
        let given = match &value {
            Data::Columns(cols) => Some(&cols.shape),
            _ => None,
        };
        let shape = annotation(
            self,
            item,
            &mut Leaves::Typed {
                fields: &mut fields,
                header,
            },
            &mut Vec::new(),
            given,
        )?;
        self.checked_columns(value, shape, fields, site)
    }

    // A nil initializer cannot supply the layout of the just arm,
    // even when it is one field of a product. Lists own their own
    // columns, so descending into them would allocate a second layout.
    pub(in super::super) fn option_cell_shape(&self, ty: &Node) -> Option<RowShape> {
        fn needs_slots(shape: &RowShape) -> bool {
            match shape {
                RowShape::Opt(payload) => **payload != RowShape::Leaf,
                RowShape::Tuple(parts) => parts.iter().any(needs_slots),
                RowShape::Record(_, fields) => fields.iter().any(|(_, child)| needs_slots(child)),
                RowShape::OptionalField(child) => needs_slots(child),
                _ => false,
            }
        }

        let mut budget = rows::TREE_LIMIT;
        let shape = annotation(
            self,
            ty,
            &mut Leaves::Storage(&mut budget),
            &mut Vec::new(),
            None,
        )
        .ok()?;
        needs_slots(&shape).then_some(shape)
    }

    pub(in super::super) fn record_columns(
        &self,
        name: &str,
        site: &Node,
        budget: &mut usize,
    ) -> Option<RowShape> {
        record_shape(
            self,
            site,
            &mut Leaves::Inferred(budget),
            &mut Vec::new(),
            name.to_owned(),
        )
        .ok()
    }

    // A projected record type determines the register layout even if
    // there are no values from which pack_columns could learn it.
    pub(in super::super) fn empty_record_list(&mut self, name: String, site: &Node) -> Check<Data> {
        let mut fields = Vec::new();
        let shape = record_shape(
            self,
            site,
            &mut Leaves::Typed {
                fields: &mut fields,
                header: false,
            },
            &mut Vec::new(),
            name,
        )?;
        let value = self.empty_columns(shape.clone());
        self.checked_columns(value, shape, fields, site)
    }

    pub(in super::super) fn column_view(
        &mut self,
        mut value: Data,
        shape: &RowShape,
        site: &Node,
    ) -> Check<Columns> {
        let mode = empty::Completion::Annotated;
        if let Data::Sequence(i) = value
            && mode.accepts(self, i)
        {
            value = self.empty_columns(shape.clone());
        }
        if let Data::List(xs) = &value
            && xs.owner().is_none()
            && has_record_view(shape)
        {
            value = Data::Columns(self.pack_as(shape, &mut xs.to_vec(), site)?);
        }
        let Data::Columns(mut cols) = value else {
            return Err(mismatch(site));
        };
        cols.complete_with(self, shape, mode)
            .ok_or_else(|| mismatch(site))?;
        Ok(cols)
    }

    fn checked_columns(
        &mut self,
        value: Data,
        shape: RowShape,
        fields: Vec<Option<Node>>,
        site: &Node,
    ) -> Check<Data> {
        let cols = self.column_view(value, &shape, site)?;
        let mut result = Vec::with_capacity(cols.len());
        for (&i, ty) in cols.iter().zip(fields) {
            let Some(ty) = ty else {
                result.push(i);
                continue;
            };
            // An absent option or an empty nested list has no payload
            // to allocate. A live scalar cannot stand for a stored item.
            if self.stored_item_depth(&ty) == Some(0) {
                if !self.unpinned_empty(i) {
                    return Err(mismatch(site));
                }
                result.push(i);
                continue;
            }
            let target = self
                .types
                .aliases
                .primitive_at(&ty, &identifier_text(&ty)?)
                .ok_or_else(|| unsupported(&ty))?;
            result.push(self.pin_list(i, target, site)?);
        }
        Ok(Data::Columns(Columns {
            shape,
            slots: result.into(),
        }))
    }
}

// Both paths must agree on field order. Only a written annotation
// pins the scalar types. Bound inferred expansion before descending
// into a shared declaration again, including trees with repeated fields.
enum Leaves<'a> {
    Typed {
        fields: &'a mut Vec<Option<Node>>,
        header: bool,
    },
    Inferred(&'a mut usize),
    // A mutable option can allocate an absent payload from a closed
    // annotation. A hole or any does not specify a scalar slot.
    Storage(&'a mut usize),
}

impl Leaves<'_> {
    fn push(&mut self, field: Option<&Node>) {
        if let Self::Typed { fields, .. } = self {
            fields.push(field.cloned());
        }
    }
}

fn annotation(
    d: &Driver<'_>,
    ty: &Node,
    fields: &mut Leaves<'_>,
    seen: &mut Vec<String>,
    given: Option<&RowShape>,
) -> Check<RowShape> {
    // Binders have been checked in the declaration. Their actual width,
    // like that of a hole or an opaque value, belongs to this invocation.
    let header = seen.is_empty() && matches!(fields, Leaves::Typed { header: true, .. });
    let scope = d.types_at(ty);
    if ty.first_child().is_none()
        && (identifier_text(ty).as_deref() == Ok("_")
            || header && product::parameter_variable(ty).is_some()
            || d.denotes_top(ty))
    {
        if matches!(fields, Leaves::Storage(_)) {
            return Err(unsupported(ty));
        }
        let shape = given.cloned().unwrap_or(RowShape::Leaf);
        for _ in 0..shape.width() {
            fields.push(None);
        }
        return Ok(shape);
    }
    if let Leaves::Inferred(budget) | Leaves::Storage(budget) = fields {
        **budget = budget.checked_sub(1).ok_or_else(|| unsupported(ty))?;
        if seen.len() > 128 {
            return Err(unsupported(ty));
        }
    }
    if scope.aliases.unit(ty) {
        fields.push(None);
        return Ok(RowShape::Unit);
    }
    if let Ok(group) = one(ty, K::ParenthesizedTypeGroup) {
        if !product::comma(&group) {
            return annotation(d, &single(&group)?, fields, seen, given);
        }
        let items = group
            .children()
            .enumerate()
            .map(|(i, child)| {
                annotation(
                    d,
                    &child,
                    fields,
                    seen,
                    match given {
                        Some(RowShape::Tuple(xs)) => xs.get(i),
                        _ => None,
                    },
                )
            })
            .collect::<Check<_>>()?;
        return Ok(RowShape::Tuple(items));
    }
    if let Ok(record) = one(ty, K::NamedRecordType) {
        return anonymous_shape(d, &record, fields, seen, given);
    }
    if let Some(declared) = d.declared_column(ty) {
        return annotation(d, &declared, fields, seen, given);
    }
    // Empty columns have no runtime witness. A transparent alias
    // needs the same fields as its written nominal or tuple target.
    if let Some(declared) = scope.aliases.plain_at(ty) {
        if let Some(owner) = d.closed_record_owner(&declared) {
            return record_shape(d, ty, fields, seen, owner);
        }
        if one(&declared, K::ParenthesizedTypeGroup).is_ok_and(|group| product::comma(&group)) {
            let name = ty.to_string();
            if seen.contains(&name) {
                return Err(unsupported(ty));
            }
            seen.push(name);
            let result = annotation(d, &declared, fields, seen, given);
            seen.pop();
            return result;
        }
    }
    if let Some(record) = scope.aliases.record(ty, false) {
        // Paths of two modules can start with the same name.
        let name = super::super::super::aliases::ungroup_source(ty.clone()).to_string();
        if seen.contains(&name) {
            return Err(unsupported(ty));
        }
        seen.push(name);
        let result = anonymous_shape(d, &record, fields, seen, given);
        seen.pop();
        return result;
    }
    let label = identifier_text(ty)?;
    if ty.first_child().is_some()
        && let Some(arg) = d.option_column_argument(ty)
    {
        fields.push(None);
        let child = annotation(
            d,
            &arg,
            fields,
            seen,
            match given {
                Some(RowShape::Opt(x)) => Some(x),
                _ => None,
            },
        )?;
        return Ok(RowShape::Opt(Rc::new(child)));
    }
    if label == "list" || label == "array" {
        fields.push(None);
        let arg = one(&one(ty, K::TypeApplyArgument)?, K::TypeExpression)?;
        let child = annotation(
            d,
            &arg,
            fields,
            seen,
            match given {
                Some(RowShape::List(x)) => Some(x),
                _ => None,
            },
        )?;
        return Ok(RowShape::List(Rc::new(child)));
    }
    if matches!(fields, Leaves::Typed { .. }) && d.stored_item_depth(ty) == Some(0) {
        fields.push(Some(ty));
        return Ok(RowShape::Leaf);
    }
    if scope.aliases.linked_scalar_at(ty).is_some() {
        fields.push(Some(ty));
        return Ok(RowShape::Leaf);
    }
    let mut parts = ty.children();
    let linked = d.link.and_then(|link| link.structure_annotation(ty));
    let name = if let Some(owner) = linked {
        owner.to_owned()
    } else if let Some(path) = parts.next() {
        let (module, leaf) = linked::member(label.into_owned(), path, parts)?;
        format!("{module}::{}", identifier_text(&leaf)?)
    } else {
        d.annotated_layout(ty, &label).to_owned()
    };
    if let Some(shape) = opaque_shape(&name) {
        if matches!(fields, Leaves::Storage(_)) {
            return Err(unsupported(ty));
        }
        for _ in 0..shape.width() {
            fields.push(None);
        }
        return Ok(shape);
    }
    if d.column_record(&name).is_some() {
        return record_shape(d, ty, fields, seen, name);
    }
    if linked.is_none() && ty.first_child().is_some() {
        return Err(unsupported(ty));
    }
    // A leaf in the column checker still carries its written type.
    // A transfer slot has no such witness. In particular an enum must
    // retain its own constructor table, not a blank scalar register.
    if matches!(fields, Leaves::Storage(_)) && scope.aliases.primitive_at(ty, &name).is_none() {
        return Err(unsupported(ty));
    }
    fields.push(Some(ty));
    Ok(RowShape::Leaf)
}

// Compute the complete key order before collecting the scalar leaves.
// NestedColumns.field_at then uses the same position on every row.
fn anonymous_shape(
    d: &Driver<'_>,
    record: &Node,
    fields: &mut Leaves<'_>,
    seen: &mut Vec<String>,
    given: Option<&RowShape>,
) -> Check<RowShape> {
    let mut by_name = std::collections::BTreeMap::new();
    let mut parts = record.children().collect::<Vec<_>>();
    if parts
        .pop()
        .is_none_or(|n| n.kind() != K::NamedRecordTypeClose)
    {
        return Err(unsupported(record));
    }
    for field in parts {
        if field.kind() != K::TypeRecordField
            || !tokens(&field)
                .map(|t| t.kind())
                .eq([K::Identifier, K::Colon])
        {
            return Err(unsupported(&field));
        }
        let (name, optional) = product::field_name(&field)?;
        if by_name
            .insert(name.clone(), (one(&field, K::TypeExpression)?, optional))
            .is_some()
        {
            return Err(error(&field, Cause::Duplicate(name)));
        }
    }
    if by_name.is_empty() {
        // Keep the private row marker in step with the other leaves.
        fields.push(None);
    }
    // Anonymous fields in the layout and annotation are both sorted.
    let items = by_name
        .into_iter()
        .enumerate()
        .map(|(i, (key, (ty, optional)))| {
            let actual = match given {
                Some(RowShape::Record(None, items)) => {
                    // Hidden fields can precede a requested one. Match
                    // by name so an any payload keeps its own shape.
                    items
                        .get(i)
                        .filter(|(k, _)| k == &key)
                        .or_else(|| {
                            items
                                .binary_search_by(|(k, _)| k.cmp(&key))
                                .ok()
                                .map(|j| &items[j])
                        })
                        .map(|(_, v)| v)
                }
                _ => None,
            };
            if optional {
                fields.push(None);
                let inner = match actual {
                    Some(RowShape::OptionalField(child)) => Some(child.as_ref()),
                    value => value,
                };
                let payload = annotation(d, &ty, fields, seen, inner)?;
                Ok((key, RowShape::OptionalField(Rc::new(payload))))
            } else {
                Ok((key, annotation(d, &ty, fields, seen, actual)?))
            }
        })
        .collect::<Check<_>>()?;
    Ok(RowShape::Record(None, items))
}

pub(in super::super) struct RecordLayout {
    items: Rc<[(String, RowShape)]>,
    leaves: smallvec::SmallVec<[Option<Node>; 4]>,
}

fn record_shape(
    d: &Driver<'_>,
    ty: &Node,
    fields: &mut Leaves<'_>,
    seen: &mut Vec<String>,
    name: String,
) -> Check<RowShape> {
    let decl = d.column_record(&name).ok_or_else(|| unsupported(ty))?;
    if seen.contains(&name) {
        return Err(unsupported(ty));
    }
    // Below this resolved name every field starts with given = None and
    // header = false. Only share complete expansions from an empty stack.
    // Inferred columns must pay the expansion budget on every visit.
    let save = if d.depth != 0
        && d.annotations.active
        && seen.is_empty()
        && let Leaves::Typed { fields, .. } = &mut *fields
    {
        if let Some(layout) = d.annotations.columns.borrow().get(&name) {
            fields.extend_from_slice(&layout.leaves);
            return Ok(RowShape::Record(Some(name), layout.items.clone()));
        }
        Some(fields.len())
    } else {
        None
    };
    seen.push(name.clone());
    let items: Rc<[_]> = decl
        .ordered
        .iter()
        .map(|(key, field)| {
            let ty = field.as_ref().ok_or_else(|| unsupported(ty))?;
            Ok((key.clone(), annotation(d, ty, fields, seen, None)?))
        })
        .collect::<Check<_>>()?;
    let key = seen.pop().unwrap();
    if let (Some(start), Leaves::Typed { fields, .. }) = (save, fields) {
        d.annotations.columns.borrow_mut().insert(
            key,
            RecordLayout {
                items: items.clone(),
                leaves: fields[start..].iter().cloned().collect(),
            },
        );
    }
    Ok(RowShape::Record(Some(name), items))
}
