//! Keep the product tree across packing, indexed updates and handler
//! capture. The registers are always ordered by the leaves of that tree.
use super::*;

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
    fn column_record(&self, name: &str) -> Option<&attached::Shape> {
        let decl = self.shapes.get(name)?;
        let layout = self.attached.layouts.get(name)?;
        (!decl.positional
            && !decl.ordered.is_empty()
            && self.bundled.public_layout(name)
            && layout.arity == 0
            && layout.debug.is_none())
        .then_some(decl)
    }
}

fn shape(driver: &Driver<'_>, value: &Data) -> Option<RowShape> {
    match value {
        Data::Scalar(..) | Data::Inferred(..) | Data::Never(_) => Some(RowShape::Leaf),
        Data::Tuple(xs) if xs.is_empty() => Some(RowShape::Unit),
        Data::Tuple(xs) => Some(RowShape::Tuple(
            xs.iter().map(|v| shape(driver, v)).collect::<Option<_>>()?,
        )),
        Data::Sequence(_) => Some(RowShape::List(Rc::new(RowShape::Leaf))),
        Data::Columns(cols) if cols.shape.flat() => {
            Some(RowShape::List(Rc::new(cols.shape.clone())))
        }
        Data::Record(Some(owner), fields) => {
            let decl = driver.column_record(owner)?;
            let columns = decl
                .ordered
                .iter()
                .map(|(k, _)| Some((k.clone(), shape(driver, fields.get(k)?)?)))
                .collect::<Option<_>>()?;
            Some(RowShape::Record(owner.clone(), columns))
        }
        _ => None,
    }
}

fn visit(tree: &RowShape, value: &Data, f: &mut impl FnMut(Data)) -> Option<()> {
    match (tree, value) {
        (RowShape::Leaf, Data::Scalar(..) | Data::Inferred(..) | Data::Never(_)) => {
            f(value.clone())
        }
        (RowShape::Unit, Data::Tuple(xs)) if xs.is_empty() => {
            f(Data::Scalar(Base::Bool, Expr::Literal(Value::Bit(false))))
        }
        (RowShape::Tuple(fields), Data::Tuple(xs)) if fields.len() == xs.len() => {
            for (field, item) in fields.iter().zip(xs.iter()) {
                visit(field, item, f)?;
            }
        }
        (RowShape::Record(owner, fields), Data::Record(Some(name), items)) if name == owner => {
            for (key, field) in fields.iter() {
                visit(field, items.get(key)?, f)?;
            }
        }
        (RowShape::List(child), Data::Columns(cols)) if child.as_ref() == &cols.shape => {
            f(value.clone())
        }
        (RowShape::List(child), Data::Sequence(_)) if **child == RowShape::Leaf => f(value.clone()),
        _ => return None,
    }
    Some(())
}

impl Columns {
    pub(in super::super) fn flatten(&self, row: &Data) -> Option<Vec<Data>> {
        if !self.shape.flat() {
            return None;
        }
        let mut leaves = Vec::with_capacity(self.len());
        visit(&self.shape, row, &mut |v| leaves.push(v))?;
        Some(leaves)
    }

    pub(in super::super) fn read(&self, driver: &mut Driver<'_>, key: usize, walk: bool) -> Data {
        fn row(
            tree: &RowShape,
            driver: &mut Driver<'_>,
            slots: &mut impl Iterator<Item = usize>,
            key: usize,
            walk: bool,
        ) -> Data {
            fn slot(slots: &mut impl Iterator<Item = usize>) -> usize {
                slots.next().expect("one register per leaf")
            }
            match tree {
                RowShape::Unit | RowShape::Leaf => {
                    let src = slot(slots);
                    let index = Expr::Read(key + 1);
                    let item = if walk {
                        driver.list_step(src, index)
                    } else {
                        driver.list_index(src, index)
                    };
                    if matches!(tree, RowShape::Unit) {
                        Data::unit()
                    } else {
                        item
                    }
                }
                RowShape::Tuple(xs) => Data::Tuple(
                    xs.iter()
                        .map(|x| row(x, driver, slots, key, walk))
                        .collect(),
                ),
                RowShape::Record(name, fields) => Data::Record(
                    Some(name.clone()),
                    Rc::new(
                        fields
                            .iter()
                            .map(|(label, x)| (label.clone(), row(x, driver, slots, key, walk)))
                            .collect(),
                    ),
                ),
                RowShape::List(inner) => {
                    let lengths = slot(slots);
                    let mut segment = || {
                        let values = slot(slots);
                        let destination = driver.emit_list(
                            ListOp::Segment {
                                lengths,
                                index: key,
                                values,
                            },
                            Expr::Read(values + 1),
                        );
                        driver.list_links.push((values, destination));
                        destination
                    };
                    if **inner == RowShape::Leaf {
                        Data::Sequence(segment())
                    } else {
                        Data::Columns(Columns {
                            shape: (**inner).clone(),
                            slots: (0..inner.width()).map(|_| segment()).collect(),
                        })
                    }
                }
            }
        }
        row(&self.shape, driver, &mut self.iter().copied(), key, walk)
    }
}

impl Driver<'_> {
    pub(in super::super) fn pack_columns(
        &mut self,
        values: &mut [Data],
        site: &Node,
    ) -> Check<Option<Columns>> {
        // A bare [] may appear before or after a list of products.
        // Only the declared shape of a real sibling can supply its width.
        if let Some(child) = values.iter().find_map(|value| match value {
            Data::Columns(cols) if cols.shape.flat() => Some(cols.shape.clone()),
            _ => None,
        }) {
            for item in values.iter_mut() {
                if let Data::Sequence(i) = item
                    && self.general_empty(*i)
                {
                    *item = self.empty_columns(child.clone());
                }
            }
        }
        let Some(tree) = values.first().and_then(|v| shape(self, v)) else {
            return Ok(None);
        };
        if tree == RowShape::Leaf {
            return Ok(None);
        }
        // Transpose after evaluating the complete row expressions, in order.
        let mut columns: Vec<Vec<Data>> = Vec::new();
        for value in values.iter() {
            let mut i = 0;
            if visit(&tree, value, &mut |v| {
                if i == columns.len() {
                    columns.push(Vec::with_capacity(values.len()));
                }
                columns[i].push(v);
                i += 1;
            })
            .is_none()
            {
                return Ok(None);
            }
        }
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
                    [a, b] => self.append_list(a[i], b[i]),
                    _ => self.concat_column(rows.iter().map(|r| r[i]).collect()),
                });
            }
        }
        Ok(Some(Columns {
            shape: tree,
            slots: slots.into(),
        }))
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
    ) -> Check<Data> {
        let mut fields = Vec::new();
        let shape = annotation(self, item, &mut fields, &mut Vec::new())?;
        self.checked_columns(value, shape, fields, site)
    }

    // A projected record type determines the register layout even if
    // there are no values from which pack_columns could learn it.
    pub(in super::super) fn empty_record_list(&mut self, name: String, site: &Node) -> Check<Data> {
        let mut fields = Vec::new();
        let shape = record_shape(self, site, &mut fields, &mut Vec::new(), name)?;
        let value = self.empty_columns(shape.clone());
        self.checked_columns(value, shape, fields, site)
    }

    fn checked_columns(
        &mut self,
        mut value: Data,
        shape: RowShape,
        fields: Vec<Option<Node>>,
        site: &Node,
    ) -> Check<Data> {
        if let Data::Sequence(i) = value
            && self.general_empty(i)
        {
            value = self.empty_columns(shape.clone());
        }
        let Data::Columns(cols) = value else {
            return Err(mismatch(site));
        };
        if cols.shape != shape {
            return Err(mismatch(site));
        }
        let mut result = Vec::with_capacity(cols.len());
        for (&i, ty) in cols.iter().zip(fields) {
            let Some(ty) = ty else {
                result.push(i);
                continue;
            };
            let target = self
                .types
                .aliases
                .primitive_at(&ty, &identifier(&ty)?)
                .ok_or_else(|| unsupported(&ty))?;
            result.push(self.pin_list(i, target, site)?);
        }
        Ok(Data::Columns(Columns {
            shape,
            slots: result.into(),
        }))
    }
}

fn annotation(
    d: &Driver<'_>,
    ty: &Node,
    fields: &mut Vec<Option<Node>>,
    seen: &mut Vec<String>,
) -> Check<RowShape> {
    if let Ok(group) = one(ty, K::ParenthesizedTypeGroup) {
        if group.first_child().is_none() {
            fields.push(None);
            return Ok(RowShape::Unit);
        }
        if !product::comma(&group) {
            return annotation(d, &single(&group)?, fields, seen);
        }
        let items = group
            .children()
            .map(|child| annotation(d, &child, fields, seen))
            .collect::<Check<_>>()?;
        return Ok(RowShape::Tuple(items));
    }
    let label = identifier(ty)?;
    if label == "list" || label == "array" {
        fields.push(None);
        let arg = one(&one(ty, K::TypeApplyArgument)?, K::TypeExpression)?;
        let child = annotation(d, &arg, fields, seen)?;
        if !child.flat() {
            return Err(unsupported(ty));
        }
        return Ok(RowShape::List(Rc::new(child)));
    }
    let mut parts = ty.children();
    let name = if let Some(path) = parts.next() {
        let (module, leaf) = linked::member(label, path, parts)?;
        format!("{module}::{}", identifier(&leaf)?)
    } else {
        d.bundled.annotation(&label, ty).to_owned()
    };
    if d.column_record(&name).is_some() {
        return record_shape(d, ty, fields, seen, name);
    }
    if ty.first_child().is_some() {
        return Err(unsupported(ty));
    }
    fields.push(Some(ty.clone()));
    Ok(RowShape::Leaf)
}

fn record_shape(
    d: &Driver<'_>,
    ty: &Node,
    fields: &mut Vec<Option<Node>>,
    seen: &mut Vec<String>,
    name: String,
) -> Check<RowShape> {
    let decl = d.column_record(&name).ok_or_else(|| unsupported(ty))?;
    if seen.contains(&name) {
        return Err(unsupported(ty));
    }
    seen.push(name.clone());
    let items = decl
        .ordered
        .iter()
        .map(|(key, field)| {
            let ty = field.as_ref().ok_or_else(|| unsupported(ty))?;
            Ok((key.clone(), annotation(d, ty, fields, seen)?))
        })
        .collect::<Check<_>>()?;
    seen.pop();
    Ok(RowShape::Record(name, items))
}
