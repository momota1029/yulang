//! §3c.6. Keep the evaluated index and replacement separate from the
//! live contents supplied by the reference at the time of the write.
use super::*;

#[derive(Clone)]
pub(in super::super) enum Access {
    Field(String),
    Index(Expr),
}

#[derive(Clone)]
pub(in super::super) enum Change {
    Replace(Data),
    Item(Expr, Data),
    Splice(flow::Range, Expr),
}

#[derive(Clone)]
pub(in super::super) struct Patch {
    pub path: Vec<Access>,
    pub change: Change,
    pub view: lists::Completion,
}

impl Driver<'_> {
    fn read_step(&mut self, value: &Data, step: &Access, site: &Node) -> Check<Data> {
        match step {
            Access::Field(key) => self.writable_child(value, key, site).cloned(),
            Access::Index(key) => self.read_item(value.clone(), key.clone(), site),
        }
    }

    pub(in super::super) fn read_path(
        &mut self,
        mut value: Data,
        path: &[Access],
        site: &Node,
    ) -> Check<Data> {
        for (i, step) in path.iter().enumerate() {
            if let Data::Choice(slot) = value {
                return self.dispatch(slot, site, |d, v| d.read_path(v, &path[i..], site));
            }
            value = self.read_step(&value, step, site)?;
        }
        Ok(value)
    }

    // Each invocation of run supplies the live root. Descend once,
    // then reconstruct only the ancestors of the changed value. The
    // saved parents are from this invocation, never the pre-RHS read.
    pub(in super::super) fn apply_patch(
        &mut self,
        mut current: Data,
        path: &[Access],
        change: Change,
        view: lists::Completion,
        site: &Node,
    ) -> Check<Data> {
        let mut parents = Vec::with_capacity(path.len());
        let mut steps = path.iter().enumerate();
        let mut value = loop {
            let Some((i, step)) = steps.next() else {
                break match change {
                    Change::Replace(value) => value,
                    Change::Splice(range, insert) => {
                        self.splice_string(current, range, insert, site)?
                    }
                    Change::Item(key, value) => {
                        self.replaced_item(&current, key, value, view, site)?
                    }
                };
            };
            if let Data::Choice(slot) = current {
                break self.dispatch(slot, site, |d, v| {
                    d.apply_patch(v, &path[i..], change.clone(), view, site)
                })?;
            }
            let child = self.read_step(&current, step, site)?;
            parents.push((current, step));
            current = child;
        };
        for (depth, (mut parent, step)) in parents.into_iter().rev().enumerate() {
            value = match step {
                Access::Index(key) => {
                    self.replaced_item(&parent, key.clone(), value, view, site)?
                }
                Access::Field(key) => {
                    let Data::Record(owner, fields) = &mut parent else {
                        return Err(mismatch(site));
                    };
                    // Earlier ancestors retain their declared layout.
                    if depth == 0
                        && let Some(shape) = self.writable_shape(owner, site)?
                    {
                        let (_, ty) = shape
                            .ordered
                            .iter()
                            .find(|(label, _)| label == key)
                            .ok_or_else(|| mismatch(site))?;
                        value = self.checked_field(value, ty.as_ref(), site, &shape)?;
                    }
                    *Rc::make_mut(fields)
                        .get_mut(key)
                        .ok_or_else(|| mismatch(site))? = value;
                    parent
                }
            }
        }
        Ok(value)
    }

    fn replaced_item(
        &mut self,
        items: &Data,
        key: Expr,
        value: Data,
        view: lists::Completion,
        site: &Node,
    ) -> Check<Data> {
        let copy = match items {
            Data::Segments(parts) => self.boxed_list_cell(
                items,
                parts.first().ok_or_else(|| mismatch(site))?.top.clone(),
                site,
            )?,
            Data::List(xs) if let Some(top) = xs.top.clone() => {
                self.boxed_list_cell(items, top, site)?
            }
            _ => self.snapshot_for_update(items, site)?,
        };
        self.write_item(&copy, key, value, view, site)?;
        Ok(copy)
    }

    // A local cell already owns writable list registers. Walk the
    // current location after the RHS rather than copying the whole row.
    pub(super) fn writable_field<'a>(
        &self,
        mut at: &'a Data,
        path: &[Access],
        site: &Node,
    ) -> Check<&'a Data> {
        for step in path {
            let Access::Field(key) = step else {
                return Err(mismatch(site));
            };
            at = self.writable_child(at, key, site)?;
        }
        Ok(at)
    }

    fn writable_child<'a>(&self, at: &'a Data, key: &str, site: &Node) -> Check<&'a Data> {
        let Data::Record(owner, fields) = at else {
            return Err(mismatch(site));
        };
        self.writable_shape(owner, site)?;
        fields
            .get(key)
            .filter(|v| !matches!(v, Data::Optional(_)))
            .ok_or_else(|| mismatch(site))
    }

    fn writable_shape(
        &self,
        owner: &Option<String>,
        site: &Node,
    ) -> Check<Option<Rc<attached::Shape>>> {
        owner
            .as_ref()
            .map(|owner| {
                self.shapes
                    .get(owner)
                    .filter(|shape| !shape.positional && self.bundled.visible(owner, site))
                    .cloned()
                    .ok_or_else(|| mismatch(site))
            })
            .transpose()
    }

    pub(super) fn write_item(
        &mut self,
        dst: &Data,
        key: Expr,
        value: Data,
        view: lists::Completion,
        site: &Node,
    ) -> Check<()> {
        match self.list_input(dst.clone()) {
            Data::Segments(parts) => self.write_boxed_list(&parts, Some(key), value, site),
            Data::Sequence(xs) => self.list_update(xs, key, value, site),
            Data::Columns(cols) => cols.update(self, key, &value, view, site),
            Data::List(items) => {
                let Expr::Literal(Value::Num(pos)) = &key else {
                    return Err(unsupported(site));
                };
                let i = usize::try_from(pos).map_err(|_| unsupported(site))?;
                let item = items.get(i).ok_or_else(|| unsupported(site))?;
                self.write_cell(item, value, None, site)
            }
            _ => Err(mismatch(site)),
        }
    }
}
