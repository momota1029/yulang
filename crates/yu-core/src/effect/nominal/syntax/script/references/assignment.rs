//! §3c.6. Keep the evaluated index and replacement separate from the
//! live contents supplied by the reference at the time of the write.
use super::*;

#[derive(Clone)]
pub(in super::super) enum Change {
    Replace(Data),
    Item(Expr, Data),
    Splice(flow::Range, Expr),
}

impl Driver<'_> {
    // A user implementation of run can call the transformation more
    // than once. Each invocation must leave its input value intact.
    pub(in super::super) fn apply_patch(
        &mut self,
        mut record: Data,
        path: &[String],
        change: Change,
        site: &Node,
    ) -> Check<Data> {
        let mut at = &mut record;
        let mut shape = None;
        for key in path {
            let Data::Record(owner, fields) = at else {
                return Err(mismatch(site));
            };
            shape = self.writable_shape(owner, site)?;
            at = Rc::make_mut(fields)
                .get_mut(key)
                .ok_or_else(|| mismatch(site))?;
            if matches!(at, Data::Optional(_)) {
                return Err(mismatch(site));
            }
        }
        let mut value = match change {
            Change::Replace(value) => value,
            Change::Splice(range, insert) => self.splice_string(at.clone(), range, insert, site)?,
            Change::Item(key, value) => {
                let copy = match &*at {
                    Data::Segments(parts) => {
                        self.boxed_list_cell(at, parts[0].top.clone(), site)?
                    }
                    Data::List(xs) if let Some(top) = xs.top.clone() => {
                        self.boxed_list_cell(at, top, site)?
                    }
                    _ => self.snapshot_for_update(at, site)?,
                };
                self.write_item(&copy, key, value, site)?;
                copy
            }
        };
        if let (Some(shape), Some(key)) = (shape, path.last()) {
            let (_, ty) = shape
                .ordered
                .iter()
                .find(|(label, _)| label == key)
                .ok_or_else(|| mismatch(site))?;
            value = self.checked_field(value, ty.as_ref(), site, &shape)?;
        }
        *at = value;
        Ok(record)
    }

    // A local cell already owns writable list registers. Walk the
    // current location after the RHS rather than copying the whole row.
    pub(super) fn writable_field<'a>(
        &self,
        mut at: &'a Data,
        path: &[String],
        site: &Node,
    ) -> Check<&'a Data> {
        for key in path {
            let Data::Record(owner, fields) = at else {
                return Err(mismatch(site));
            };
            self.writable_shape(owner, site)?;
            at = fields.get(key).ok_or_else(|| mismatch(site))?;
            if matches!(at, Data::Optional(_)) {
                return Err(mismatch(site));
            }
        }
        Ok(at)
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
        site: &Node,
    ) -> Check<()> {
        match self.list_input(dst.clone()) {
            Data::Segments(parts) => self.write_boxed_list(&parts, Some(key), value, site),
            Data::Sequence(xs) => self.list_update(xs, key, value, site),
            Data::Columns(cols) => cols.update(self, key, &value, site),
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
