//! §3c.6. Each dynamic field owns a separate table of alternatives.
//! Allocate or snapshot the fields in the same order on every pass.
use super::*;
use rows::{AnyPosition, Field, ItemCenter};

#[derive(Clone, Copy)]
pub(super) enum CopyCell {
    Allocate,
    Read,
}

impl Driver<'_> {
    pub(super) fn copy_cell_value(
        &mut self,
        value: &Data,
        center: &ItemCenter,
        mode: CopyCell,
        site: &Node,
    ) -> Check<Data> {
        match center {
            ItemCenter::Product(fields) => match value {
                Data::Tuple(xs) if xs.len() == fields.len() => {
                    let mut out = Vec::with_capacity(fields.len());
                    for (key, ty) in fields {
                        let Field::Index(i) = key else {
                            return Err(mismatch(site));
                        };
                        let input = xs.get(*i).ok_or_else(|| mismatch(site))?;
                        out.push(self.copy_cell_value(input, ty, mode, site)?);
                    }
                    Ok(Data::Tuple(out.into()))
                }
                Data::Record(None, xs) => {
                    let mut out = Fields::with_capacity(fields.len());
                    for (key, ty) in fields {
                        let Field::Name(k) = key else {
                            return Err(mismatch(site));
                        };
                        let input = xs.get(k).ok_or_else(|| mismatch(site))?;
                        out.insert(k.clone(), self.copy_cell_value(input, ty, mode, site)?);
                    }
                    Ok(Data::Record(None, Rc::new(out)))
                }
                _ => Err(mismatch(site)),
            },
            ItemCenter::Any => match mode {
                CopyCell::Allocate => self.any_cell(value.clone(), site),
                CopyCell::Read => {
                    let Data::Choice(slot) = value else {
                        return Err(mismatch(site));
                    };
                    self.snapshot_item_slot(*slot, &AnyPosition::Item, site)
                        .map(Data::Choice)
                }
            },
            ItemCenter::List(..) | ItemCenter::ProductList(..)
                if let Some(top) = list_position(center) =>
            {
                self.copy_list_field(value, top, mode, site)
            }
            ItemCenter::Fixed(_) | ItemCenter::List(..) | ItemCenter::ProductList(..) => match mode
            {
                CopyCell::Allocate => self.snapshot_for_update(value, site),
                CopyCell::Read => self.cell_snapshot(value, site),
            },
        }
    }

    fn copy_list_field(
        &mut self,
        value: &Data,
        top: AnyPosition,
        mode: CopyCell,
        site: &Node,
    ) -> Check<Data> {
        match mode {
            CopyCell::Allocate => self.boxed_list_cell(value, top, site),
            CopyCell::Read => {
                let Data::Segments(parts) = value else {
                    return Err(mismatch(site));
                };
                self.snapshot_boxed_list(parts, site)
            }
        }
    }
}

// Reopen each list with the same element projection as a standalone
// list. A fixed column has no dynamic position and keeps its layout.
fn list_position(center: &ItemCenter) -> Option<AnyPosition> {
    Some(match center {
        ItemCenter::List(_, item) if **item == ItemCenter::Any => AnyPosition::Item,
        ItemCenter::ProductList(_, row, paths) => AnyPosition::ProductFields {
            paths: paths.clone(),
            center: Some(row.clone()),
        },
        ItemCenter::List(_, item) => {
            let (ItemCenter::List(kind, _) | ItemCenter::ProductList(kind, ..)) = item.as_ref()
            else {
                return None;
            };
            AnyPosition::ListElement {
                kind: *kind,
                element: Rc::new(list_position(item)?),
            }
        }
        _ => return None,
    })
}
