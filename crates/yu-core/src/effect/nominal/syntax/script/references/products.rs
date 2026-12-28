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
            ItemCenter::Product(fields, optional) => match value {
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
                        let item = if optional.contains(key) {
                            let inactive;
                            let (flag, payload) = match xs.get(k) {
                                Some(Data::Optional(pair)) => (pair.0.clone(), &pair.1),
                                Some(value) => (Data::literal(Value::Bit(true)), value),
                                None if matches!(mode, CopyCell::Allocate) => {
                                    inactive = ty.inactive_item(self, site)?;
                                    (Data::literal(Value::Bit(false)), &inactive)
                                }
                                None => return Err(mismatch(site)),
                            };
                            let flag = self.cell_snapshot(&flag, site)?;
                            let gate = self.unless(flag.clone(), site)?;
                            let payload = self.copy_cell_value(payload, ty, mode, site)?;
                            self.patch(gate);
                            Data::optional(flag, payload)
                        } else {
                            let input = xs.get(k).ok_or_else(|| mismatch(site))?;
                            self.copy_cell_value(input, ty, mode, site)?
                        };
                        out.insert(k.clone(), item);
                    }
                    Ok(Data::Record(None, Rc::new(out)))
                }
                _ => Err(mismatch(site)),
            },
            ItemCenter::Opt(owner, item) if let Some(payload) = item.position() => match mode {
                CopyCell::Allocate => {
                    let to = self.vacant_any_cell();
                    let slots = self.option_slots(to, site)?;
                    self.write_joined(&slots, value.clone(), site)?;
                    Ok(slots)
                }
                CopyCell::Read => {
                    // The constructor captures the value of its payload slot.
                    // On a loop back edge its table must include later writes.
                    for sample in self.choice_samples(value, site)? {
                        if let Data::Symbol(_, Some(arg)) = sample {
                            let Data::Choice(i) = *arg else {
                                return Err(mismatch(site));
                            };
                            self.prepare_item_read(i, &payload, site)?;
                        }
                    }
                    if payload == AnyPosition::Item {
                        self.cell_snapshot(value, site)
                    } else {
                        self.project_option(value.clone(), *owner, &payload, site)
                    }
                }
            },
            ItemCenter::Opt(..) => match mode {
                CopyCell::Allocate => {
                    let slots = self.item_slots(
                        &center.column_shape().ok_or_else(|| unsupported(site))?,
                        site,
                    )?;
                    self.write_joined(&slots, value.clone(), site)?;
                    Ok(slots)
                }
                CopyCell::Read => self.cell_snapshot(value, site),
            },
            ItemCenter::Any | ItemCenter::Union(_) => match mode {
                CopyCell::Allocate => self.any_cell(value.clone(), site),
                CopyCell::Read => {
                    let Data::Choice(slot) = value else {
                        return Err(mismatch(site));
                    };
                    self.snapshot_item_slot(*slot, &AnyPosition::Item, site)
                        .map(Data::Choice)
                }
            },
            ItemCenter::List(_, item)
                if matches!(mode, CopyCell::Allocate)
                    && let Data::Sequence(xs) = value
                    && let Some(base) = item.scalar_target() =>
            {
                let slot = self.copy_list(*xs);
                self.pin_list(slot, base, site).map(Data::Sequence)
            }
            ItemCenter::List(_, item) if let Some(top) = item.position() => {
                self.copy_list_field(value, top, mode, site)
            }
            ItemCenter::List(_, item)
                if matches!(mode, CopyCell::Allocate)
                    && let Some(shape) = item.column_shape()
                    && shape != lists::RowShape::Leaf
                    && (lists::has_record_view(&shape)
                        || matches!(value, Data::Sequence(i) if self.known_empty(*i))) =>
            {
                let cols = self.column_view(value.clone(), &shape, site)?;
                self.snapshot_for_update(&Data::Columns(cols), site)
            }
            ItemCenter::Fixed(_) | ItemCenter::List(..) => match mode {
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
