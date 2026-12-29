//! §3c.6, §4b.1. A list of (any, int) always stores pairs, even
//! when the first component is itself a pair. Keep the alternatives
//! of the dynamic fields in a separate table from the enclosing rows.
use super::*;
use rows::{AnyPosition, Field, ItemCenter};

#[derive(Clone)]
pub(super) struct Projected {
    pub children: Box<[usize]>,
    tag: usize,
    slots: Data,
}

// Scalar projections can share their alternatives. Give each nested list
// its own table so an empty one has no alternatives from its siblings.
#[derive(Default)]
struct Tables {
    any: Option<usize>,
    all: Vec<usize>,
}

impl AnyPosition {
    // Reuse an existing arrangement of slots, even when a mapper's
    // type argument is still open. A field path alone has no layout.
    pub(in super::super::super) fn has_slots(&self) -> bool {
        match self {
            Self::ProductFields { layout, .. } => !matches!(layout, rows::ProductLayout::Unknown),
            Self::OptionPayload { payload, .. } => payload.has_slots(),
            Self::ListElement { element, .. } => element.has_slots(),
            Self::Item | Self::Alternatives(_) => true,
        }
    }
}

impl Driver<'_> {
    pub(super) fn prepare_projected(
        &mut self,
        array: usize,
        top: &AnyPosition,
        site: &Node,
    ) -> Check<()> {
        let mut children = Tables::default();
        let slots = match top {
            AnyPosition::OptionPayload { payload, .. } => {
                let arg = self.projected_child(array, payload, false, &mut children, site)?;
                self.option_slots(Data::Choice(arg), site)?
            }
            AnyPosition::ProductFields {
                layout: rows::ProductLayout::Solved(center),
                ..
            } => self.structured_slots(center, site, &mut Some((array, &mut children)))?,
            AnyPosition::ProductFields {
                layout: rows::ProductLayout::Open(center),
                ..
            } => self.structured_slots(center, site, &mut Some((array, &mut children)))?,
            AnyPosition::ListElement { element, .. } => {
                self.projected_list(array, element, &mut children, site)?
            }
            _ => return Err(unsupported(site)),
        };
        let mut body = slots.clone();
        let layout = Self::capture_layout(&mut body, site)?;
        let tag = self.steps.len();
        self.emit_control(Control::Closing(Closing::Recipe { layout }));
        let mut cases = self.effects.closures[&self.effects.origin(array)].to_vec();
        cases.push(escape::Alternative {
            tag,
            other: Vec::new(),
            body,
        });
        self.effects.origins.remove(&array);
        self.effects.closures.insert(array, cases.into());
        self.effects.item_cells.get_mut(&array).unwrap().projected = Some(Projected {
            children: children.all.into_boxed_slice(),
            tag,
            slots,
        });
        Ok(())
    }

    fn projected_child(
        &mut self,
        parent: usize,
        top: &AnyPosition,
        list: bool,
        tables: &mut Tables,
        site: &Node,
    ) -> Check<usize> {
        if !list
            && top.whole_item()
            && let Some(table) = tables.any
        {
            return self.copy_closure(table, site);
        }
        let table = self.opaque(Kind::Closure);
        let outer = &self.effects.item_cells[&parent];
        self.effects.item_cells.insert(
            table,
            Lifetime {
                loop_read: outer.loop_read,
                read: true,
                ..Lifetime::new(outer.first_region)
            },
        );
        self.effects.closures.insert(table, Rc::new([]));
        if top.whole_item() {
            if !list {
                tables.any = Some(table);
            }
            self.prepare_loop_items(table, site, list)?;
        } else {
            self.prepare_projected(table, top, site)?;
        }
        tables.all.push(table);
        self.copy_closure(table, site)
    }

    fn projected_list(
        &mut self,
        parent: usize,
        element: &AnyPosition,
        tables: &mut Tables,
        site: &Node,
    ) -> Check<Data> {
        let child = self.projected_child(parent, element, true, tables, site)?;
        let end = self.transfer_cell(Expr::Literal(Value::Num(0.into())));
        Ok(list(child, end, element.clone()))
    }

    pub(in super::super::super) fn accumulator_slots(
        &mut self,
        center: &ItemCenter,
        site: &Node,
    ) -> Check<Data> {
        self.structured_slots(center, site, &mut None)
    }

    fn structured_slots<L: rows::ItemLeaf>(
        &mut self,
        center: &ItemCenter<L>,
        site: &Node,
        projection: &mut Option<(usize, &mut Tables)>,
    ) -> Check<Data> {
        Ok(match center {
            ItemCenter::Opt(_, item) if let Some(top) = item.position() => {
                let payload = if let Some((array, tables)) = projection {
                    Data::Choice(self.projected_child(*array, &top, false, tables, site)?)
                } else {
                    self.structured_slots(item, site, projection)?
                };
                self.option_slots(payload, site)?
            }
            ItemCenter::Any | ItemCenter::Union(_) => {
                if let Some((array, tables)) = projection {
                    Data::Choice(self.projected_child(
                        *array,
                        &AnyPosition::Item,
                        false,
                        tables,
                        site,
                    )?)
                } else {
                    self.vacant_any_cell()
                }
            }
            ItemCenter::List(_, item) if let Some(top) = item.position() => {
                let Some((array, tables)) = projection else {
                    return Err(mismatch(site));
                };
                self.projected_list(*array, &top, tables, site)?
            }
            ItemCenter::Fixed(_) | ItemCenter::List(..) | ItemCenter::Opt(..) => {
                let shape = center.column_shape().ok_or_else(|| unsupported(site))?;
                self.item_slots(&shape, site)?
            }
            ItemCenter::Product(fields, _)
                if matches!(fields.keys().next(), Some(Field::Index(_))) =>
            {
                Data::Tuple(
                    fields
                        .values()
                        .map(|field| self.structured_slots(field, site, projection))
                        .collect::<Check<_>>()?,
                )
            }
            ItemCenter::Product(fields, optional) => Data::Record(
                None,
                Rc::new(
                    fields
                        .iter()
                        .map(|(key, field)| {
                            let Field::Name(k) = key else {
                                return Err(mismatch(site));
                            };
                            let slot = self.structured_slots(field, site, projection)?;
                            let slot = if optional.contains(key) {
                                self.optional_item_slot(slot)
                            } else {
                                slot
                            };
                            Ok((k.clone(), slot))
                        })
                        .collect::<Check<_>>()?,
                ),
            ),
        })
    }

    pub(super) fn pack_projected(
        &mut self,
        plan: &Projected,
        value: &Data,
        site: &Node,
    ) -> Check<usize> {
        self.write_projected(&plan.slots, value, site)?;
        let to = self.opaque(Kind::Closure);
        self.emit_control(Control::Closing(Closing::Make { tag: plan.tag, to }));
        Ok(to)
    }

    fn write_projected(&mut self, target: &Data, value: &Data, site: &Node) -> Check<()> {
        match (target, value) {
            (Data::Choice(to), _) => self.write_any_cell(*to, value.clone(), site)?,
            // The tag selects an entire structured value. Select it
            // before projecting its children into their own tables.
            (
                Data::Segments(_) | Data::Variant(..) | Data::Tuple(_) | Data::Record(None, _),
                Data::Choice(slot),
            ) => {
                self.dispatch(*slot, site, |d, inner| {
                    d.write_projected(target, &inner, site)?;
                    Ok(Data::unit())
                })?;
            }
            (Data::Segments(parts), _) => {
                let (to, end, top) = location(parts, site)?;
                let (from, size) = self.box_items(
                    value,
                    top,
                    Packing::Replacement(self.effects.origin(to)),
                    site,
                )?;
                self.steps.push(Step::Set { to, from });
                self.steps.push(Step::Set {
                    to: end,
                    from: size,
                });
            }
            (Data::Tuple(xs), Data::Tuple(ys)) if xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.write_projected(x, y, site)?;
                }
            }
            (Data::Record(None, xs), Data::Record(None, ys)) => {
                for (k, x) in xs.iter() {
                    let value = ys.get(k);
                    if let Data::Optional(pair) = x {
                        self.write_optional_field(pair, value, site, |d, target, payload| {
                            d.write_projected(target, payload, site)
                        })?;
                    } else {
                        self.write_projected(x, value.ok_or_else(|| mismatch(site))?, site)?;
                    }
                }
            }
            _ => self.write_packet(target, value.clone(), site)?,
        }
        Ok(())
    }
}
