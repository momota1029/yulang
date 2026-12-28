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

// Opaque leaves can share their alternatives. Each nested projected
// list needs a separate table whose recipes describe its own row type.
#[derive(Default)]
struct Tables {
    any: Option<usize>,
    all: Vec<usize>,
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
            AnyPosition::ProductFields {
                center: Some(center),
                ..
            } => self.projected_slots(center, array, &mut children, site)?,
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
        tables: &mut Tables,
        site: &Node,
    ) -> Check<usize> {
        if *top == AnyPosition::Item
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
        if *top == AnyPosition::Item {
            tables.any = Some(table);
            self.prepare_loop_items(table, site)?;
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
        let child = self.projected_child(parent, element, tables, site)?;
        let end = self.transfer_cell(Expr::Literal(Value::Num(0.into())));
        Ok(list(child, end, element.clone()))
    }

    fn projected_slots(
        &mut self,
        center: &ItemCenter,
        array: usize,
        tables: &mut Tables,
        site: &Node,
    ) -> Check<Data> {
        Ok(match center {
            ItemCenter::Any => {
                Data::Choice(self.projected_child(array, &AnyPosition::Item, tables, site)?)
            }
            ItemCenter::List(_, item) if let Some(top) = item.position() => {
                self.projected_list(array, &top, tables, site)?
            }
            ItemCenter::Fixed(_) | ItemCenter::List(..) => center
                .column_shape()
                .and_then(|shape| self.item_slots(&shape))
                .ok_or_else(|| unsupported(site))?,
            ItemCenter::Product(fields, _)
                if matches!(fields.keys().next(), Some(Field::Index(_))) =>
            {
                Data::Tuple(
                    fields
                        .values()
                        .map(|field| self.projected_slots(field, array, tables, site))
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
                            let slot = self.projected_slots(field, array, tables, site)?;
                            let slot = if optional.contains(key) {
                                let flag = self.transfer_cell(Expr::Literal(Value::Bit(false)));
                                Data::optional(Data::Scalar(Base::Bool, Expr::Read(flag + 1)), slot)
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
            (Data::Choice(to), _) => {
                let from = self.item_source(self.effects.origin(*to), value.clone(), site)?;
                self.steps.push(Step::Set { to: *to, from });
            }
            (Data::Segments(parts), _) => {
                let (to, end) = location(parts, site)?;
                let (from, size) = self.box_items(
                    value,
                    &parts[0].top,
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
