//! §3c.6, §4b.1. A list of (any, int) always stores pairs, even
//! when the first component is itself a pair. Keep the alternatives
//! of the dynamic fields in a separate table from the enclosing rows.
use super::*;
use rows::{AnyPosition, Field, ItemCenter};

#[derive(Clone)]
pub(super) struct Projected {
    pub children: usize,
    tag: usize,
    slots: Data,
}

impl Driver<'_> {
    pub(super) fn prepare_projected(
        &mut self,
        array: usize,
        top: &AnyPosition,
        site: &Node,
    ) -> Check<()> {
        let children = self.opaque(Kind::Closure);
        let outer = &self.effects.item_cells[&array];
        self.effects.item_cells.insert(
            children,
            Lifetime {
                loop_read: outer.loop_read,
                read: true,
                ..Lifetime::new(outer.first_region)
            },
        );
        self.effects.closures.insert(children, Rc::new([]));
        if let AnyPosition::ListElement { element, .. } = top
            && **element != AnyPosition::Item
        {
            self.prepare_projected(children, element, site)?;
        } else {
            self.prepare_loop_items(children, site)?;
        }
        let slots = match top {
            AnyPosition::ProductFields {
                center: Some(center),
                ..
            } => self.projected_slots(center, children, site)?,
            AnyPosition::ListElement { element, .. } => {
                let child = self.copy_closure(children, site)?;
                let end = self.transfer_cell(Expr::Literal(Value::Num(0.into())));
                list(child, end, element.as_ref().clone())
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
            children,
            tag,
            slots,
        });
        Ok(())
    }

    fn projected_slots(
        &mut self,
        center: &ItemCenter,
        children: usize,
        site: &Node,
    ) -> Check<Data> {
        Ok(match center {
            ItemCenter::Any => Data::Choice(self.copy_closure(children, site)?),
            ItemCenter::List(_, element) if **element == ItemCenter::Any => {
                let child = self.copy_closure(children, site)?;
                let end = self.transfer_cell(Expr::Literal(Value::Num(0.into())));
                list(child, end, AnyPosition::Item)
            }
            ItemCenter::Fixed(_) | ItemCenter::List(..) | ItemCenter::ProductList(..) => center
                .column_shape()
                .and_then(|shape| self.item_slots(&shape))
                .ok_or_else(|| unsupported(site))?,
            ItemCenter::Product(fields)
                if matches!(fields.keys().next(), Some(Field::Index(_))) =>
            {
                Data::Tuple(
                    fields
                        .values()
                        .map(|field| self.projected_slots(field, children, site))
                        .collect::<Check<_>>()?,
                )
            }
            ItemCenter::Product(fields) => Data::Record(
                None,
                Rc::new(
                    fields
                        .iter()
                        .map(|(key, field)| {
                            let Field::Name(k) = key else {
                                return Err(mismatch(site));
                            };
                            Ok((k.clone(), self.projected_slots(field, children, site)?))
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
        self.write_projected(&plan.slots, value, plan.children, site)?;
        let to = self.opaque(Kind::Closure);
        self.emit_control(Control::Closing(Closing::Make { tag: plan.tag, to }));
        Ok(to)
    }

    fn write_projected(
        &mut self,
        target: &Data,
        value: &Data,
        children: usize,
        site: &Node,
    ) -> Check<()> {
        match (target, value) {
            (Data::Choice(to), _) => {
                let from = self.item_source(children, value.clone(), site)?;
                self.steps.push(Step::Set { to: *to, from });
            }
            (Data::Segments(parts), _) => {
                let (to, end) = location(parts, site)?;
                let (from, size) =
                    self.box_items(value, Some((children, &parts[0].top)), None, site)?;
                self.steps.push(Step::Set { to, from });
                self.steps.push(Step::Set {
                    to: end,
                    from: size,
                });
            }
            (Data::Tuple(xs), Data::Tuple(ys)) if xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.write_projected(x, y, children, site)?;
                }
            }
            (Data::Record(None, xs), Data::Record(None, ys)) => {
                for (k, x) in xs.iter() {
                    self.write_projected(
                        x,
                        ys.get(k).ok_or_else(|| mismatch(site))?,
                        children,
                        site,
                    )?;
                }
            }
            _ => self.write_packet(target, value.clone(), site)?,
        }
        Ok(())
    }
}
