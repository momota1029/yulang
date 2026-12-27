//! §3c.6, §4b.1. A mutable list of any has one invariant center, but
//! writes may replace an element by a value with a different layout.
//! Store the same tagged packets as a heterogeneous branch join. An
//! indexed read selects the packet before opening its captures.
use super::*;
use crate::recursive::branch::{handlers::Closing, lists::Op as ListOp};
use lists::{Run, Segment};
use references::{ChildLayout, ItemShapes};

mod recipes;
mod walk;
use recipes::Recipe;

pub(super) struct Lifetime {
    first_region: usize,
    loop_read: Option<usize>,
    read: bool,
    recipes: Vec<Recipe>,
    collecting: Option<ItemShapes>,
}

fn list(array: usize, end: usize) -> Data {
    Data::Segments(Rc::new([Segment {
        source: Run::Items(array),
        top: rows::AnyPosition::Item,
        start: None,
        end,
    }]))
}

fn location(parts: &[Segment], site: &Node) -> Check<(usize, usize)> {
    let [
        Segment {
            source: Run::Items(array),
            top: rows::AnyPosition::Item,
            start: None,
            end,
        },
    ] = parts
    else {
        return Err(mismatch(site));
    };
    Ok((*array, *end))
}

impl Driver<'_> {
    pub(in super::super) fn boxed_list_cell(&mut self, value: &Data, site: &Node) -> Check<Data> {
        let (array, end) = self.box_items(value, None, site)?;
        self.effects.item_cells.insert(
            array,
            Lifetime {
                first_region: self.labels.len(),
                loop_read: None,
                read: false,
                recipes: Vec::new(),
                collecting: None,
            },
        );
        Ok(list(array, end))
    }

    fn box_items(
        &mut self,
        value: &Data,
        target: Option<usize>,
        site: &Node,
    ) -> Check<(usize, usize)> {
        if !value.is_sequence() {
            return Err(mismatch(site));
        }
        let len = match value {
            Data::List(xs) => Expr::Literal(Value::Num(xs.len().into())),
            Data::Segments(xs) => lists::segments_length(xs),
            Data::Packed(xs) => xs.len(),
            _ => self
                .list_length(arrays::Uses::sequence_register(value).ok_or_else(|| mismatch(site))?),
        };
        let from = self.slot(len);
        let end = self.transfer_cell(Expr::Read(from + 1));
        self.steps.push(Step::Set { to: end, from });
        let array = self.opaque(Kind::Closure);
        self.emit_control(Control::Closing(Closing::EmptyItems { to: array }));
        let mut arms = Vec::new();
        self.traverse(value.clone(), site, |d, item, _| {
            if let Some(target) = target {
                return d.store_item(target, array, None, item, site);
            }
            let Data::Choice(from) = d.choice_value(item, site)? else {
                return Err(mismatch(site));
            };
            arms.push(Port::Choice(from));
            d.emit_control(Control::Closing(Closing::StoreItem {
                array,
                index: None,
                from,
            }));
            Ok(())
        })?;
        if target.is_none() {
            let Port::Choice(table) = self.join_closures(&arms, site)? else {
                return Err(mismatch(site));
            };
            self.effects.origins.insert(array, table);
        }
        Ok((array, end))
    }

    pub(in super::super) fn snapshot_boxed_list(
        &mut self,
        parts: &[Segment],
        site: &Node,
    ) -> Check<Data> {
        let (array, size) = location(parts, site)?;
        let lifetime = self
            .effects
            .item_cells
            .get_mut(&array)
            .ok_or_else(|| mismatch(site))?;
        lifetime.read = true;
        lifetime.loop_read = (lifetime.first_region..self.labels.len())
            .find(|&id| self.labels[id].repeats && !self.labels[id].closed);
        if lifetime.recipes.is_empty()
            && (lifetime.loop_read.is_some()
                || !self.effects.active.is_empty()
                || !self.effects.tails.is_empty())
        {
            self.prepare_loop_items(array, site)?;
        }
        let to = self.copy_closure(array, site)?;
        self.steps.push(Step::Set { to, from: array });
        let end = self.transfer_cell(Expr::Read(size + 1));
        self.steps.push(Step::Set {
            to: end,
            from: size,
        });
        Ok(list(to, end))
    }

    pub(in super::super) fn read_boxed_item(
        &mut self,
        array: usize,
        key: Expr,
        site: &Node,
    ) -> Check<Data> {
        let index = self.slot(key);
        let to = self.copy_closure(array, site)?;
        self.emit_control(Control::Closing(Closing::Index { array, index, to }));
        Ok(Data::Choice(to))
    }

    pub(in super::super) fn write_boxed_list(
        &mut self,
        parts: &[Segment],
        index: Option<Expr>,
        value: Data,
        site: &Node,
    ) -> Check<()> {
        let (array, end) = location(parts, site)?;
        if let Some(key) = index {
            let zero = Expr::Literal(Value::Num(0.into()));
            let lo = self.slot(zero.clone());
            let key = self.slot(key);
            let offset = self.element(ListOp::CheckedOffset { lo, hi: end, key }, zero);
            let index = self.slot(offset);
            self.store_item(array, array, Some(index), value, site)?;
        } else {
            let (from, size) = self.box_items(&value, Some(array), site)?;
            self.steps.push(Step::Set { to: array, from });
            self.steps.push(Step::Set {
                to: end,
                from: size,
            });
        }
        Ok(())
    }

    fn store_item(
        &mut self,
        target: usize,
        array: usize,
        index: Option<usize>,
        value: Data,
        site: &Node,
    ) -> Check<()> {
        let from = self.item_source(target, value, site)?;
        self.emit_control(Control::Closing(Closing::StoreItem { array, index, from }));
        Ok(())
    }

    fn item_source(&mut self, target: usize, value: Data, site: &Node) -> Check<usize> {
        if let Some(from) = self.make_loop_item(target, &value, site)? {
            return Ok(from);
        }
        let Data::Choice(from) = self.choice_value(value, site)? else {
            return Err(mismatch(site));
        };
        // A choice may have joined several cells. Each contributes
        // later writes to the next iteration, even through a slice.
        if let Some(dest) = &self.effects.item_cells[&target].collecting
            && let Some(arms) = self.effects.closures.get(&self.effects.origin(from))
        {
            for arm in arms.iter() {
                if let Some((owner, _)) = self.effects.item_owners.get(&arm.tag)
                    && let Some(src) = &self.effects.item_cells[owner].collecting
                {
                    src.copy_to(dest);
                }
            }
        }
        if self.effects.accepts_callback(target, from) {
            return Ok(from);
        }
        // A slice selected by a case can combine an existing packet
        // with a fresh alternative. Re-encode only the selected item.
        if self.frozen_item_table(target) {
            self.repack_item(target, from, site)
        } else {
            let Port::Choice(table) =
                self.join_closures(&[Port::Choice(target), Port::Choice(from)], site)?
            else {
                return Err(mismatch(site));
            };
            self.effects.origins.insert(target, table);
            Ok(from)
        }
    }

    fn frozen_item_table(&self, array: usize) -> bool {
        let lifetime = &self.effects.item_cells[&array];
        lifetime.loop_read.is_some_and(|id| !self.labels[id].closed)
            || (lifetime.read
                && (!self.effects.tails.is_empty() || !self.effects.active.is_empty()))
    }
}
