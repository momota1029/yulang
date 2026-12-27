//! §3c.6, §4b.1. A list with any fields has one invariant center, but
//! writes may replace an element by a value with a different layout.
//! Store the same tagged packets as a heterogeneous branch join. An
//! indexed read selects the packet before opening its captures.
use super::*;
use crate::recursive::branch::{handlers::Closing, lists::Op as ListOp};
use lists::{Run, Segment};
use references::{ChildLayout, ItemShapes};

mod projected;
mod recipes;
mod walk;
use recipes::Recipe;

pub(super) struct Lifetime {
    first_region: usize,
    loop_read: Option<usize>,
    read: bool,
    recipes: Vec<Recipe>,
    collecting: Option<ItemShapes>,
    projected: Option<projected::Projected>,
}

impl Lifetime {
    fn new(first_region: usize) -> Self {
        Self {
            first_region,
            loop_read: None,
            read: false,
            recipes: Vec::new(),
            collecting: None,
            projected: None,
        }
    }
}

fn list(array: usize, end: usize, top: rows::AnyPosition) -> Data {
    Data::Segments(Rc::new([Segment {
        source: Run::Items(array),
        top,
        start: None,
        end,
    }]))
}

fn location(parts: &[Segment], site: &Node) -> Check<(usize, usize)> {
    let [
        Segment {
            source: Run::Items(array),
            start: None,
            end,
            ..
        },
    ] = parts
    else {
        return Err(mismatch(site));
    };
    Ok((*array, *end))
}

impl Driver<'_> {
    // A location declared as any holds one captured value. Give it a
    // private slot even when the initializer is another location's read.
    // Reuse the item alternatives for later writes and loop snapshots.
    pub(in super::super) fn any_cell(&mut self, value: Data, site: &Node) -> Check<Data> {
        let Data::Choice(from) = self.choice_value(value, site)? else {
            return Err(mismatch(site));
        };
        let to = self.copy_closure(from, site)?;
        self.steps.push(Step::Set { to, from });
        self.effects
            .item_cells
            .insert(to, Lifetime::new(self.labels.len()));
        Ok(Data::Choice(to))
    }

    pub(in super::super) fn write_any_cell(
        &mut self,
        to: usize,
        value: Data,
        site: &Node,
    ) -> Check<()> {
        if !self.effects.item_cells.contains_key(&to) {
            return Err(mismatch(site));
        }
        let from = self.item_source(to, value, site)?;
        self.steps.push(Step::Set { to, from });
        Ok(())
    }

    pub(in super::super) fn boxed_list_cell(
        &mut self,
        value: &Data,
        top: rows::AnyPosition,
        site: &Node,
    ) -> Check<Data> {
        let (array, end) = self.box_items(value, None, None, site)?;
        self.effects
            .item_cells
            .insert(array, Lifetime::new(self.labels.len()));
        Ok(list(array, end, top))
    }

    pub(in super::super) fn expect_boxed_items(
        &mut self,
        parts: Rc<[Segment]>,
        item: &Node,
        site: &Node,
        header: bool,
    ) -> Check<Data> {
        let top = parts[0].top.clone();
        let (array, end) =
            self.box_items(&Data::Segments(parts), None, Some((item, header)), site)?;
        Ok(list(array, end, top))
    }

    fn box_items(
        &mut self,
        value: &Data,
        target: Option<(usize, &rows::AnyPosition)>,
        expected: Option<(&Node, bool)>,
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
        if target.is_some() && matches!(value, Data::Sequence(i) if self.known_empty(*i)) {
            return Ok((array, end));
        }
        self.traverse(value.clone(), site, |d, item, _| {
            if let Some(target) = target {
                return d.store_item(target, array, None, item, site);
            }
            let item = match expected {
                Some((ty, header)) => d.expect_in(item, ty, site, header)?,
                None => item,
            };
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

    pub(in super::super) fn snapshot_item_slot(
        &mut self,
        array: usize,
        top: &rows::AnyPosition,
        site: &Node,
    ) -> Check<usize> {
        let lifetime = self
            .effects
            .item_cells
            .get_mut(&array)
            .ok_or_else(|| mismatch(site))?;
        lifetime.read = true;
        lifetime.loop_read = (lifetime.first_region..self.labels.len())
            .find(|&id| self.labels[id].repeats && !self.labels[id].closed);
        if let Some(plan) = &lifetime.projected {
            let (mut child, loop_read) = (plan.children, lifetime.loop_read);
            loop {
                let inner = self.effects.item_cells.get_mut(&child).unwrap();
                inner.loop_read = loop_read;
                let Some(next) = &inner.projected else { break };
                child = next.children;
            }
        } else if lifetime.recipes.is_empty()
            && (lifetime.loop_read.is_some()
                || !self.effects.active.is_empty()
                || !self.effects.tails.is_empty())
        {
            if *top == rows::AnyPosition::Item {
                self.prepare_loop_items(array, site)?;
            } else {
                self.prepare_projected(array, top, site)?;
            }
        }
        let to = self.copy_closure(array, site)?;
        self.steps.push(Step::Set { to, from: array });
        Ok(to)
    }

    pub(in super::super) fn snapshot_boxed_list(
        &mut self,
        parts: &[Segment],
        site: &Node,
    ) -> Check<Data> {
        let (array, size) = location(parts, site)?;
        let to = self.snapshot_item_slot(array, &parts[0].top, site)?;
        let end = self.transfer_cell(Expr::Read(size + 1));
        self.steps.push(Step::Set {
            to: end,
            from: size,
        });
        Ok(list(to, end, parts[0].top.clone()))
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
            self.store_item((array, &parts[0].top), array, Some(index), value, site)?;
        } else {
            let (from, size) = self.box_items(&value, Some((array, &parts[0].top)), None, site)?;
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
        (target, top): (usize, &rows::AnyPosition),
        array: usize,
        index: Option<usize>,
        mut value: Data,
        site: &Node,
    ) -> Check<()> {
        if let rows::AnyPosition::ProductFields {
            center: Some(center),
            ..
        } = top
        {
            center.check_write(&mut value, site)?;
        }
        let value = match top {
            rows::AnyPosition::ListElement { element, .. } => self.freeze_list(value, element),
            _ => value,
        };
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
