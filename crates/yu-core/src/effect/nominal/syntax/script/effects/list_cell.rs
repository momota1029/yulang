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
    // A nonempty initial table can already cover every read
    // without any additional writer. Consume its plan only once.
    prepared: bool,
    recipes: Vec<Recipe>,
    collecting: Option<ItemShapes>,
    projected: Option<projected::Projected>,
}

#[derive(Clone, Copy)]
enum Packing<'a> {
    Initial,
    Replacement(usize),
    Checked(&'a Node, bool),
}

impl Lifetime {
    fn new(first_region: usize) -> Self {
        Self {
            first_region,
            loop_read: None,
            read: false,
            prepared: false,
            recipes: Vec::new(),
            collecting: None,
            projected: None,
        }
    }
}

fn list(array: usize, end: usize, top: rows::AnyPosition) -> Data {
    Data::Segments(Rc::new([Segment {
        source: Run::Items(array),
        top: Some(top),
        start: None,
        end,
    }]))
}

fn location<'a>(parts: &'a [Segment], site: &Node) -> Check<(usize, usize, &'a rows::AnyPosition)> {
    let [
        Segment {
            source: Run::Items(array),
            start: None,
            end,
            top: Some(top),
        },
    ] = parts
    else {
        return Err(mismatch(site));
    };
    Ok((*array, *end, top))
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

    // NestedColumns.optional_packet_update. The option owns the tag.
    // The just payload can acquire alternatives after a nil initializer.
    pub(in super::super) fn vacant_any_cell(&mut self) -> Data {
        let to = self.opaque(Kind::Closure);
        self.effects.closures.insert(to, Rc::new([]));
        self.effects
            .item_cells
            .insert(to, Lifetime::new(self.labels.len()));
        Data::Choice(to)
    }

    pub(in super::super) fn write_any_cell(
        &mut self,
        to: usize,
        value: Data,
        site: &Node,
    ) -> Check<()> {
        // Projected Make slots share a table but have separate registers.
        // A standalone cell owns its table even after a write grows it.
        let target = if self.effects.item_cells.contains_key(&to) {
            to
        } else {
            self.effects.origin(to)
        };
        if !self.effects.item_cells.contains_key(&target) {
            return Err(mismatch(site));
        }
        let from = self.item_source(target, value, site)?;
        self.steps.push(Step::Set { to, from });
        Ok(())
    }

    pub(in super::super) fn boxed_list_cell(
        &mut self,
        value: &Data,
        top: rows::AnyPosition,
        site: &Node,
    ) -> Check<Data> {
        self.boxed_list_cell_at(value, top, site, self.labels.len())
    }

    pub(in super::super) fn boxed_list_cell_at(
        &mut self,
        value: &Data,
        top: rows::AnyPosition,
        site: &Node,
        first_region: usize,
    ) -> Check<Data> {
        let (array, end) = self.box_items(value, &top, Packing::Initial, site)?;
        self.effects
            .item_cells
            .insert(array, Lifetime::new(first_region));
        Ok(list(array, end, top))
    }

    // A fold owns its register. No step writes the accumulator until
    // its callback has returned. Escaping values are captured as usual
    // and retain their old item handle through copy-on-write.
    pub(in super::super) fn fold_boxed_list(
        &mut self,
        source: Data,
        seed: &Data,
        top: rows::AnyPosition,
        start: usize,
        site: &Node,
        mut step: impl FnMut(&mut Self, Data, Data) -> Check<Data>,
    ) -> Check<Data> {
        let state = self.boxed_list_cell(seed, top, site)?;
        let Data::Segments(parts) = &state else {
            unreachable!()
        };
        let (array, end, top) = location(parts, site)?;
        self.traverse_from(source, site, start, |d, item, _| {
            d.prepare_item_read(array, top, site)?;
            let next = step(d, state.clone(), item)?;
            if matches!(next, Data::Never(_)) {
                return Ok(());
            }
            if let Data::Segments(result) = &next
                && d.extend_accumulator(array, end, top, result, site)?
            {
                return Ok(());
            }
            d.write_boxed_list(parts, None, next, site)
        })?;
        self.snapshot_boxed_list(parts, site)
    }

    // FoldColumns.packed_append_fold. Only the exact uncut prefix can
    // be retained. A window, a permutation or another item array takes
    // the general replacement path, before any writes have been emitted.
    fn extend_accumulator(
        &mut self,
        array: usize,
        end: usize,
        top: &rows::AnyPosition,
        result: &[Segment],
        site: &Node,
    ) -> Check<bool> {
        let Some((prefix, suffix)) = result.split_first() else {
            return Ok(false);
        };
        if !matches!(prefix.source, Run::Items(i) if i == array)
            || prefix.start.is_some()
            || prefix.end != end
            || prefix.top.as_ref() != Some(top)
        {
            return Ok(false);
        }
        let Some(last) = suffix.last() else {
            return Ok(true);
        };
        if let [
            Segment {
                source: Run::List(value @ (Data::Sequence(_) | Data::Columns(_))),
                start: None,
                ..
            },
        ] = suffix
        {
            // All columns of this run were frozen by the callback.
            self.traverse(value.clone(), site, |d, v, _| {
                d.store_item((array, top), array, None, v, site)
            })?;
        } else {
            // A literal may mention the old accumulator more than once.
            // Capture the entire suffix before extending the prefix.
            let mut values = smallvec::SmallVec::<[&Data; 2]>::new();
            for part in suffix {
                let Run::List(Data::List(items)) = &part.source else {
                    return Ok(false);
                };
                if part.start.is_some() || items.owner().is_some() {
                    return Ok(false);
                }
                values.extend(items.iter());
            }
            let pending = values
                .into_iter()
                .map(|v| self.stored_item(array, top, v.clone(), site))
                .collect::<Check<smallvec::SmallVec<[usize; 2]>>>()?;
            for from in pending {
                self.emit_control(Control::Closing(Closing::StoreItem {
                    array,
                    index: None,
                    from,
                }));
            }
        }
        self.steps.push(Step::Set {
            to: end,
            from: last.end,
        });
        Ok(true)
    }

    pub(in super::super) fn expect_boxed_items(
        &mut self,
        parts: Rc<[Segment]>,
        item: &Node,
        site: &Node,
        header: bool,
    ) -> Check<Data> {
        let top = parts
            .first()
            .and_then(|part| part.top.clone())
            .ok_or_else(|| mismatch(site))?;
        let (array, end) = self.box_items(
            &Data::Segments(parts),
            &top,
            Packing::Checked(item, header),
            site,
        )?;
        let top = self.stored_item_position(item).unwrap_or(top);
        Ok(list(array, end, top))
    }

    fn box_items(
        &mut self,
        value: &Data,
        top: &rows::AnyPosition,
        packing: Packing<'_>,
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
        if arrays::Uses::sequence_register(value).is_some_and(|i| self.known_empty(i))
            || matches!(value, Data::List(xs) if xs.is_empty())
        {
            // The empty seed contributes no payload layout. In particular
            // it cannot introduce a scalar arm into a projected row.
            if !matches!(packing, Packing::Replacement(_)) {
                self.effects.closures.insert(array, Rc::new([]));
            }
            return Ok((array, end));
        }
        self.traverse(value.clone(), site, |d, item, _| {
            let item = match packing {
                Packing::Replacement(target) => {
                    return d.store_item((target, top), array, None, item, site);
                }
                Packing::Checked(ty, header) => d.expect_in(item, ty, site, header)?,
                Packing::Initial => item,
            };
            // As on a later write, preserve empty inner lists before
            // capturing the row loses the original writer.
            let item = d.freeze_item(item, top, site)?;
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
        if !matches!(packing, Packing::Replacement(_)) {
            let Port::Choice(table) = self.join_closures(&arms, site)? else {
                return Err(mismatch(site));
            };
            self.effects.origins.insert(array, table);
        }
        Ok((array, end))
    }

    pub(in super::super) fn vacant_item_table(&self, array: usize) -> bool {
        self.effects.closures[&self.effects.origin(array)].is_empty()
    }

    // A read cannot see a later write unless control can return to it.
    // A loop or a recursive invocation can still add new constructors.
    pub(in super::super) fn initially_empty_items(&self, array: usize) -> bool {
        self.vacant_item_table(array)
            && self.effects.tails.is_empty()
            && self.effects.active.is_empty()
            && self.effects.item_cells.get(&array).is_some_and(|cell| {
                self.labels
                    .iter()
                    .skip(cell.first_region)
                    .all(|label| !label.repeats || label.closed)
            })
    }

    pub(in super::super) fn closed_vacant_items(&self, array: usize) -> bool {
        let source = self.effects.origin(array);
        self.vacant_item_table(array)
            && self
                .effects
                .item_cells
                .get(&source)
                .is_none_or(|cell| cell.prepared && cell.collecting.is_none())
    }

    pub(in super::super) fn prepare_item_read(
        &mut self,
        array: usize,
        top: &rows::AnyPosition,
        site: &Node,
    ) -> Check<()> {
        // An empty initial table still needs a decoding layout, e.g.
        // for an index or traversal emitted before the first write.
        let empty = self.vacant_item_table(array);
        let lifetime = self
            .effects
            .item_cells
            .get_mut(&array)
            .ok_or_else(|| mismatch(site))?;
        lifetime.read = true;
        lifetime.loop_read = (lifetime.first_region..self.labels.len())
            .find(|&id| self.labels[id].repeats && !self.labels[id].closed);
        if let Some(plan) = &lifetime.projected {
            let loop_read = lifetime.loop_read;
            let mut children = plan.children.to_vec();
            while let Some(child) = children.pop() {
                let inner = self.effects.item_cells.get_mut(&child).unwrap();
                inner.loop_read = loop_read;
                if let Some(next) = &inner.projected {
                    children.extend_from_slice(&next.children);
                }
            }
        } else if !lifetime.prepared
            && (empty
                || lifetime.loop_read.is_some()
                || !self.effects.active.is_empty()
                || !self.effects.tails.is_empty())
        {
            if top.whole_item() {
                self.prepare_loop_items(array, site, false)?;
            } else {
                self.prepare_projected(array, top, site)?;
            }
        }
        Ok(())
    }

    pub(in super::super) fn snapshot_item_slot(
        &mut self,
        array: usize,
        top: &rows::AnyPosition,
        site: &Node,
    ) -> Check<usize> {
        self.prepare_item_read(array, top, site)?;
        let to = self.copy_closure(array, site)?;
        self.steps.push(Step::Set { to, from: array });
        Ok(to)
    }

    pub(in super::super) fn snapshot_boxed_list(
        &mut self,
        parts: &[Segment],
        site: &Node,
    ) -> Check<Data> {
        let (array, size, top) = location(parts, site)?;
        let to = self.snapshot_item_slot(array, top, site)?;
        let end = self.transfer_cell(Expr::Read(size + 1));
        self.steps.push(Step::Set {
            to: end,
            from: size,
        });
        Ok(list(to, end, top.clone()))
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
        let (array, end, top) = location(parts, site)?;
        if let Some(key) = index {
            let zero = Expr::Literal(Value::Num(0.into()));
            let lo = self.slot(zero.clone());
            let key = self.slot(key);
            let offset = self.element(ListOp::CheckedOffset { lo, hi: end, key }, zero);
            let index = self.slot(offset);
            self.store_item((array, top), array, Some(index), value, site)?;
        } else {
            let (from, size) = self.box_items(&value, top, Packing::Replacement(array), site)?;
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
        value: Data,
        site: &Node,
    ) -> Check<()> {
        let from = self.stored_item(target, top, value, site)?;
        self.emit_control(Control::Closing(Closing::StoreItem { array, index, from }));
        Ok(())
    }

    fn stored_item(
        &mut self,
        target: usize,
        top: &rows::AnyPosition,
        mut value: Data,
        site: &Node,
    ) -> Check<usize> {
        if let rows::AnyPosition::ProductFields {
            layout: rows::ProductLayout::Solved(center),
            ..
        } = top
        {
            center.check_write(&mut value, site)?;
        }
        let value = self.freeze_item(value, top, site)?;
        self.item_source(target, value, site)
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
        let origin = self.effects.origin(from);
        if let Some(dest) = &self.effects.item_cells[&target].collecting
            && let Some(arms) = self.effects.closures.get(&origin)
        {
            // An initial constructor may still be a captured value,
            // with no recipe tag yet. Its table can acquire writers
            // later in the same loop.
            if let Some(src) = self
                .effects
                .item_cells
                .get(&origin)
                .and_then(|c| c.collecting.as_ref())
            {
                src.copy_to(dest);
            }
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
