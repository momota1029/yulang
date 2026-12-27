//! §3c.6, §4b.1. A mutable list of any has one invariant center, but
//! writes may replace an element by a value with a different layout.
//! Store the same tagged packets as a heterogeneous branch join. An
//! indexed read selects the packet before opening its captures.
use super::*;
use crate::recursive::branch::{handlers::Closing, lists::Op as ListOp};
use lists::{RowShape, Run, Segment};

pub(super) struct Lifetime {
    first_region: usize,
    loop_read: Option<usize>,
    read: bool,
    recipes: Vec<Recipe>,
    collecting: Option<references::ItemShapes>,
}

struct Recipe {
    tag: usize,
    shape: RowShape,
    slots: Data,
}

fn scalar(value: &Data) -> bool {
    matches!(value, Data::Scalar(..) | Data::Inferred(..))
}

fn list(array: usize, end: usize) -> Data {
    Data::Segments(Rc::new([Segment {
        source: Run::Items(array),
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
        let store = |d: &mut Self, from| {
            d.emit_control(Control::Closing(Closing::StoreItem { array, index, from }));
        };
        if let Some(from) = self.make_loop_item(target, &value, site)? {
            store(self, from);
            return Ok(());
        }
        let Data::Choice(from) = self.choice_value(value, site)? else {
            return Err(mismatch(site));
        };
        if self.effects.accepts_callback(target, from) {
            store(self, from);
            return Ok(());
        }
        // A slice selected by a case can combine an existing packet
        // with a fresh alternative. Re-encode only the selected item.
        if self.frozen_item_table(target) {
            self.dispatch(from, site, |d, item| {
                let slot = d
                    .make_loop_item(target, &item, site)?
                    .ok_or_else(|| unsupported(site))?;
                store(d, slot);
                Ok(Data::unit())
            })?;
        } else {
            let Port::Choice(table) =
                self.join_closures(&[Port::Choice(target), Port::Choice(from)], site)?
            else {
                return Err(mismatch(site));
            };
            self.effects.origins.insert(target, table);
            store(self, from);
        }
        Ok(())
    }

    // A loop can revisit an Open emitted before its writes. Declare
    // the packet tags up front. All registers and the actual write
    // checks belong to this driver, including on repeated instantiations.
    fn prepare_loop_items(&mut self, array: usize, site: &Node) -> Check<()> {
        let (mut shapes, collecting) = self.loop_item_shapes(site);
        self.effects.item_cells.get_mut(&array).unwrap().collecting = collecting;
        let root = self.effects.origin(array);
        let mut cases = self.effects.closures[&root].to_vec();
        shapes.push(RowShape::Leaf);
        for alt in &cases {
            if let Data::Tuple(xs) = &alt.body
                && xs.iter().all(scalar)
                && let Some(shape) = lists::row_shape(self, &alt.body, site)
            {
                shapes.push(shape);
            }
        }
        for shape in shapes {
            if !self.effects.item_cells[&array]
                .recipes
                .iter()
                .any(|r| r.shape == shape)
            {
                cases.push(self.item_recipe(array, shape, site)?);
            }
        }
        self.effects.origins.remove(&array);
        self.effects.closures.insert(array, cases.into());
        Ok(())
    }

    fn item_recipe(
        &mut self,
        array: usize,
        shape: RowShape,
        site: &Node,
    ) -> Check<escape::Alternative> {
        let slots = self.item_slots(&shape).ok_or_else(|| unsupported(site))?;
        let mut body = slots.clone();
        let layout = Self::capture_layout(&mut body, site)?;
        let tag = self.steps.len();
        self.emit_control(Control::Closing(Closing::Recipe { layout }));
        self.effects
            .item_cells
            .get_mut(&array)
            .unwrap()
            .recipes
            .push(Recipe { tag, shape, slots });
        Ok(escape::Alternative {
            tag,
            other: Vec::new(),
            body,
        })
    }

    fn item_slots(&mut self, shape: &RowShape) -> Option<Data> {
        let blank = || lists::center(&[]);
        Some(match shape {
            RowShape::Leaf => Data::Inferred(Expr::Read(self.transfer_cell(blank()) + 1), None),
            RowShape::Unit => Data::unit(),
            RowShape::Tuple(fields) => Data::Tuple(
                fields
                    .iter()
                    .map(|field| self.item_slots(field))
                    .collect::<Option<_>>()?,
            ),
            RowShape::Record(name, fields) => Data::Record(
                name.clone(),
                Rc::new(
                    fields
                        .iter()
                        .map(|(k, field)| Some((k.clone(), self.item_slots(field)?)))
                        .collect::<Option<_>>()?,
                ),
            ),
            RowShape::List(child) if **child == RowShape::Leaf => {
                Data::Sequence(self.list_slot(blank()))
            }
            RowShape::List(child) => Data::Columns(lists::Columns {
                shape: child.as_ref().clone(),
                slots: (0..child.width())
                    .map(|_| self.list_slot(blank()))
                    .collect(),
            }),
            _ => return None,
        })
    }

    fn make_loop_item(&mut self, array: usize, value: &Data, site: &Node) -> Check<Option<usize>> {
        let cell = &self.effects.item_cells[&array];
        if cell.recipes.is_empty() || !self.frozen_item_table(array) {
            return Ok(None);
        }
        let Some(shape) = lists::row_shape(self, value, site) else {
            return Ok(None);
        };
        let recipe = if let Some(r) = cell.recipes.iter().find(|r| r.shape == shape) {
            r
        } else if let Some(plan) = cell.collecting.clone() {
            // This pass is never executed. Learn one additional shape
            // and carry it to later reads in the isolated lowering.
            plan.borrow_mut().push(shape.clone());
            let alt = self.item_recipe(array, shape, site)?;
            let root = self.effects.origin(array);
            let mut cases = self.effects.closures[&root].to_vec();
            cases.push(alt);
            self.effects.closures.insert(root, cases.into());
            self.effects.item_cells[&array].recipes.last().unwrap()
        } else {
            return Ok(None);
        };
        let tag = recipe.tag;
        self.write_packet(&recipe.slots.clone(), value.clone(), site)?;
        let to = self.opaque(Kind::Closure);
        self.emit_control(Control::Closing(Closing::Make { tag, to }));
        Ok(Some(to))
    }

    fn frozen_item_table(&self, array: usize) -> bool {
        let lifetime = &self.effects.item_cells[&array];
        lifetime.loop_read.is_some_and(|id| !self.labels[id].closed)
            || (lifetime.read
                && (!self.effects.tails.is_empty() || !self.effects.active.is_empty()))
    }
}
