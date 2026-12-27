//! §3c.6, §4b.1. A mutable list of any has one invariant center, but
//! writes may replace an element by a value with a different layout.
//! Store the same tagged packets as a heterogeneous branch join. An
//! indexed read selects the packet before opening its captures.
use super::*;
use crate::recursive::branch::{
    handlers::{Closing, Source},
    lists::Op as ListOp,
};
use lists::{Run, Segment};

pub(super) struct Lifetime {
    first_region: usize,
    loop_read: Option<usize>,
    read: bool,
    recipes: Vec<Recipe>,
}

struct Recipe {
    tag: usize,
    tuple: bool,
    fields: Vec<usize>,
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
            self.prepare_loop_items(array);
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
        if let Some(from) = self.make_loop_item(target, &value) {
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
                    .make_loop_item(target, &item)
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

    // A read in a loop may run again after the write. Declare a
    // reusable packet before emitting that read, as for recursive
    // handlers. Each scalar field gets its own union of incoming slots.
    fn prepare_loop_items(&mut self, array: usize) {
        let root = self.effects.origin(array);
        let mut cases = self.effects.closures[&root].to_vec();
        let widths: std::collections::BTreeSet<_> = cases
            .iter()
            .filter_map(|alt| {
                let Data::Tuple(xs) = &alt.body else {
                    return None;
                };
                xs.iter().all(scalar).then_some(xs.len())
            })
            .collect();
        let mut recipes = Vec::new();
        for width in std::iter::once(None).chain(widths.into_iter().map(Some)) {
            let fields = (0..width.unwrap_or(1))
                .map(|_| self.transfer_cell(lists::center(&[])))
                .collect::<Vec<_>>();
            let tag = self.steps.len();
            let layout = fields.iter().copied().map(Source::Cell).collect();
            self.emit_control(Control::Closing(Closing::Recipe { layout }));
            let field = |i| Data::Inferred(Expr::Read(i + 1), None);
            let body = match width {
                Some(n) => Data::Tuple((0..n).map(field).collect()),
                None => field(0),
            };
            cases.push(escape::Alternative {
                tag,
                other: Vec::new(),
                body,
            });
            recipes.push(Recipe {
                tag,
                tuple: width.is_some(),
                fields,
            });
        }
        self.effects.item_cells.get_mut(&array).unwrap().recipes = recipes;
        self.effects.origins.remove(&array);
        self.effects.closures.insert(array, cases.into());
    }

    fn make_loop_item(&mut self, array: usize, value: &Data) -> Option<usize> {
        let (tuple, values) = match value {
            Data::Tuple(xs) if xs.iter().all(scalar) => (true, xs.as_ref()),
            v if scalar(v) => (false, std::slice::from_ref(v)),
            _ => return None,
        };
        let recipe = self
            .effects
            .item_cells
            .get(&array)?
            .recipes
            .iter()
            .find(|r| r.tuple == tuple && r.fields.len() == values.len())?;
        let tag = recipe.tag;
        for (to, value) in recipe.fields.clone().into_iter().zip(values) {
            let (Data::Scalar(_, expr) | Data::Inferred(expr, _)) = value else {
                unreachable!()
            };
            let from = self.slot(expr.clone());
            self.exit_flow(from, to);
            self.steps.push(Step::Set { to, from });
        }
        let to = self.opaque(Kind::Closure);
        self.emit_control(Control::Closing(Closing::Make { tag, to }));
        Some(to)
    }

    fn frozen_item_table(&self, array: usize) -> bool {
        let lifetime = &self.effects.item_cells[&array];
        lifetime.loop_read.is_some_and(|id| !self.labels[id].closed)
            || (lifetime.read
                && (!self.effects.tails.is_empty() || !self.effects.active.is_empty()))
    }
}
