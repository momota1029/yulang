//! §3c.6, §4b.1. Loop reads need the layout of every later write
//! before they can dispatch. The isolated pass collects finite product
//! and list shapes. The executable pass allocates fresh slots for those
//! shapes and checks each transfer against its actual source.
use super::*;
use lists::RowShape;
use references::{ItemShape, ItemShapes};

pub(super) struct Recipe {
    tag: usize,
    shape: ItemShape,
    slots: Data,
}

fn scalar(value: &Data) -> bool {
    matches!(value, Data::Scalar(..) | Data::Inferred(..))
}

impl Driver<'_> {
    // A loop can revisit an Open emitted before its writes. Declare
    // the packet tags up front. All registers and the actual write
    // checks belong to this driver, including on repeated instantiations.
    pub(super) fn prepare_loop_items(&mut self, array: usize, site: &Node) -> Check<()> {
        let (mut shapes, collecting) = self.loop_item_shapes(site);
        self.effects.item_cells.get_mut(&array).unwrap().collecting = collecting;
        let root = self.effects.origin(array);
        let mut cases = self.effects.closures[&root].to_vec();
        shapes.push(ItemShape::Row(RowShape::Leaf));
        for alt in &cases {
            if let Data::Tuple(xs) = &alt.body
                && xs.iter().all(scalar)
                && let Some(shape) = lists::row_shape(self, &alt.body, site)
            {
                shapes.push(ItemShape::Row(shape));
            }
        }
        for shape in shapes {
            if !self.effects.item_cells[&array].recipes.iter().any(
                |r| matches!((&r.shape, &shape), (ItemShape::Row(x), ItemShape::Row(y)) if x == y),
            ) {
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
        shape: ItemShape,
        site: &Node,
    ) -> Check<escape::Alternative> {
        let slots = match &shape {
            ItemShape::Row(row) => self.item_slots(row).ok_or_else(|| unsupported(site))?,
            ItemShape::Items(children) => {
                // A nested list is stored by value. Its length and its
                // element table travel together in the outer packet.
                let child = self.opaque(Kind::Closure);
                let end = self.transfer_cell(Expr::Literal(Value::Num(0.into())));
                let collecting = self.effects.item_cells[&array].collecting.is_some();
                self.effects.item_cells.insert(
                    child,
                    Lifetime {
                        first_region: self.labels.len(),
                        loop_read: None,
                        read: false,
                        nested: true,
                        collecting: collecting.then(|| children.clone()),
                        recipes: Vec::new(),
                    },
                );
                let mut cases = Vec::new();
                for shape in children.take() {
                    cases.push(self.item_recipe(child, shape, site)?);
                }
                if !collecting && cases.is_empty() {
                    // Even a statically empty list has an unreachable
                    // item projection behind its length guard.
                    cases.push(self.item_recipe(child, ItemShape::Row(RowShape::Leaf), site)?);
                }
                self.effects.closures.insert(child, cases.into());
                list(child, end)
            }
        };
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

    pub(super) fn make_loop_item(
        &mut self,
        array: usize,
        value: &Data,
        site: &Node,
    ) -> Check<Option<usize>> {
        let cell = &self.effects.item_cells[&array];
        if !self.frozen_item_table(array) {
            return Ok(None);
        }
        let row = lists::row_shape(self, value, site);
        if row.is_none()
            && !matches!(value, Data::List(xs) if xs.owner().is_none())
            && !matches!(value, Data::Segments(_))
        {
            return Ok(None);
        }
        let mut learned = None;
        let recipe = if let Some(r) = cell.recipes.iter().find(|r| match (&r.shape, &row) {
            (ItemShape::Row(x), Some(y)) => x == y,
            (ItemShape::Items(_), None) => true,
            _ => false,
        }) {
            r
        } else if let Some(plan) = cell.collecting.clone() {
            // This pass is never executed. Learn one additional shape
            // and carry it to later reads in the isolated lowering.
            let shape = row.map_or_else(|| ItemShape::Items(ItemShapes::default()), ItemShape::Row);
            let alt = self.item_recipe(array, shape.clone(), site)?;
            learned = Some((plan, shape, alt));
            self.effects.item_cells[&array].recipes.last().unwrap()
        } else {
            return Ok(None);
        };
        let tag = recipe.tag;
        let slots = recipe.slots.clone();
        if let Data::Segments(parts) = slots {
            // A self-embedding store would need a recursive packet
            // table. Do not chase the same layout while building it.
            if let Data::Segments(source) = value
                && source.iter().any(
                    |part| matches!(part.source, Run::Items(i) if self.effects.origin(i) == array),
                )
            {
                return Err(unsupported(site));
            }
            self.write_boxed_list(&parts, None, value.clone(), site)?;
        } else {
            self.write_packet(&slots, value.clone(), site)?;
        }
        // A failed or recursive write cannot publish an incomplete
        // child table to a valid prefix of the program.
        if let Some((plan, shape, alt)) = learned {
            plan.borrow_mut().push(shape);
            let root = self.effects.origin(array);
            let mut cases = self.effects.closures[&root].to_vec();
            cases.push(alt);
            self.effects.closures.insert(root, cases.into());
        }
        let to = self.opaque(Kind::Closure);
        self.emit_control(Control::Closing(Closing::Make { tag, to }));
        Ok(Some(to))
    }
}
