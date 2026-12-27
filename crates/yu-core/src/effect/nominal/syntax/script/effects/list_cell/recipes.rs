//! §3c.6, §4b.1. Loop reads need the layout of every later write
//! before they can dispatch. The isolated pass collects finite product
//! and list shapes. The executable pass allocates fresh slots for those
//! shapes and checks each transfer against its actual source.
use super::*;
use lists::RowShape;
use references::ItemShape;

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
        shape: ItemShape,
        site: &Node,
    ) -> Check<escape::Alternative> {
        let slots = match &shape {
            ItemShape::Row(row) => self.item_slots(row).ok_or_else(|| unsupported(site))?,
            ItemShape::Items => {
                // Every descendant is a packet of this cell. Only the
                // frozen handle and its length need new capture slots.
                let child = self.opaque(Kind::Closure);
                self.effects.origins.insert(child, array);
                let end = self.transfer_cell(Expr::Literal(Value::Num(0.into())));
                list(child, end)
            }
        };
        let mut body = slots.clone();
        let layout = Self::capture_layout(&mut body, site)?;
        let tag = self.steps.len();
        self.emit_control(Control::Closing(Closing::Recipe { layout }));
        self.effects.item_owners.insert(tag, array);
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

    fn loop_recipe(&mut self, array: usize, shape: ItemShape, site: &Node) -> Check<(usize, Data)> {
        let cell = &self.effects.item_cells[&array];
        if let Some(r) = cell.recipes.iter().find(|r| r.shape == shape) {
            return Ok((r.tag, r.slots.clone()));
        }
        // Only the isolated pass can extend a table. All subsequent
        // writes of this shape, including nested ones, reuse the tag.
        let plan = cell.collecting.clone().ok_or_else(|| unsupported(site))?;
        let alt = self.item_recipe(array, shape.clone(), site)?;
        plan.borrow_mut().push(shape);
        let mut cases = self.effects.closures[&array].to_vec();
        cases.push(alt);
        self.effects.closures.insert(array, cases.into());
        let recipe = self.effects.item_cells[&array].recipes.last().unwrap();
        Ok((recipe.tag, recipe.slots.clone()))
    }

    pub(super) fn make_loop_item(
        &mut self,
        array: usize,
        value: &Data,
        site: &Node,
    ) -> Check<Option<usize>> {
        if !self.frozen_item_table(array) {
            return Ok(None);
        }
        if let Some(row) = lists::row_shape(self, value, site) {
            let (tag, slots) = self.loop_recipe(array, ItemShape::Row(row), site)?;
            self.write_packet(&slots, value.clone(), site)?;
            let to = self.opaque(Kind::Closure);
            self.emit_control(Control::Closing(Closing::Make { tag, to }));
            return Ok(Some(to));
        }
        if !matches!(value, Data::List(xs) if xs.owner().is_none())
            && !matches!(value, Data::Segments(_))
        {
            return Ok(None);
        }
        // An entire compatible snapshot already has the right encoding.
        // Slices and mixtures are rebuilt in a fresh array before Make.
        let (children, size) = if let Data::Segments(parts) = value
            && let Ok((from, end)) = location(parts, site)
            && self.effects.accepts_callback(array, from)
        {
            (from, end)
        } else {
            self.box_items(value, Some(array), site)?
        };
        let to = self.opaque(Kind::Closure);
        self.pack_items(array, children, size, to, site)?;
        Ok(Some(to))
    }

    pub(super) fn pack_items(
        &mut self,
        array: usize,
        children: usize,
        size: usize,
        to: usize,
        site: &Node,
    ) -> Check<()> {
        let (tag, slots) = self.loop_recipe(array, ItemShape::Items, site)?;
        let Data::Segments(parts) = slots else {
            return Err(mismatch(site));
        };
        let (child, end) = location(&parts, site)?;
        self.steps.push(Step::Set {
            to: child,
            from: children,
        });
        self.steps.push(Step::Set {
            to: end,
            from: size,
        });
        self.emit_control(Control::Closing(Closing::Make { tag, to }));
        Ok(())
    }
}
