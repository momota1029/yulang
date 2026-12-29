//! §3c.6, §4b.1. Loop reads need the layout of every later write
//! before they can dispatch. The isolated pass collects finite product
//! and list shapes. The executable pass allocates fresh slots for those
//! shapes and checks each transfer against its actual source.
use super::*;
use crate::recursive::branch::handlers::Source;
use lists::RowShape;
use references::ItemShape;

mod tagged;

pub(super) enum ProductSource<'a> {
    Fields(&'a [usize]),
    Array(usize),
}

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
    pub(super) fn prepare_loop_items(
        &mut self,
        array: usize,
        site: &Node,
        nested_list: bool,
    ) -> Check<()> {
        let (mut shapes, collecting) = self.loop_item_shapes(site);
        let lifetime = self.effects.item_cells.get_mut(&array).unwrap();
        lifetime.prepared = true;
        let placeholder = !nested_list || collecting.is_some();
        lifetime.collecting = collecting;
        let root = self.effects.origin(array);
        let mut cases = self.effects.closures[&root].to_vec();
        // A read can precede all writes in the isolated pass. Once a
        // table is known, a scalar alternative needs a real producer.
        // A projected list can be empty on every iteration. Its
        // parent already supplies the layout. A speculative scalar
        // used in the isolated pass is not a tag in the final table.
        if (shapes.is_empty() && cases.is_empty() && placeholder)
            || cases.iter().any(|alt| scalar(&alt.body))
        {
            shapes.push(ItemShape::Row(RowShape::Leaf));
        }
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
        let mut child = || {
            let slot = self.opaque(Kind::Closure);
            self.effects.origins.insert(slot, array);
            slot
        };
        let slots = match &shape {
            ItemShape::Row(row) => self.item_slots(row, site)?,
            ItemShape::Tree(path, owner) => self.tree_slots(path, *owner, site)?,
            ItemShape::Tagged(path, payload) => self.tagged_slots(path, payload.as_ref(), site)?,
            ItemShape::Children(ChildLayout::Just) => {
                let payload = Data::Choice(child());
                let [just, _] = self.lib.option_tags().ok_or_else(|| mismatch(site))?;
                Tag::Enum(just).build(payload)
            }
            ItemShape::Children(ChildLayout::List) => {
                let array = child();
                let end = self.transfer_cell(Expr::Literal(Value::Num(0.into())));
                list(array, end, rows::AnyPosition::Item)
            }
            // Allocate distinct slots even when the same value occurs
            // twice. Index must see exactly one packet per position.
            ItemShape::Children(ChildLayout::Tuple(n)) => {
                Data::Tuple((0..*n).map(|_| Data::Choice(child())).collect())
            }
            ItemShape::Children(ChildLayout::Record(keys)) => Data::Record(
                None,
                Rc::new(
                    keys.iter()
                        .map(|k| (k.clone(), Data::Choice(child())))
                        .collect(),
                ),
            ),
        };
        let mut body = slots.clone();
        let layout = Self::capture_layout(&mut body, site)?;
        let tag = self.steps.len();
        self.emit_control(Control::Closing(Closing::Recipe { layout }));
        let recipes = &mut self.effects.item_cells.get_mut(&array).unwrap().recipes;
        self.effects.item_owners.insert(tag, (array, recipes.len()));
        recipes.push(Recipe { tag, shape, slots });
        Ok(escape::Alternative {
            tag,
            other: Vec::new(),
            body,
        })
    }

    pub(super) fn item_children(&self, tag: usize) -> Option<&ChildLayout> {
        let &(array, index) = self.effects.item_owners.get(&tag)?;
        match &self.effects.item_cells[&array].recipes[index].shape {
            ItemShape::Children(children) => Some(children),
            ItemShape::Row(_) | ItemShape::Tagged(..) | ItemShape::Tree(..) => None,
        }
    }

    // NestedColumns.optional_packet_update. A loop packet owns a
    // presence bit independently of the registers for its payload.
    pub(super) fn optional_item_slot(&mut self, payload: Data) -> Data {
        let flag = self.transfer_cell(Expr::Literal(Value::Bit(false)));
        Data::optional(Data::Scalar(Base::Bool, Expr::Read(flag + 1)), payload)
    }

    pub(in super::super::super) fn item_slots(
        &mut self,
        shape: &RowShape,
        site: &Node,
    ) -> Check<Data> {
        let blank = || lists::center(&[]);
        Ok(match shape {
            RowShape::Leaf => Data::Inferred(Expr::Read(self.transfer_cell(blank()) + 1), None),
            RowShape::Unit => Data::unit(),
            RowShape::Tuple(fields) => Data::Tuple(
                fields
                    .iter()
                    .map(|field| self.item_slots(field, site))
                    .collect::<Check<_>>()?,
            ),
            RowShape::Record(name, fields) => Data::Record(
                name.clone(),
                Rc::new(
                    fields
                        .iter()
                        .map(|(k, field)| Ok((k.clone(), self.item_slots(field, site)?)))
                        .collect::<Check<_>>()?,
                ),
            ),
            RowShape::Opt(child) => {
                let payload = self.item_slots(child, site)?;
                self.option_slots(payload, site)?
            }
            RowShape::OptionalField(child) => {
                let payload = self.item_slots(child, site)?;
                self.optional_item_slot(payload)
            }
            RowShape::List(child) if **child == RowShape::Leaf => {
                Data::Sequence(self.list_slot(blank()))
            }
            RowShape::List(child) => Data::Columns(lists::Columns {
                shape: child.as_ref().clone(),
                slots: (0..child.width())
                    .map(|_| self.list_slot(blank()))
                    .collect(),
            }),
            RowShape::Bytes | RowShape::Path | RowShape::Char => return Err(unsupported(site)),
        })
    }

    fn loop_recipe(&mut self, array: usize, shape: ItemShape, site: &Node) -> Check<(usize, Data)> {
        let cell = &self.effects.item_cells[&array];
        if let Some(r) = cell.recipes.iter().find(|r| r.shape == shape) {
            if matches!(shape, ItemShape::Row(RowShape::Leaf))
                && let Some(plan) = &cell.collecting
            {
                plan.learn(shape);
            }
            return Ok((r.tag, r.slots.clone()));
        }
        // Only the isolated pass can extend a table. All subsequent
        // writes of this shape, including nested ones, reuse the tag.
        let plan = cell.collecting.clone().ok_or_else(|| unsupported(site))?;
        let alt = self.item_recipe(array, shape.clone(), site)?;
        plan.learn(shape);
        let mut cases = self.effects.closures[&array].to_vec();
        cases.push(alt);
        self.effects.closures.insert(array, cases.into());
        let recipe = self.effects.item_cells[&array].recipes.last().unwrap();
        Ok((recipe.tag, recipe.slots.clone()))
    }

    fn vacant_variant(&self, value: &Data) -> bool {
        let Data::Variant(i, _) = value else {
            return false;
        };
        let Some([just, nil]) = self.lib.option_tags() else {
            return false;
        };
        let Some(cases) = self.effects.closures.get(&self.effects.origin(*i)) else {
            return false;
        };
        !cases.is_empty()
            && cases.iter().all(|arm| {
                let mut v = &arm.body;
                while let Data::Symbol(Tag::Enum(k), Some(x)) = v
                    && *k == just
                {
                    v = x;
                }
                matches!(v, Data::Symbol(Tag::Enum(k), None) if *k == nil)
            })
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
        if let Some(plan) = self.effects.item_cells[&array].projected.clone() {
            return self.pack_projected(&plan, value, site).map(Some);
        }
        if let Some(item) = self.make_tree_item(array, value, site)? {
            return Ok(Some(item));
        }
        // A nullary constructor needs no scalar slot. In a tagged
        // mixture an invented payload could become a spurious arm.
        let mut leaf = value;
        while let Data::Symbol(Tag::Enum(_), payload) = leaf {
            let Some(inner) = payload else {
                return self.make_tagged_item(array, value, site);
            };
            leaf = inner;
        }
        // A nil-only choice has no evidence for a scalar payload.
        // Keep its tags without synthesizing a matching just arm.
        if !self.vacant_variant(value)
            && let Some(row) = lists::packet_shape(self, value, site)
        {
            let (tag, slots) = self.loop_recipe(array, ItemShape::Row(row), site)?;
            self.write_packet(&slots, value.clone(), site)?;
            let to = self.opaque(Kind::Closure);
            self.emit_control(Control::Closing(Closing::Make { tag, to }));
            return Ok(Some(to));
        }
        if let Data::Symbol(Tag::Enum(_), _) = value
            && let Some(from) = self.make_tagged_item(array, value, site)?
        {
            return Ok(Some(from));
        }
        // Only the live constructor can supply its payload.
        if let Data::Variant(slot, origin) = value
            && self.all_tags(value, |t| matches!(t, Tag::Enum(_)))
        {
            let to = self.opaque(Kind::Closure);
            self.dispatch_variant(*slot, origin.clone(), site, |d, arm| {
                let from = d
                    .make_loop_item(array, &arm, site)?
                    .ok_or_else(|| unsupported(site))?;
                d.steps.push(Step::Set { to, from });
                Ok(Data::unit())
            })?;
            return Ok(Some(to));
        }
        // A product containing a dynamic item has no column layout.
        // Its outer shape is still fixed. Collect all children before
        // writing shared Make slots, including nested uses of this tag.
        let product = match value {
            Data::Symbol(Tag::Enum(k), Some(arg))
                if self.lib.option_tags().is_some_and(|[just, _]| *k == just) =>
            {
                Some((ChildLayout::Just, vec![(**arg).clone()]))
            }
            Data::Tuple(xs) => Some((ChildLayout::Tuple(xs.len()), xs.to_vec())),
            Data::Record(None, fields) if !fields.is_empty() => {
                let mut keys = fields.keys().cloned().collect::<Vec<_>>();
                keys.sort_unstable();
                let values = keys.iter().map(|k| fields[k].clone()).collect();
                Some((ChildLayout::Record(keys.into()), values))
            }
            _ => None,
        };
        if let Some((shape, values)) = product {
            let sources = values
                .into_iter()
                .map(|v| self.item_source(array, v, site))
                .collect::<Check<Vec<_>>>()?;
            let to = self.opaque(Kind::Closure);
            self.pack_product_items(array, shape, ProductSource::Fields(&sources), to, site)?;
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
            && let Ok((from, end, _)) = location(parts, site)
            && self.effects.accepts_callback(array, from)
        {
            (from, end)
        } else {
            self.box_items(
                value,
                &rows::AnyPosition::Item,
                Packing::Replacement(array),
                site,
            )?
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
        let (tag, slots) = self.loop_recipe(array, ItemShape::Children(ChildLayout::List), site)?;
        let Data::Segments(parts) = slots else {
            return Err(mismatch(site));
        };
        let (child, end, _) = location(&parts, site)?;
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

    pub(super) fn pack_product_items(
        &mut self,
        array: usize,
        shape: ChildLayout,
        source: ProductSource<'_>,
        to: usize,
        site: &Node,
    ) -> Check<()> {
        let (tag, mut slots) = self.loop_recipe(array, ItemShape::Children(shape), site)?;
        // The packet's capture order is positional for tuples and
        // lexicographic for anonymous records, the same as render_record.
        let layout = Self::capture_layout(&mut slots, site)?;
        for (i, target) in layout.into_iter().enumerate() {
            let Source::Cell(to) = target else {
                return Err(mismatch(site));
            };
            match source {
                ProductSource::Fields(fields) => {
                    let from = *fields.get(i).ok_or_else(|| mismatch(site))?;
                    self.steps.push(Step::Set { to, from });
                }
                ProductSource::Array(array) => {
                    let index = self.slot(Expr::Literal(Value::Num(i.into())));
                    self.emit_control(Control::Closing(Closing::Index { array, index, to }));
                }
            }
        }
        self.emit_control(Control::Closing(Closing::Make { tag, to }));
        Ok(())
    }
}
