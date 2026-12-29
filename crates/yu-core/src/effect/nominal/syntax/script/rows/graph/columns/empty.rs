//! EmptyColumns.reinstantiate. A monomorphic callback can use a layout
//! even if the generalized empty that supplies it has no such slots yet.
//! This pass is only for emitting the step with zero input rows. It
//! introduces no evidence for a nonempty value or for role selection.
use super::*;

impl Graph {
    pub(in super::super::super) fn empty_row(
        &self,
        d: &Driver<'_>,
        item: Id,
        site: &Node,
    ) -> Option<RowShape> {
        let requirements = Requirements::new(self);
        let mut layout = Layout::applied(d, site);
        layout.empty = Some(&requirements);
        let plan = layout.plan(self, item, 0)?;
        // Unconstrained leaves have no values to decode. Preserve the
        // concrete outer shape even for list _ or a partial record.
        let shape = plan.resolve(None, &|_| None, &|_| None, &mut false);
        (!matches!(shape, RowShape::Leaf) && shape.width() <= TREE_LIMIT).then_some(shape)
    }
}

pub(super) struct Requirements {
    after: representations::Successors,
    elements: PortMap<Vec<Id>>,
    positions: PortMap<Vec<(usize, Id)>>,
}

impl Requirements {
    fn new(g: &Graph) -> Self {
        let mut elements = PortMap::<Vec<_>>::default();
        let mut positions = PortMap::<Vec<_>>::default();
        for (input, selector, item) in &g.elements {
            // An abstract Fold can enumerate a zero-length sequence.
            // Only builtin integer Index admits that representation.
            if selector.as_ref().is_none_or(|s| {
                s.declaration.is_none() && g.ports[s.port].lower == Bound::scalar(Base::Int)
            }) {
                elements.entry(*input).or_default().push(*item);
            }
        }
        for p in &g.positions {
            positions
                .entry(p.input)
                .or_default()
                .push((p.index, p.result));
        }
        Self {
            after: representations::transpose(g),
            elements,
            positions,
        }
    }

    // The same projection can occur at several aliases. Follow the
    // argument toward its consumers, without visiting unrelated users
    // of a shared accumulator.
    pub(super) fn projection(
        &self,
        layout: &mut Layout<'_, '_>,
        g: &Graph,
        input: Id,
        depth: usize,
    ) -> Option<ColumnPlan> {
        let mut items = Vec::new();
        let mut fields = std::collections::BTreeMap::<usize, Vec<Id>>::new();
        visit(
            input,
            |i| &self.after[i],
            |i| {
                if let Some(ids) = self.elements.get(&i) {
                    items.extend_from_slice(ids);
                }
                if let Some(positions) = self.positions.get(&i) {
                    for &(pos, result) in positions {
                        fields.entry(pos).or_default().push(result);
                    }
                }
            },
        );
        // Charge even the gaps of a sparsely projected tuple to the
        // shared tree budget before descending into any of its parts.
        let width = if let Some(&last) = fields.keys().next_back() {
            let width = last.checked_add(1)?.max(2);
            layout.budget = layout.budget.checked_sub(width - fields.len())?;
            width
        } else {
            0
        };
        let mut choose = |mut ids: Vec<Id>| {
            ids.sort_unstable();
            ids.dedup();
            let mut shape = RowShape::Leaf;
            for id in ids {
                let plan = layout.plan(g, id, depth + 1)?;
                if !matches!(plan, ColumnPlan::Open) {
                    let row = plan.resolve(None, &|_| None, &|_| None, &mut false);
                    shape = shape.for_reads(&row)?;
                }
            }
            Some(shape)
        };
        if !items.is_empty() {
            if !fields.is_empty() {
                return None;
            }
            return Some(ColumnPlan::Fixed(RowShape::List(Rc::new(choose(items)?))));
        }
        if width == 0 {
            return Some(ColumnPlan::Open);
        }
        let mut slots = vec![RowShape::Leaf; width];
        for (i, ids) in fields {
            slots[i] = choose(ids)?;
        }
        Some(ColumnPlan::Fixed(RowShape::Tuple(slots.into())))
    }
}
