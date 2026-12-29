//! Cells whose layout must be known before a later write. An isolated
//! lowering can see the first write of an empty cell and the packet
//! shapes of a list any read on a back edge. Only shapes can cross
//! into ordinary checking, never a register, a type judgement, a
//! diagnostic or a step from the isolated driver.
use super::*;
use std::{
    cell::{OnceCell, RefCell},
    collections::VecDeque,
};

// One declaration can be specialized repeatedly, including at unrelated
// types. A scalar write also occupies its position in the sequence.
type Slot = Rc<OnceCell<lists::RowShape>>;
pub(in super::super) type Layouts = rustc_hash::FxHashMap<Node, VecDeque<Layout>>;

// A copy can run before the source's first write, then run again on
// the back edge. Each new shape must reach all such destinations once.
// Edges are weak because copying in both directions is valid.
#[derive(Clone, Default)]
pub(in super::super) struct ItemShapes(Rc<RefCell<ShapeFlow>>);

#[derive(Default)]
struct ShapeFlow {
    shapes: Vec<ItemShape>,
    copies: Vec<std::rc::Weak<RefCell<ShapeFlow>>>,
}

impl ItemShapes {
    pub(in super::super) fn learn(&self, shape: ItemShape) {
        let mut work = vec![self.0.clone()];
        while let Some(cell) = work.pop() {
            let mut flow = cell.borrow_mut();
            if !flow.shapes.contains(&shape) {
                flow.shapes.push(shape.clone());
                work.extend(flow.copies.iter().filter_map(std::rc::Weak::upgrade));
            }
        }
    }

    pub(in super::super) fn copy_to(&self, target: &Self) {
        if Rc::ptr_eq(&self.0, &target.0) {
            return;
        }
        let to = Rc::downgrade(&target.0);
        let known = {
            let mut flow = self.0.borrow_mut();
            if flow.copies.iter().any(|dest| dest.ptr_eq(&to)) {
                return;
            }
            flow.copies.push(to);
            flow.shapes.clone()
        };
        for shape in known {
            target.learn(shape);
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(in super::super) enum ItemShape {
    Row(lists::RowShape),
    // Children have the same finite set of tags as the enclosing cell.
    // Each child is a frozen packet, never a reference to the live cell.
    Children(ChildLayout),
}

#[derive(Clone, PartialEq, Eq)]
pub(in super::super) enum ChildLayout {
    Just,
    List,
    Tuple(usize),
    Record(Rc<[String]>),
}

pub(in super::super) enum Layout {
    Columns(Slot),
    Items(ItemShapes),
}

#[derive(Clone, Copy)]
pub(in super::super) enum Planning<'a> {
    Collect(&'a RefCell<Layouts>),
    Apply(&'a dyn Fn(&Node) -> Option<Layout>),
}

impl Prelude {
    // The nested check has neither a VM image nor access to the caller's
    // incremental state. The collecting driver cannot start a new query.
    // Successful hints are local to these immutable source trees.
    pub(in super::super) fn cell_layout_query<'a>(
        &'a self,
        surface: &'a super::super::super::surface::Surface,
        link: &'a Option<super::super::super::modules::Link>,
        entry: &'a Entry<'a>,
        test: bool,
    ) -> impl Fn(&Node) -> Option<Layout> + 'a {
        let layouts = OnceCell::new();
        move |site| {
            let table = layouts.get_or_init(|| {
                let found = RefCell::new(Layouts::default());
                let check = || {
                    self.compile_body(
                        surface.clone(),
                        link,
                        entry,
                        test,
                        Some(Inspection::CellLayouts(&found)),
                        None,
                        None,
                    )
                };
                let result = match link {
                    Some(scope) => scope.without_test_reads(check),
                    None => check(),
                };
                // A later error must not hide a valid earlier loop behind
                // a missing packet. Each recorded shape is rechecked at the
                // actual write. An empty column needs a complete query.
                if result.is_err() {
                    found.borrow_mut().retain(|_, queue| {
                        queue.retain(|layout| matches!(layout, Layout::Items(_)));
                        !queue.is_empty()
                    });
                }
                found
            });
            table.borrow_mut().get_mut(site)?.pop_front()
        }
    }
}

pub(super) struct Pending {
    layout: Slot,
    empty: Data,
    written: OnceCell<Data>,
}

impl Pending {
    fn new(layouts: &RefCell<Layouts>, site: &Node, empty: &Data) -> Box<Self> {
        let layout = Slot::default();
        layouts
            .borrow_mut()
            .entry(site.clone())
            .or_default()
            .push_back(Layout::Columns(layout.clone()));
        Box::new(Self {
            layout,
            empty: empty.clone(),
            written: OnceCell::new(),
        })
    }

    pub(super) fn slots(&self) -> Option<&Data> {
        self.written.get()
    }
}

impl Driver<'_> {
    pub(in super::super) fn loop_item_shapes(
        &self,
        site: &Node,
    ) -> (Vec<ItemShape>, Option<ItemShapes>) {
        match self.cell_planning {
            Some(Planning::Collect(layouts)) => {
                let shapes = ItemShapes::default();
                layouts
                    .borrow_mut()
                    .entry(site.clone())
                    .or_default()
                    .push_back(Layout::Items(shapes.clone()));
                (Vec::new(), Some(shapes))
            }
            Some(Planning::Apply(demand)) => match demand(site) {
                Some(Layout::Items(shapes)) => (shapes.0.take().shapes, None),
                _ => Default::default(),
            },
            None => Default::default(),
        }
    }

    pub(super) fn cell_columns(
        &self,
        env: &Env,
        site: &Node,
        value: &Data,
        annotation: Option<&Node>,
    ) -> (Option<lists::RowShape>, Option<Box<Pending>>) {
        if annotation.is_some() {
            return (None, None);
        }
        let empty = self.has_empty_column(value);
        if !empty && !matches!(value, Data::Columns(_)) {
            return (None, None);
        }
        if let Some(shape) = self.decisions.column_plans.get(site).and_then(|plan| {
            plan.captured_item(&|name| {
                let v = env.get(name)?;
                if self.has_empty_column(v) {
                    return None;
                }
                lists::row_shape(self, v, site)
            })
        }) {
            // A later write can introduce a new key even when the
            // initializer is nonempty. Resolve its columns separately
            // on each call, just as with empty captures.
            let needed = if empty {
                shape != lists::RowShape::Leaf
            } else {
                lists::has_optional_field(&shape)
            };
            return (needed.then_some(shape), None);
        }
        // The input file (including linked user modules) has a stable
        // site across checks. Never relayout an annotated location.
        if !empty
            || !matches!(value, Data::Sequence(_))
            || self.link.and_then(|l| l.source_of(site)).is_none()
        {
            return (None, None);
        }
        match self.cell_planning {
            Some(Planning::Apply(demand)) => match demand(site) {
                Some(Layout::Columns(slot)) => (slot.get().cloned(), None),
                _ => (None, None),
            },
            Some(Planning::Collect(layouts)) => (None, Some(Pending::new(layouts, site, value))),
            None => (None, None),
        }
    }

    pub(super) fn read_location(&mut self, loc: &Location, site: &Node) -> Check<Data> {
        let slots = loc.get(site)?;
        if let Some(pending) = &loc.pending
            && pending.slots().is_none()
        {
            return Ok(pending.empty.clone());
        }
        if let Some(center) = &loc.projection {
            return self.copy_cell_value(slots, center, CopyCell::Read, site);
        }
        if let Data::Segments(parts) = slots {
            return self.snapshot_boxed_list(parts, site);
        }
        self.cell_snapshot(slots, site)
    }

    pub(super) fn first_write(
        &mut self,
        loc: &Location,
        rhs: &Data,
        whole: bool,
        site: &Node,
    ) -> Check<()> {
        let Some(pending) = &loc.pending else {
            return Ok(());
        };
        if pending.slots().is_some()
            || (whole && matches!(rhs, Data::Sequence(i) if self.general_empty(*i)))
        {
            return Ok(());
        }
        let slots = if whole && let Data::Columns(cols) = rhs {
            let blank = self.empty_columns(cols.shape.clone());
            let slots = self.snapshot(&blank, site)?;
            let _ = pending.layout.set(cols.shape.clone());
            slots
        } else {
            loc.slots.clone()
        };
        let _ = pending.written.set(slots);
        Ok(())
    }
}
