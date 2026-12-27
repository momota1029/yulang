//! Storage for an empty cell whose consumer has no open type scheme.
//! An isolated lowering can see the shape of the actual first write.
//! Only that shape can cross into ordinary checking, never a register,
//! a type judgement, a diagnostic or a step from the isolated driver.
use super::*;
use std::{
    cell::{OnceCell, RefCell},
    collections::VecDeque,
};

// One declaration can be specialized repeatedly, including at unrelated
// types. A scalar write also occupies its position in the sequence.
type Slot = Rc<OnceCell<lists::RowShape>>;
pub(in super::super) type Layouts = rustc_hash::FxHashMap<Node, VecDeque<Slot>>;

#[derive(Clone, Copy)]
pub(in super::super) enum Planning<'a> {
    Collect(&'a RefCell<Layouts>),
    Apply(&'a dyn Fn(&Node) -> Option<lists::RowShape>),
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
    ) -> impl Fn(&Node) -> Option<lists::RowShape> + 'a {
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
                match link {
                    Some(scope) => scope.without_test_reads(check),
                    None => check(),
                }
                .ok()?;
                Some(found)
            });
            table
                .as_ref()?
                .borrow_mut()
                .get_mut(site)?
                .pop_front()?
                .get()
                .cloned()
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
            .push_back(layout.clone());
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
    pub(super) fn cell_columns(
        &self,
        env: &Env,
        site: &Node,
        value: &Data,
        annotation: Option<&Node>,
    ) -> (Option<lists::RowShape>, Option<Box<Pending>>) {
        if !self.has_empty_column(value) || annotation.is_some() {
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
            return ((shape != lists::RowShape::Leaf).then_some(shape), None);
        }
        // The input file (including linked user modules) has a stable
        // site across checks. Never relayout an annotated location.
        if !matches!(value, Data::Sequence(_))
            || self.link.and_then(|l| l.source_of(site)).is_none()
        {
            return (None, None);
        }
        match self.cell_planning {
            Some(Planning::Apply(demand)) => (demand(site), None),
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
