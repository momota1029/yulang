// A book owns the original Weak handles. A subscription owns the index
// that pins the current Slots. Neither kind of pointer is dereferenced.
use super::*;
use progress::{Progress, Verdict};
use std::rc::Weak as Observer;

thread_local! {
    static MODE: Mode = {
        let name = std::env::var("YU_SIGNAL").unwrap_or_default();
        Mode {
            notify: matches!(name.as_str(), "notify" | "both" | "shadow"),
            memo: matches!(name.as_str(), "memo" | "both" | "shadow"),
            shadow: name == "shadow",
        }
    };
    static LIST: RefCell<Vec<Observer<Pass>>> = const { RefCell::new(Vec::new()) };
}

#[derive(Clone, Copy)]
pub(super) struct Mode {
    notify: bool,
    pub(super) memo: bool,
    pub(super) shadow: bool,
}
pub(super) fn mode() -> Mode {
    MODE.with(|v| *v)
}

struct Edge {
    record: usize,
    ordinal: usize,
    expected: *const Scheme,
}

#[derive(Default)]
pub(super) struct Plan {
    bases: Vec<usize>,
    initial: Vec<Progress>,
    readers: Map<Node, Vec<Edge>>,
}

impl Plan {
    fn make(book: &Book) -> Self {
        let mut plan = Self::default();
        for step in &book.steps {
            plan.bases.push(plan.initial.len());
            for (_, answer) in step.answers.items() {
                let record = plan.initial.len();
                plan.initial.push(Progress::new(answer.seen.reads.len()));
                if !answer.eligible {
                    continue;
                }
                for (ordinal, r) in answer.seen.reads.iter().enumerate() {
                    if let (Some(body), Some(old)) = (&r.body, &r.old) {
                        plan.readers.entry(body.clone()).or_default().push(Edge {
                            record,
                            ordinal,
                            expected: old.as_ptr(),
                        });
                    }
                }
            }
        }
        if trace() {
            let edges = plan.readers.values().map(Vec::len).sum::<usize>();
            eprintln!("plan {} {} {edges}", plan.initial.len(), plan.readers.len());
        }
        plan
    }
}

pub(super) struct Pass {
    index: Rc<Index>,
    book: Rc<Book>,
    states: Vec<Cell<Progress>>,
    pending: Map<*const Slot, Vec<Node>>,
}

impl Pass {
    fn bind(index: Rc<Index>, book: Rc<Book>) -> Self {
        let plan = book.plan.get_or_init(|| Plan::make(&book));
        let mut pass = Self {
            index,
            book: book.clone(),
            states: plan.initial.iter().copied().map(Cell::new).collect(),
            pending: Map::default(),
        };
        let mut seeded = 0;
        for (node, readers) in &plan.readers {
            let Some(f) = pass.index.declarations.get(node) else {
                continue;
            };
            let slot = &f.inferred;
            if let Some(s) = slot.0.get() {
                pass.observe(readers, s, false);
                seeded += readers.len();
            } else {
                pass.pending
                    .entry(std::ptr::from_ref(slot))
                    .or_default()
                    .push(node.clone());
            }
        }
        if trace() {
            eprintln!(
                "bound {} {} {seeded}",
                plan.readers.len(),
                pass.pending.len()
            );
        }
        pass
    }

    fn observe(&self, readers: &[Edge], value: &Arc<Scheme>, written: bool) {
        for edge in readers {
            let state = &self.states[edge.record];
            let mut status = state.get();
            status.observe(
                edge.ordinal,
                std::ptr::eq(edge.expected, Arc::as_ptr(value)),
                written,
            );
            state.set(status);
        }
    }

    pub(super) fn predict(&self, step: usize, next: usize) -> Verdict {
        self.states[self.book.plan.get().unwrap().bases[step] + next]
            .get()
            .verdict()
    }
}

// Keep the subscription active between cuts as well. Slot::set can run
// inside FRAME.with_borrow_mut, so the notifier must not borrow FRAME.
pub(super) fn published(slot: &Slot, value: &Arc<Scheme>) {
    LIST.with_borrow(|list| {
        for weak in list {
            if let Some(pass) = weak.upgrade() {
                let Some(nodes) = pass.pending.get(&std::ptr::from_ref(slot)) else {
                    if trace() {
                        eprintln!("unwatched");
                    }
                    continue;
                };
                for node in nodes {
                    let edges = &pass.book.plan.get().unwrap().readers[node];
                    pass.observe(edges, value, true);
                    if trace() {
                        eprintln!("sent {}", edges.len());
                    }
                }
            }
        }
    });
}

pub(super) struct Subscription(Rc<Pass>);

impl Subscription {
    pub(super) fn open(
        current: &mut Option<Self>,
        index: &Rc<Index>,
        book: Option<&Rc<Book>>,
    ) -> Option<Rc<Pass>> {
        let Some(book) = book.filter(|_| mode().notify) else {
            *current = None;
            return None;
        };
        if current
            .as_ref()
            .is_some_and(|s| !Rc::ptr_eq(&s.0.index, index) || !Rc::ptr_eq(&s.0.book, book))
        {
            *current = None;
        }
        let sub = current.get_or_insert_with(|| {
            let pass = Rc::new(Pass::bind(index.clone(), book.clone()));
            LIST.with_borrow_mut(|list| list.push(Rc::downgrade(&pass)));
            Self(pass)
        });
        Some(sub.0.clone())
    }
}

impl Drop for Subscription {
    fn drop(&mut self) {
        let _ = LIST.try_with(|list| {
            list.borrow_mut()
                .retain(|w| w.as_ptr() != Rc::as_ptr(&self.0));
        });
    }
}
