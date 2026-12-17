//! Persistent environments, products and saved stack windows form a DAG.
//! Releasing a final reference to a deep graph must not recurse down it.
//! All nodes from a runtime share this drain. A nested drop enqueues the
//! last reference for the outermost drop, without cloning the payload.
use std::{
    cell::{Cell, RefCell},
    ops::Deref,
    rc::Rc,
};

#[derive(Clone, Default)]
pub(super) struct Heap<'p>(Rc<Drain<'p>>);

#[derive(Default)]
struct Drain<'p> {
    active: Cell<bool>,
    next: RefCell<Vec<Rc<dyn Pending + 'p>>>,
}

// Type erasure is restricted to the queue of unreachable allocations.
trait Pending {}
impl<T> Pending for T {}

struct CellData<'p, T> {
    owner: Heap<'p>,
    value: T,
}

pub(super) struct Shared<'p, T: 'p> {
    ptr: Option<Rc<CellData<'p, T>>>,
}

impl<'p> Heap<'p> {
    pub(super) fn share<T: 'p>(&self, value: T) -> Shared<'p, T> {
        Shared {
            ptr: Some(Rc::new(CellData {
                owner: self.clone(),
                value,
            })),
        }
    }
}

impl<T> Clone for Shared<'_, T> {
    fn clone(&self) -> Self {
        Self {
            ptr: self.ptr.clone(),
        }
    }
}

impl<T> Deref for Shared<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.ptr.as_ref().expect("live handle").value
    }
}

impl<T> Drop for Shared<'_, T> {
    fn drop(&mut self) {
        let Some(cell) = self.ptr.take() else { return };
        if Rc::strong_count(&cell) != 1 {
            return;
        }
        let queue = cell.owner.0.clone();
        if queue.active.replace(true) {
            queue.next.borrow_mut().push(cell);
            return;
        }
        drop(cell);
        loop {
            // Release the borrow before dropping another node.
            let pending = queue.next.borrow_mut().pop();
            let Some(node) = pending else { break };
            drop(node);
        }
        queue.active.set(false);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Link<'p> {
        _tail: Option<Shared<'p, Link<'p>>>,
    }

    #[test]
    fn last_owner_releases_a_long_shared_path_without_native_recursion() {
        let heap = Heap::default();
        let mut list = None;
        for _ in 0..100_000 {
            list = Some(heap.share(Link { _tail: list }));
        }
        let other = list.clone();
        drop(list);
        assert_eq!(Rc::strong_count(&heap.0), 100_001);
        drop(other);
        assert_eq!(Rc::strong_count(&heap.0), 1);
        assert!(heap.0.next.borrow().is_empty());
    }
}
