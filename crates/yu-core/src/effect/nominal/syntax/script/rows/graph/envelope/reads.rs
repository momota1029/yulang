//! Delayed list observations. The shape closure owns no graph ports.
//! Commit the demands only after the whole model has been checked.
use super::super::lists::ListRead;
use super::*;
use smallvec::SmallVec;

type Indices = SmallVec<[usize; 8]>;

#[derive(Clone, Default)]
pub(super) struct Reads {
    order: SmallVec<[(usize, ListRead); 8]>,
    ranges: PortSet,
}

impl Reads {
    pub(super) fn complete(&self, g: &Graph) -> bool {
        self.order.len() == g.elements.len()
    }

    pub(super) fn close(g: &Graph, shapes: &mut shape::Classes) -> Option<Self> {
        let mut plan = Self::default();
        if g.elements.is_empty() || g.list_heads.is_empty() && g.variants.is_empty() {
            return Some(plan);
        }
        plan.ranges = g.range_keys();
        let outputs = g.pending_list_keys(shapes, &plan.ranges);
        if !outputs.is_empty()
            && g.elements.iter().any(|(_, key, _)| {
                key.as_ref().is_some_and(|k| {
                    let root = shapes.root(k.port);
                    shapes.unstructured(root) && outputs.contains(&root)
                })
            })
        {
            // The general closure can also suspend on an index key.
            return None;
        }
        let mut equations = VecDeque::new();
        let mut unknown = false;
        for (i, (source, key, _)) in g.elements.iter().enumerate() {
            if key.as_ref().is_some_and(|k| k.declaration.is_some()) {
                continue;
            }
            let root = shapes.root(*source);
            if shapes.unstructured(root) {
                unknown = true;
            } else {
                plan.observe(g, shapes, root, i, &mut equations)?;
            }
        }
        if equations.is_empty() {
            return Some(plan);
        }
        // With no outstanding readers one ordinary close suffices.
        if !unknown {
            shapes.close_readers(&mut equations, |_, _, _| {})?;
            return Some(plan);
        }
        let mut waiting = Waiting::new(g, shapes);
        let mut ready = Indices::new();
        while !equations.is_empty() {
            shapes.close_readers(&mut equations, |left, right, known| {
                waiting.merge(left, right, known, &mut ready);
            })?;
            // A read can gain a list head through the child equation
            // of a different read. Preserve the previous wave boundary.
            ready.sort_unstable();
            for i in ready.drain(..) {
                let root = shapes.root(g.elements[i].0);
                plan.observe(g, shapes, root, i, &mut equations)?;
            }
        }
        Some(plan)
    }

    fn observe(
        &mut self,
        g: &Graph,
        shapes: &mut shape::Classes,
        root: Id,
        i: usize,
        equations: &mut VecDeque<(Id, Id)>,
    ) -> Option<()> {
        let (source, key, item) = &g.elements[i];
        if let Some(child) = shapes.list(root) {
            let read = ListRead::resolve(key.as_ref(), shapes, &self.ranges);
            self.order.push((i, read));
            let child = read.output(*source, child);
            if child != *item {
                equations.push_back((child, *item));
            }
        } else if key.is_none() && shapes.variant(root).is_some() {
            // Associated Fold outputs may introduce a fresh graph.
            return None;
        }
        Some(())
    }

    pub(super) fn install(&self, g: &mut Graph) {
        if self.order.is_empty() {
            return;
        }
        let mut elements = std::mem::take(&mut g.elements);
        for &(i, read) in &self.order {
            let (source, key, item) = &mut elements[i];
            g.connect_element(*source, key.as_ref(), *item, read);
            // A vector index never occupies the sentinel. Keep every
            // remaining constraint and its original insertion order.
            *source = Id::MAX;
        }
        elements.retain(|&(source, ..)| source != Id::MAX);
        g.elements = elements;
    }
}

// Readers.update. Each suspended index belongs to exactly one root.
// Concatenate two nonempty lists by changing a single tail link.
struct Waiting {
    roots: PortMap<(usize, usize)>,
    next: Vec<usize>,
}

impl Waiting {
    fn new(g: &Graph, shapes: &mut shape::Classes) -> Self {
        let mut roots = PortMap::default();
        let mut next = vec![usize::MAX; g.elements.len()];
        for (i, (source, key, _)) in g.elements.iter().enumerate() {
            let root = shapes.root(*source);
            if shapes.unstructured(root) && key.as_ref().is_none_or(|k| k.declaration.is_none()) {
                if let Some((first, _)) = roots.get_mut(&root) {
                    next[i] = std::mem::replace(first, i);
                } else {
                    roots.insert(root, (i, i));
                }
            }
        }
        Self { roots, next }
    }

    fn merge(&mut self, left: Id, right: Id, known: bool, ready: &mut Indices) {
        if let Some((first, last)) = self.roots.remove(&right) {
            if let Some((_, tail)) = self.roots.get_mut(&left) {
                self.next[*tail] = first;
                *tail = last;
            } else {
                self.roots.insert(left, (first, last));
            }
        }
        if known && let Some((mut i, _)) = self.roots.remove(&left) {
            while i != usize::MAX {
                ready.push(i);
                i = self.next[i];
            }
        }
    }
}
