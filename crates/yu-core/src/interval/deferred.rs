//! Read a prepared witness one constructor at a time. Pair.frame_correct
//! justifies the delayed children, Pair.path_exact their interpretation.

use super::{
    Edge, Id, Node, Solution, Source, Values, Variable, decision, owned_labels,
    rows::{Projection, Rows, Span},
};
use std::{
    collections::HashMap,
    fmt,
    sync::{Arc, Mutex},
};

#[cfg(test)]
mod tests;

pub(super) struct Plan {
    nodes: Vec<Node>,
    fixed: Vec<bool>,
    lower: Vec<Vec<Id>>,
    upper: Vec<Vec<Id>>,
    cache: Mutex<Cache>,
}

impl Source<'_> {
    pub(super) fn prepare(self, constraints: &[Edge], invariant: &[String]) -> Option<Solution> {
        let fixed = self.fixed(invariant);
        let nodes = self.arena.nodes;
        let edges = decision::checked(&nodes, constraints, &fixed)?;
        let mut holes = HashMap::new();
        let mut slots = vec![Slot::Ready(Node::Any)];
        for (i, node) in nodes.iter().enumerate() {
            if let Node::Hole(Variable::Ambient(hole)) = node {
                holes.insert(*hole, slots.len());
                slots.push(Slot::Root(i));
            }
        }
        if holes.is_empty() {
            return Some(Solution::unconstrained());
        }
        let cache = Cache {
            slots,
            expanded: HashMap::new(),
            projection: Projection::new(&nodes),
        };
        // Discard interning and closure membership tables. Delayed reads
        // need only the immutable nodes and the two adjacency lists.
        let plan = Plan {
            nodes,
            fixed,
            lower: edges.lower,
            upper: edges.upper,
            cache: Mutex::new(cache),
        };
        Some(Solution {
            holes,
            labels: owned_labels(self.labels),
            values: Values::Deferred(Box::new(plan)),
            default: 0,
        })
    }
}

impl Plan {
    pub(super) fn view(&self, id: Id) -> Node {
        // Slot indices are stable while the arena grows. Never expose
        // a reference into the arena or retain the lock across reads.
        let mut cache = self.cache.lock().expect("interval witness cache poisoned");
        let rows = Rows {
            nodes: &self.nodes,
            lower: &self.lower,
            upper: &self.upper,
        };
        let cache = &mut *cache;
        let span = match &cache.slots[id] {
            Slot::Ready(node) => return *node,
            Slot::Root(i) => rows.root(*i),
            Slot::Child(parent, domain) => rows.step(&mut cache.projection, parent, *domain),
        };
        let node = cache.expand(span, &self.nodes, &self.fixed);
        cache.slots[id] = Slot::Ready(node);
        node
    }
}

impl fmt::Debug for Plan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Plan")
            .field("subterms", &self.nodes.len())
            .finish_non_exhaustive()
    }
}

enum Slot {
    Root(Id),
    Child(Arc<Span>, bool),
    Ready(Node),
}

struct Cache {
    slots: Vec<Slot>,
    expanded: HashMap<Arc<Span>, Node>,
    projection: Projection,
}

impl Cache {
    fn delay(&mut self, slot: Slot) -> Id {
        let id = self.slots.len();
        self.slots.push(slot);
        id
    }

    fn expand(&mut self, span: Span, nodes: &[Node], fixed: &[bool]) -> Node {
        let Some(&upper) = span.hi.first() else {
            return Node::Any;
        };
        let head = nodes[upper];
        if let Node::Atom(_) = head {
            return head;
        }
        if let Some(&node) = self.expanded.get(&span) {
            return node;
        }
        let shared = Arc::new(span);
        let node = match head {
            Node::Field(k, child) => {
                let next = if fixed[k] {
                    Slot::Root(child)
                } else {
                    Slot::Child(shared.clone(), false)
                };
                Node::Field(k, self.delay(next))
            }
            Node::Arr(..) => Node::Arr(
                self.delay(Slot::Child(shared.clone(), true)),
                self.delay(Slot::Child(shared.clone(), false)),
            ),
            _ => unreachable!("only a field or arrow can have delayed children"),
        };
        self.expanded.insert(shared, node);
        node
    }
}
