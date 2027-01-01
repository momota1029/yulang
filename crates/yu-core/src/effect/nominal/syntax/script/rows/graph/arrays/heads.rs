//! SequenceSupport. A port outside the initial heads, consumers and
//! endpoints cannot acquire either a positive or a negative fact. Use
//! the finished edge filter's storage as the inverse of a sparse set.
use super::*;
use crate::recursive::graph::edges::{Edges, Lists};

// The first bit is a syntax-independent fact about an installed arrow.
// The second is written only by negative propagation. A positive array
// alone cannot fix the interface of an enclosing literal's row.
#[derive(Default, Clone, Copy)]
pub(in super::super) struct Occurrence(u8);

impl Occurrence {
    const DOMAIN: u8 = 1;
    const ARRAY: u8 = 2;

    pub(in super::super) fn mark_domain(&mut self) {
        self.0 |= Self::DOMAIN;
    }

    fn domain(self) -> bool {
        self.0 & Self::DOMAIN != 0
    }

    pub(in super::super) fn required(self) -> bool {
        self.0 & Self::ARRAY != 0
    }

    fn require(&mut self, array: bool) {
        self.0 = (self.0 & !Self::ARRAY) | if array { Self::ARRAY } else { 0 };
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
enum Need {
    #[default]
    Open,
    List,
    Array,
}

// SequenceSupport.producer. A list supplied on a reference back edge
// must be noticed even when it reaches an already open list interface.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
enum Offer {
    #[default]
    Open,
    Literal,
    Array,
    OpenList,
    ProducedList,
}

#[derive(Default)]
struct Head {
    id: Id,
    need: Need,
    offer: Offer,
    numeric: Option<Container>,
    consumer: bool,
    original: Option<Container>,
}

impl Head {
    fn seed(&mut self, kind: Container) {
        use Container::*;
        self.original = Some(kind);
        match kind {
            List => {
                self.need = Need::List;
                self.offer = Offer::ProducedList;
            }
            Array => {
                self.need = Need::Array;
                self.offer = Offer::Array;
            }
            Literal => self.offer = Offer::Literal,
            Vector | Matrix => self.numeric = Some(kind),
        }
    }

    fn result(&self) -> Option<Container> {
        if let Some(n) = self.numeric {
            return Some(n);
        }
        match self.offer {
            Offer::ProducedList | Offer::OpenList => Some(Container::List),
            Offer::Array => Some(Container::Array),
            Offer::Literal => Some(Container::Literal),
            Offer::Open => match self.need {
                Need::Open => None,
                Need::List => Some(Container::List),
                Need::Array => Some(Container::Array),
            },
        }
    }
}

struct Links {
    before: Edges,
    after: Edges,
}

struct Support {
    index: Vec<Id>,
    heads: Vec<Head>,
    links: Vec<Links>,
    extra: Lists,
}

impl Support {
    fn new(index: Vec<Id>, size: usize) -> Self {
        Self {
            index,
            heads: Vec::with_capacity(size),
            links: Vec::with_capacity(size),
            extra: Lists::new(),
        }
    }

    // SequenceSupport.lookup. An earlier source or join index can be
    // any machine word, including a valid index of a different port.
    fn find(&self, id: Id) -> Option<usize> {
        let slot = *self.index.get(id)?;
        (self.heads.get(slot)?.id == id).then_some(slot)
    }

    fn intern(&mut self, id: Id) -> usize {
        if let Some(i) = self.find(id) {
            return i;
        }
        if self.index.len() <= id {
            self.index.resize(id + 1, Id::MAX);
        }
        let slot = self.heads.len();
        self.index[id] = slot;
        self.heads.push(Head {
            id,
            ..Default::default()
        });
        self.links.push(Links {
            before: Edges::new(),
            after: Edges::new(),
        });
        slot
    }

    fn link(&mut self, a: Id, b: Id) {
        let a = self.intern(a);
        let b = self.intern(b);
        self.links[a].after.push(&mut self.extra, b);
        self.links[b].before.push(&mut self.extra, a);
    }

    // Numeric heads form separate undirected components. They cannot
    // have a literal producer, a different fixed head or a list demand.
    fn numeric(&mut self, todo: &mut Vec<usize>) -> bool {
        while let Some(i) = todo.pop() {
            let kind = self.heads[i].numeric.unwrap();
            if self.heads[i].consumer {
                return false;
            }
            let links = &self.links[i];
            for &j in links
                .before
                .slice(&self.extra)
                .iter()
                .chain(links.after.slice(&self.extra))
            {
                let other = &mut self.heads[j];
                if let Some(old) = other.numeric {
                    if old != kind {
                        return false;
                    }
                } else if other.offer != Offer::Open {
                    return false;
                } else {
                    other.numeric = Some(kind);
                    todo.push(j);
                }
            }
        }
        true
    }

    // A stronger requirement reaches every predecessor. When it would
    // cross a fixed List the forward and backward facts conflict.
    fn negative(&mut self, todo: &mut Vec<usize>) {
        todo.extend(
            self.heads
                .iter()
                .enumerate()
                .filter_map(|(i, h)| (h.need != Need::Open).then_some(i)),
        );
        while let Some(i) = todo.pop() {
            let need = self.heads[i].need;
            for &j in self.links[i].before.slice(&self.extra) {
                if self.heads[j].need < need {
                    self.heads[j].need = need;
                    todo.push(j);
                }
            }
        }
    }

    fn positive(&mut self, ports: &[Port], todo: &mut Vec<usize>) -> bool {
        for (i, h) in self.heads.iter_mut().enumerate() {
            let links = &self.links[i];
            if h.offer == Offer::Open
                && h.numeric.is_none()
                && ports[h.id].sequence.domain()
                && (h.consumer
                    || (!links.after.slice(&self.extra).is_empty()
                        && (links.before.slice(&self.extra).is_empty() || h.need == Need::List)))
            {
                // An open parameter can require an array only when a
                // downstream demand fixes it, never through a sibling.
                h.offer = if h.need == Need::Array {
                    Offer::Array
                } else {
                    Offer::OpenList
                };
            }
            if h.offer != Offer::Open {
                todo.push(i);
            }
        }
        while let Some(i) = todo.pop() {
            let offer = self.heads[i].offer;
            if offer >= Offer::OpenList && self.heads[i].need == Need::Array {
                return false;
            }
            for &j in self.links[i].after.slice(&self.extra) {
                if self.heads[j].offer < offer {
                    self.heads[j].offer = offer;
                    todo.push(j);
                }
            }
        }
        true
    }
}

impl Graph {
    // Shape expansion can add unlabelled list sites, but cannot add
    // a container tag or an indexed input. Decide after classifying +.
    pub(in super::super) fn needs_family_edges(&self) -> bool {
        !self.indexed_inputs.is_empty() || self.containers.values().any(|k| *k != Container::List)
    }

    pub(in super::super) fn resolve_families(
        &mut self,
        edges: Vec<(Id, Id)>,
        index: Vec<Id>,
    ) -> bool {
        if !self.indexed_inputs.is_empty() {
            self.indexed_transfers(&edges);
        }
        if self.containers.values().all(|k| *k == Container::List) {
            return true;
        }
        let max = self.containers.len() + self.sequence_consumers.len() + edges.len() * 2;
        let mut support = Support::new(
            index,
            self.list_heads.len().min(max).max(self.containers.len()),
        );
        for (a, b) in edges {
            support.link(a, b);
        }
        let mut todo = Vec::with_capacity(support.heads.len());
        for (&id, &kind) in &self.containers {
            let i = support.intern(id);
            support.heads[i].seed(kind);
            if kind.numeric() {
                todo.push(i);
            }
        }
        for &id in &self.sequence_consumers {
            let i = support.intern(id);
            let h = &mut support.heads[i];
            h.consumer = true;
            h.need = h.need.max(Need::List);
        }
        if !support.numeric(&mut todo) {
            return false;
        }
        support.negative(&mut todo);
        if !support.positive(&self.ports, &mut todo) {
            return false;
        }
        for cell in &mut self.sequence_cells {
            cell.supplied_list = support
                .find(cell.id)
                .is_some_and(|i| support.heads[i].offer == Offer::ProducedList);
        }
        for h in support.heads {
            if h.need != Need::Open || h.numeric.is_some() {
                self.ports[h.id].sequence.require(h.need == Need::Array);
            }
            // A literal may reach a port with no original tag.
            if let Some(k) = h.result()
                && h.original != Some(k)
            {
                self.containers.insert(h.id, k);
            }
        }
        true
    }
}

#[cfg(test)]
mod tests;
