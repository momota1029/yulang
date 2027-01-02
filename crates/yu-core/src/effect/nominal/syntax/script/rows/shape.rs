//! Acyclic value skeletons. Unite only the shape of related ports.
//! Their scalar bounds and effect variables remain directional.
use super::graph::{Arrow, Id, PortMap};
use super::{Head, Product, TREE_LIMIT, product};
use std::borrow::Borrow;
use std::collections::{BTreeMap, HashMap, VecDeque};

// A structural head is owned by one live root. A free class has
// no entry. Variable-size payloads stay in separate tables.
#[derive(Clone, Copy)]
pub(super) enum Shape<P = usize, V = usize> {
    Unknown,
    // Latent rows are directional and stay on the original ports.
    Arrow(Id, Id),
    List(Id),
    Product(P),
    Variant(V),
    Conflict,
}

// ConstructorCycles.tag. A Vec of cells and a Vec of nonempty
// heads both fit in isize::MAX bytes. Their indices have a free high
// bit, including on wasm32. Zero is a root without a constructor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Cell(usize);

impl Cell {
    const FREE: Self = Self(0);
    const LINK: usize = 1 << (usize::BITS - 1);

    fn link(parent: Id) -> Self {
        debug_assert!(parent < Self::LINK);
        Self(Self::LINK | parent)
    }

    fn parent(self) -> Option<Id> {
        self.0.checked_sub(Self::LINK)
    }

    fn known(slot: usize) -> Self {
        debug_assert!(slot + 1 < Self::LINK);
        Self(slot + 1)
    }

    fn slot(self) -> Option<usize> {
        debug_assert!(self.parent().is_none());
        self.0.checked_sub(1)
    }
}

// A slot keeps its DFS seed beside the discriminant, without a
// separate vector. Products acquire children through spreads. Check
// them even when the initial field list supplied no ascending edge.
#[derive(Clone, Copy)]
enum Slot {
    Unknown,
    Arrow(Id, Id, bool),
    List(Id, bool),
    Product(Option<usize>),
    Variant(usize, bool),
    Conflict,
}

impl Slot {
    fn mark(&mut self) {
        match self {
            Self::Arrow(_, _, seed) | Self::List(_, seed) | Self::Variant(_, seed) => *seed = true,
            Self::Product(_) | Self::Conflict | Self::Unknown => {}
        }
    }

    fn starts_walk(&self) -> bool {
        match *self {
            Self::Arrow(_, _, seed) | Self::List(_, seed) | Self::Variant(_, seed) => seed,
            Self::Product(Some(_)) | Self::Conflict => true,
            Self::Product(None) | Self::Unknown => false,
        }
    }
}

#[derive(Clone)]
pub(super) struct Classes<V = (Head, Id)> {
    parent: Vec<Cell>,
    top: Vec<bool>,
    option_owner: Option<usize>,
    // Product(None) is an empty record, distinct from an unknown
    // head. Only a product with children needs a side-table slot.
    shape: Vec<Slot>,
    products: Vec<product::FieldPorts>,
    variants: Vec<V>,
}

// Join probes finish before any variant is materialized. Their heads
// can point into the graph, even while its pending edges are filtered.
pub(super) type JoinProbe<'a> = Classes<&'a (Head, Id)>;

/// ConstructorIndex.seed. Every port occurs at most once in entries.
/// A fresh model never has to read unrelated bounds or predecessors.
pub(super) struct Arrows<'a> {
    pub len: usize,
    pub entries: &'a [(Id, Arrow)],
}

// State after the common initial equations, before the first child
// equation. Even a new default edge precedes every generated child.
#[derive(Clone)]
pub(super) struct Prefix {
    classes: Classes,
    consumed: usize,
    children: VecDeque<(Id, Id)>,
}

impl Prefix {
    // A generated child equation can fail even when the prefix was
    // consistent. Keep its classes for the same conflict checks as a
    // fresh closure.
    pub fn resume(
        &mut self,
        pending: &VecDeque<(Id, Id)>,
        spreads: &BTreeMap<Id, product::Spread<Id>>,
    ) -> Result<&mut Classes, &mut Classes> {
        let rest = pending.range(self.consumed..).copied();
        if self
            .classes
            .extend_stream(rest, &mut self.children)
            .is_some()
            && self
                .classes
                .close(std::mem::take(&mut self.children), spreads)
                .is_some()
        {
            Ok(&mut self.classes)
        } else {
            Err(&mut self.classes)
        }
    }
}

impl Classes {
    #[cfg(test)]
    pub fn new(
        shapes: impl Iterator<Item = Option<Arrow>>,
        products: &PortMap<product::FieldPorts>,
        lists: &PortMap<Id>,
        variants: &PortMap<(Head, Id)>,
    ) -> Self {
        let mut len = 0;
        let entries = shapes
            .filter_map(|head| {
                let i = len;
                len += 1;
                head.map(|a| (i, a))
            })
            .collect::<Vec<_>>();
        Self::seeded(
            Arrows {
                len,
                entries: &entries,
            },
            products,
            lists.iter().map(|(&i, &child)| (i, child)),
            variants,
        )
    }

    pub(super) fn seeded(
        arrows: Arrows<'_>,
        products: &PortMap<product::FieldPorts>,
        lists: impl ExactSizeIterator<Item = (Id, Id)>,
        variants: &PortMap<(Head, Id)>,
    ) -> Self {
        Self::build(arrows, products, lists, variants, Clone::clone)
    }

    pub fn prefix(mut self, edges: &VecDeque<(Id, Id)>) -> Option<Prefix> {
        let mut children = VecDeque::new();
        self.extend_stream(edges.iter().copied(), &mut children)?;
        Some(Prefix {
            classes: self,
            consumed: edges.len(),
            children,
        })
    }
}

impl<'a> JoinProbe<'a> {
    // Preserve the child queue and spread order. The caller must check
    // acyclicity before committing any change to the original equations.
    pub(super) fn for_joins(
        arrows: Arrows<'_>,
        products: &PortMap<product::FieldPorts>,
        lists: impl ExactSizeIterator<Item = (Id, Id)>,
        variants: &'a PortMap<(Head, Id)>,
        edges: &VecDeque<(Id, Id)>,
        joins: &[bool],
        spreads: &BTreeMap<Id, product::Spread<Id>>,
    ) -> Option<Self> {
        let mut probe = Self::build(arrows, products, lists, variants, |v| v);
        let mut generated = VecDeque::new();
        for &(s, t) in edges {
            if !joins[t] {
                probe.merge(s, t, &mut generated)?;
            }
        }
        probe.unify(generated, spreads)?;
        Some(probe)
    }
}

impl<V: Borrow<(Head, Id)>> Classes<V> {
    fn build<'a>(
        arrows: Arrows<'_>,
        products: &PortMap<product::FieldPorts>,
        lists: impl ExactSizeIterator<Item = (Id, Id)>,
        variants: &'a PortMap<(Head, Id)>,
        store: impl Fn(&'a (Head, Id)) -> V,
    ) -> Self {
        let mut parent = vec![Cell::FREE; arrows.len];
        let mut shape = Vec::with_capacity(
            arrows.entries.len() + products.len() + lists.len() + variants.len(),
        );
        for &(i, a) in arrows.entries {
            debug_assert_eq!(parent[i], Cell::FREE);
            parent[i] = Cell::known(shape.len());
            shape.push(Slot::Arrow(
                a.input,
                a.output,
                a.input >= i || a.output >= i,
            ));
        }
        let mut install = |i: Id, head| {
            if let Some(slot) = parent[i].slot() {
                shape[slot] = Slot::Conflict;
            } else {
                parent[i] = Cell::known(shape.len());
                shape.push(head);
            }
        };
        for (i, child) in lists {
            install(i, Slot::List(child, child >= i));
        }
        let mut fields = Vec::new();
        for (&i, p) in products {
            let slot = (!p.is_empty()).then(|| {
                let slot = fields.len();
                fields.push(p.clone());
                slot
            });
            install(i, Slot::Product(slot));
        }
        let mut heads = Vec::with_capacity(variants.len());
        for (&i, v) in variants {
            install(i, Slot::Variant(heads.len(), v.1 >= i));
            heads.push(store(v));
        }
        Self {
            parent,
            top: Vec::new(),
            option_owner: None,
            shape,
            products: fields,
            variants: heads,
        }
    }

    pub fn with_top_fields(
        mut self,
        fields: impl Iterator<Item = bool>,
        option_owner: Option<usize>,
    ) -> Self {
        self.option_owner = option_owner;
        self.top.extend(fields);
        self
    }

    pub fn len(&self) -> usize {
        self.parent.len()
    }

    pub(super) fn root(&mut self, mut i: Id) -> Id {
        while let Some(p) = self.parent[i].parent() {
            let Some(q) = self.parent[p].parent() else {
                return p;
            };
            self.parent[i] = Cell::link(q);
            i = q;
        }
        i
    }

    // Additional equations between leaves cannot generate children or
    // introduce a cycle. The partition is unchanged by delaying these
    // unions, though a leaf class may get a different private root.
    // Consume the probe so a later non-leaf discards the entire attempt.
    pub(super) fn with_leaf_edges(mut self, edges: impl Iterator<Item = (Id, Id)>) -> Option<Self> {
        for (a, b) in edges {
            self.link_leaves(a, b)?;
        }
        self.compress();
        Some(self)
    }

    fn link_leaves(&mut self, a: Id, b: Id) -> Option<()> {
        let (a, b) = (self.root(a), self.root(b));
        if self.parent[a] != Cell::FREE || self.parent[b] != Cell::FREE {
            return None;
        }
        if a != b {
            self.parent[b] = Cell::link(a);
        }
        Some(())
    }

    // WriteCut.Cut.exact_iff. The demand is a fresh alias of the
    // receiver. Its child is either fresh or the slot of an update.
    // Only two leaf equations remain, irrespective of sharing.
    pub(super) fn with_writes(
        mut self,
        writes: impl Iterator<Item = (Id, Id, Id, Id)>,
    ) -> Option<Self> {
        for (source, demand, item, rhs) in writes {
            let root = self.root(source);
            let index = self.slot(root)?;
            let Slot::List(child, seed) = &mut self.shape[index] else {
                return None;
            };
            *seed = true;
            let slot = *child;
            if item == self.len() {
                self.parent.push(Cell::FREE);
            }
            debug_assert_eq!(self.len(), demand);
            self.parent.push(Cell::link(root));
            self.link_leaves(slot, item)?;
            self.link_leaves(item, rhs)?;
        }
        self.compress();
        Some(self)
    }

    // Also used for a diagnostic walk when closure stops at the first
    // head conflict, before the ordinary traversal of child classes.
    pub(super) fn compress(&mut self) {
        for i in 0..self.len() {
            if let Some(p) = self.parent[i].parent()
                && self.parent[p].parent().is_some()
            {
                self.parent[i] = Cell::link(self.root(p));
            }
        }
    }

    pub fn representative(&self, i: Id) -> Id {
        self.parent[i].parent().unwrap_or(i)
    }

    // Requires compression, or a root returned by the live forest.
    #[inline]
    fn slot(&self, i: Id) -> Option<usize> {
        let cell = self.parent[i];
        match cell.parent() {
            Some(parent) => self.parent[parent].slot(),
            None => cell.slot(),
        }
    }

    #[inline]
    fn value(&self, i: Id) -> Slot {
        self.slot(i).map_or(Slot::Unknown, |j| self.shape[j])
    }

    // Expose the closed head with its borrowed payload, keeping the
    // indices into the side tables private to this representation.
    #[inline]
    pub fn head(&self, i: Id) -> Shape<&Product<Id>, &(Head, Id)> {
        match self.value(i) {
            Slot::Unknown => Shape::Unknown,
            Slot::Conflict => Shape::Conflict,
            Slot::Arrow(a, b, _) => Shape::Arrow(a, b),
            Slot::List(k, _) => Shape::List(k),
            Slot::Product(slot) => Shape::Product(self.fields(slot)),
            Slot::Variant(slot, _) => Shape::Variant(self.variants[slot].borrow()),
        }
    }

    fn fields(&self, slot: Option<usize>) -> &Product<Id> {
        static EMPTY: Product<Id> = Product::new();
        match slot {
            None => &EMPTY,
            Some(i) => &self.products[i],
        }
    }

    pub(super) fn unstructured(&self, i: Id) -> bool {
        self.slot(i).is_none()
    }

    pub fn product(&self, i: Id) -> Option<&Product<Id>> {
        match self.value(i) {
            Slot::Product(slot) => Some(self.fields(slot)),
            _ => None,
        }
    }

    // Spreading into an empty record materializes only the receiver.
    fn receiving_fields(&mut self, i: Id) -> Option<&mut product::FieldPorts> {
        let j = self.slot(i)?;
        let Slot::Product(slot) = &mut self.shape[j] else {
            return None;
        };
        let index = slot.get_or_insert_with(|| {
            self.products.push(product::FieldPorts::default());
            self.products.len() - 1
        });
        Some(&mut self.products[*index])
    }

    pub fn list(&self, i: Id) -> Option<Id> {
        match self.value(i) {
            Slot::List(child, _) => Some(child),
            _ => None,
        }
    }

    pub fn variant(&self, i: Id) -> Option<&(Head, Id)> {
        match self.value(i) {
            Slot::Variant(slot, _) => Some(self.variants[slot].borrow()),
            _ => None,
        }
    }

    // ShapeQueue.equivalent. While the initial equations are available
    // by reference, the pending FIFO is the unread suffix followed by
    // these generated child equations. Preserve the left representative
    // and the first failure, including in filtered operator and join probes.
    pub fn close_stream(
        &mut self,
        initial: impl Iterator<Item = (Id, Id)>,
        spreads: &BTreeMap<Id, product::Spread<Id>>,
    ) -> Option<()> {
        let mut generated = VecDeque::new();
        self.extend_stream(initial, &mut generated)?;
        self.close(generated, spreads)
    }

    fn extend_stream(
        &mut self,
        initial: impl Iterator<Item = (Id, Id)>,
        generated: &mut VecDeque<(Id, Id)>,
    ) -> Option<()> {
        for (x, y) in initial {
            self.merge(x, y, generated)?;
        }
        Some(())
    }

    pub fn close(
        &mut self,
        work: VecDeque<(Id, Id)>,
        spreads: &BTreeMap<Id, product::Spread<Id>>,
    ) -> Option<()> {
        self.unify(work, spreads)?;
        self.acyclic()
    }

    fn unify(
        &mut self,
        mut work: VecDeque<(Id, Id)>,
        spreads: &BTreeMap<Id, product::Spread<Id>>,
    ) -> Option<()> {
        let mut left = TREE_LIMIT;
        loop {
            while let Some((x, y)) = work.pop_front() {
                self.merge(x, y, &mut work)?;
            }
            self.compress();
            if spreads.is_empty() {
                break;
            }
            // A new equality between child ports can in turn connect
            // nested spread endpoints. Each repeat merges classes.
            self.relay(spreads, &mut work, &mut left)?;
            if work.is_empty() {
                break;
            }
        }
        Some(())
    }

    fn relay(
        &mut self,
        spreads: &BTreeMap<Id, product::Spread<Id>>,
        work: &mut VecDeque<(Id, Id)>,
        left: &mut usize,
    ) -> Option<()> {
        let mut links = HashMap::<_, Vec<_>>::new();
        for (&result, s) in spreads {
            let a = self.representative(result);
            let b = self.representative(s.tail);
            if a != b {
                links.entry(a).or_default().push((b, &s.fixed));
                links.entry(b).or_default().push((a, &s.fixed));
            }
        }
        let mut todo = Vec::new();
        for &a in links.keys() {
            for (field, &child) in self.product(a)? {
                todo.push((a, field.clone(), child));
            }
        }
        // FieldStack.equivalent. A new field keeps its name and child.
        // Only the receiving class varies along this depth-first walk.
        let mut ports = Vec::new();
        for (start, key, i) in todo.into_iter().rev() {
            let mut a = start;
            loop {
                for &(b, fixed) in &links[&a] {
                    if fixed.contains(&key) {
                        continue;
                    }
                    let fields = self.receiving_fields(b)?;
                    if let Some(&j) = fields.get(&key) {
                        if self.representative(i) != self.representative(j) {
                            work.push_back((i, j));
                        }
                    } else {
                        *left = left.checked_sub(1)?;
                        fields.edit().insert(key.clone(), i);
                        ports.push(b);
                    }
                }
                let Some(next) = ports.pop() else { break };
                a = next;
            }
        }
        Some(())
    }

    fn merge(&mut self, x: Id, y: Id, work: &mut VecDeque<(Id, Id)>) -> Option<()> {
        let (x, y) = (self.root(x), self.root(y));
        if x == y {
            return Some(());
        }
        self.merge_roots(x, y, work)
    }

    // No top fields or spreads. More equations may arrive from the
    // suspended readers, so delay compression and the occurs check.
    pub(super) fn begin_readers(&mut self, initial: impl Iterator<Item = (Id, Id)>) -> Option<()> {
        let mut work = VecDeque::new();
        self.extend_stream(initial, &mut work)?;
        self.close_readers(&mut work, |_, _, _| {})
    }

    // Keep intermediate representatives local while a queue of list
    // equations is closing. The caller compresses and checks cycles
    // once after the last observation. No spreads or top fields here.
    pub(super) fn close_readers(
        &mut self,
        work: &mut VecDeque<(Id, Id)>,
        mut notify: impl FnMut(Id, Id, bool),
    ) -> Option<()> {
        debug_assert!(self.top.is_empty());
        while let Some((x, y)) = work.pop_front() {
            let (x, y) = (self.root(x), self.root(y));
            if x != y {
                self.merge_roots(x, y, work)?;
                notify(x, y, !self.unstructured(x));
            }
        }
        Some(())
    }

    fn merge_roots(&mut self, x: Id, y: Id, work: &mut VecDeque<(Id, Id)>) -> Option<()> {
        // ConstructorCycles.unique. No other root can name either slot.
        debug_assert_ne!(x, y);
        let other = std::mem::replace(&mut self.parent[y], Cell::link(x));
        // DemandCycles.History.singleton. Even a free child joining its
        // known parent can close a cycle, in either merge direction.
        let left = self.parent[x].slot();
        let right = other.slot();
        if let Some(i) = left.or(right) {
            self.shape[i].mark();
        }
        let Some(right) = right else {
            return Some(());
        };
        let Some(keep) = left else {
            self.parent[x] = other;
            return Some(());
        };
        let head = std::mem::replace(&mut self.shape[right], Slot::Unknown);
        match (self.shape[keep], head) {
            (Slot::Arrow(a_in, a_out, _), Slot::Arrow(b_in, b_out, _)) => {
                work.push_back((a_in, b_in));
                work.push_back((a_out, b_out));
            }
            (Slot::List(a, _), Slot::List(b, _)) => work.push_back((a, b)),
            (Slot::Variant(a, _), Slot::Variant(b, _)) => {
                let (other, left) = self.variants[a].borrow();
                let (head, right) = self.variants[b].borrow();
                if head.owner != other.owner {
                    self.shape[keep] = Slot::Conflict;
                    return None;
                }
                // opt any still requires the same constructor family. As
                // with a top field, keep the positive payload unconstrained.
                // The directional edges are checked on the original ports.
                if matches!(head.owner, super::Nominal::Enum(id) if self.option_owner == Some(id))
                    && (self.top[*left] || self.top[*right])
                {
                    if self.top[*right] {
                        self.shape[keep] = Slot::Variant(b, true);
                    }
                } else {
                    work.push_back((*left, *right));
                }
            }
            (Slot::Product(None), Slot::Product(None)) => {}
            (Slot::Product(None), Slot::Product(Some(slot)))
            | (Slot::Product(Some(slot)), Slot::Product(None)) => {
                if product::tuple(&self.products[slot]) {
                    self.shape[keep] = Slot::Conflict;
                    return None;
                }
                self.shape[keep] = Slot::Product(Some(slot));
            }
            (Slot::Product(Some(a)), Slot::Product(Some(b))) => {
                let right = std::mem::take(&mut self.products[b]);
                if self.products[a]
                    .merge_shape(right, &self.top, work)
                    .is_none()
                {
                    self.shape[keep] = Slot::Conflict;
                    return None;
                }
            }
            _ => {
                self.shape[keep] = Slot::Conflict;
                return None;
            }
        }
        Some(())
    }

    // DemandCycles.check_iff. Edges between unmarked heads strictly
    // decrease the original port number. Start only at marked slots,
    // then follow all children. An isolated conflict is always a start.
    pub(super) fn acyclic(&self) -> Option<()> {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Mark {
            New,
            Active,
            Done,
        }

        // Keep only the current path. Only products suspend a field cursor,
        // so a deep chain of arrows needs two words per suspended head.
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Resume {
            Start,
            Finish,
            Output,
            Fields,
        }
        let Some(first) = self.shape.iter().position(Slot::starts_walk) else {
            return Some(());
        };
        // The marks never escape this iterative walk. Avoid heap storage
        // for short paths and small skeletons, including in nested probes.
        let mut marks = smallvec::SmallVec::<[Mark; 128]>::from_elem(Mark::New, self.shape.len());
        let marks = marks.as_mut_slice();
        let mut path = smallvec::SmallVec::<[(Id, Resume); 4]>::new();
        let mut fields = Vec::new();
        for (start, head) in self.shape.iter().enumerate().skip(first) {
            if !head.starts_walk() || marks[start] == Mark::Done {
                continue;
            }
            let mut i = start;
            let mut resume = Resume::Start;
            loop {
                marks[i] = Mark::Active;
                let pending = |child: Id| {
                    let j = self.slot(child)?;
                    (marks[j] != Mark::Done
                        && !matches!(self.shape[j], Slot::Unknown | Slot::Product(None)))
                    .then_some(j)
                };
                let next = match (resume, self.shape[i]) {
                    (Resume::Finish, _) => None,
                    (_, Slot::Arrow(a, b, _)) => {
                        if resume == Resume::Start
                            && let Some(j) = pending(a)
                        {
                            Some((j, Resume::Output))
                        } else {
                            pending(b).map(|j| (j, Resume::Finish))
                        }
                    }
                    (_, Slot::List(b, _)) => pending(b).map(|j| (j, Resume::Finish)),
                    (_, Slot::Variant(slot, _)) => {
                        pending(self.variants[slot].borrow().1).map(|j| (j, Resume::Finish))
                    }
                    (_, Slot::Product(Some(slot))) => {
                        let mut children = if resume == Resume::Fields {
                            fields.pop().unwrap()
                        } else {
                            self.products[slot].values()
                        };
                        children.find_map(|&v| pending(v)).map(|j| {
                            if children.len() == 0 {
                                (j, Resume::Finish)
                            } else {
                                fields.push(children);
                                (j, Resume::Fields)
                            }
                        })
                    }
                    (_, Slot::Conflict) => return None,
                    (_, Slot::Unknown | Slot::Product(None)) => unreachable!(),
                };
                if let Some((child, rest)) = next {
                    if marks[child] == Mark::Active {
                        return None;
                    }
                    path.push((i, rest));
                    i = child;
                    resume = Resume::Start;
                } else {
                    marks[i] = Mark::Done;
                    let Some((parent, rest)) = path.pop() else {
                        break;
                    };
                    i = parent;
                    resume = rest;
                }
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use product::Field;

    #[test]
    fn an_empty_record_can_gain_fields_after_union_without_changing_its_peers() {
        let mut tables = PortMap::default();
        for i in 0..4 {
            tables.insert(i, product::FieldPorts::default());
        }
        let name = Field::Name("x".into());
        tables.insert(4, [(name.clone(), 5)].into());
        tables.insert(6, [(Field::Index(0), 5)].into());
        let mut classes = Classes::new(
            [None; 7].into_iter(),
            &tables,
            &PortMap::default(),
            &PortMap::default(),
        );
        for edge in [(0, 6), (6, 0)] {
            assert!(
                classes
                    .clone()
                    .close([edge].into(), &BTreeMap::new())
                    .is_none()
            );
        }
        let spreads = [(
            1,
            product::Spread {
                tail: 4,
                fixed: Default::default(),
            },
        )]
        .into();
        classes.close([(0, 1), (2, 3)].into(), &spreads).unwrap();
        for id in [0, 1, 4] {
            assert_eq!(classes.product(id).unwrap()[&name], 5);
        }
        for id in [2, 3] {
            assert!(classes.product(id).unwrap().is_empty());
        }
    }

    #[test]
    fn record_unions_preserve_child_order_and_leave_source_tables_intact() {
        // Equal payloads under distinct keys still contribute two equations.
        let table = |mask: usize, start: Id| -> Product<Id> {
            ["a", "b", "c", "d"]
                .into_iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(i, name)| (Field::Name(name.into()), start + i % 3))
                .collect()
        };
        for a in 0..16 {
            for b in 0..16 {
                let left = table(a, 2);
                let right = table(b, 5);
                let inputs = [(0, left.clone().into()), (1, right.clone().into())]
                    .into_iter()
                    .collect::<PortMap<product::FieldPorts>>();
                let mut classes = Classes::new(
                    [None; 8].into_iter(),
                    &inputs,
                    &PortMap::default(),
                    &PortMap::default(),
                );
                let mut queue = VecDeque::from([(4, 6)]);
                classes.merge(0, 1, &mut queue).unwrap();
                let mut expected = VecDeque::from([(4, 6)]);
                expected.extend(right.iter().filter_map(|(k, &v)| Some((*left.get(k)?, v))));
                assert_eq!(queue, expected);
                let merged = classes.product(0).unwrap();
                let mut union = right.clone();
                union.extend(left.clone());
                assert_eq!(merged, &union);
                assert_eq!(&*inputs[&0], &left);
                assert_eq!(&*inputs[&1], &right);
                if a == 0 && b != 0 {
                    assert!(std::ptr::eq(merged, &*inputs[&1]));
                } else if a != 0 && b & !a == 0 {
                    assert!(std::ptr::eq(merged, &*inputs[&0]));
                }
            }
        }
    }

    #[test]
    fn relayed_keys_keep_their_payloads_across_branches_cycles_and_shadowing() {
        let key = |name: &str| Field::Name(name.into());
        let x = key("x");
        let y = key("y");
        let z = key("z");
        // The two branches meet at 1. Only the edge 0--1 shadows x.
        // The cycle 1--2--3--1 must carry y and z independently.
        let tables = [
            (0, [(x.clone(), 5), (y.clone(), 6)].into()),
            (1, product::FieldPorts::default()),
            (2, product::FieldPorts::default()),
            (3, product::FieldPorts::default()),
            (4, [(x.clone(), 7), (y.clone(), 8), (z.clone(), 9)].into()),
        ]
        .into_iter()
        .collect();
        let mut graph = Classes::new(
            [None; 10].into_iter(),
            &tables,
            &PortMap::default(),
            &PortMap::default(),
        );
        let mut spreads: BTreeMap<_, _> = [1, 2, 3, 1, 1]
            .into_iter()
            .enumerate()
            .map(|(i, tail)| {
                (
                    i,
                    product::Spread {
                        tail,
                        fixed: Default::default(),
                    },
                )
            })
            .collect();
        spreads.get_mut(&0).unwrap().fixed.insert(x.clone());
        graph.close(VecDeque::new(), &spreads).unwrap();
        assert_ne!(graph.representative(5), graph.representative(7));
        assert_eq!(graph.representative(6), graph.representative(8));
        for i in 0..5 {
            let table = graph.product(i).unwrap();
            assert_eq!(table.len(), 3);
            assert_eq!(table[&x], if i == 0 { 5 } else { 7 });
            assert_eq!(graph.representative(table[&y]), graph.representative(6));
            assert_eq!(table[&z], 9);
        }
    }

    #[test]
    fn streamed_equations_keep_initial_edges_ahead_of_generated_children() {
        // The first pair of arrows enqueues (2,4). The original edge
        // (4,2) must still win before the generated equation is solved.
        let make = || {
            let mut ports = [None; 10];
            ports[0] = Some(Arrow {
                input: 2,
                output: 3,
                latent: 0,
            });
            ports[1] = Some(Arrow {
                input: 4,
                output: 5,
                latent: 1,
            });
            let record = |child| [(Field::Name("value".into()), child)].into();
            Classes::new(
                ports.into_iter(),
                &[(3, record(6)), (5, record(7))].into_iter().collect(),
                &[(6, 8), (7, 9)].into_iter().collect(),
                &PortMap::default(),
            )
        };
        let spreads = BTreeMap::new();
        for (first, second, success) in [
            ((1, 0), (4, 2), true),
            ((9, 8), (5, 3), true),
            ((3, 6), (1, 0), false), // immediate product/list conflict
            ((8, 3), (9, 6), false), // generated element equation conflicts
            ((8, 0), (1, 0), false), // recursive list element
        ] {
            let input = [(0, 1), (4, 2), first, second];
            let mut queued = make();
            let mut streamed = make();
            let expected = queued.close(input.into(), &spreads);
            assert_eq!(expected.is_some(), success);
            assert_eq!(
                streamed.close_stream(input.iter().copied(), &spreads),
                expected
            );
            assert_eq!(streamed.parent, queued.parent);
            for split in 0..=input.len() {
                let mut prefix = make().prefix(&input[..split].iter().copied().collect());
                let resumed =
                    prefix
                        .as_mut()
                        .and_then(|p| match p.resume(&input.into(), &spreads) {
                            Ok(classes) => Some(classes),
                            Err(partial) => {
                                assert_eq!(partial.parent, queued.parent);
                                None
                            }
                        });
                assert_eq!(resumed.is_some(), success);
                if let Some(classes) = resumed {
                    assert_eq!(classes.parent, queued.parent);
                    assert_eq!(classes.product(5), queued.product(5));
                }
            }
            if success {
                assert_eq!(streamed.representative(2), 4);
                assert_eq!(streamed.representative(8), streamed.representative(9));
                assert_eq!(streamed.product(5), queued.product(5));
            }
        }
    }

    #[test]
    fn product_cycles_match_transitive_closure() {
        // All directed graphs on three products, including empty records,
        // cross edges to a sibling and self edges. Compute reachability
        // independently without following the shape traversal order.
        for mask in 0u16..512 {
            let mut paths: [u16; 3] = std::array::from_fn(|i| (mask >> (3 * i)) & 7);
            let products = paths
                .iter()
                .enumerate()
                .map(|(i, &bits)| {
                    let fields: Product<_> = (0..3)
                        .filter(|j| bits & (1 << j) != 0)
                        .map(|j| (Field::Index(j), j))
                        .collect();
                    (i, fields.into())
                })
                .collect();
            let graph = Classes::new(
                [None; 3].into_iter(),
                &products,
                &PortMap::default(),
                &PortMap::default(),
            );
            for k in 0..3 {
                for i in 0..3 {
                    if paths[i] & (1 << k) != 0 {
                        paths[i] |= paths[k];
                    }
                }
            }
            let cycle = (0..3).any(|i| paths[i] & (1 << i) != 0);
            assert_eq!(graph.acyclic().is_none(), cycle, "edges {mask:09b}");
        }
    }

    #[test]
    fn finished_list_chains_preserve_pending_outputs_and_fields() {
        // Only port 0 starts a walk. The first child ends at free port 1.
        // Four suspended frames fit inline, six require a larger path.
        for head in [5, 7] {
            let lists = (2..=head).map(|i| (i, i - 1)).collect();
            for product in [false, true] {
                for sibling in [0, head] {
                    let mut ports = [None; 8];
                    let mut fields = PortMap::default();
                    if product {
                        fields.insert(
                            0,
                            [(Field::Index(0), head), (Field::Index(1), sibling)].into(),
                        );
                    } else {
                        ports[0] = Some(Arrow {
                            input: head,
                            output: sibling,
                            latent: 0,
                        });
                    }
                    let graph =
                        Classes::new(ports.into_iter(), &fields, &lists, &PortMap::default());
                    // The sibling either closes a cycle or shares the finished list.
                    assert_eq!(
                        graph.acyclic().is_none(),
                        sibling == 0,
                        "head={head}, product={product}, sibling={sibling}"
                    );
                }
            }
        }
    }

    #[test]
    fn nested_products_resume_after_the_input_and_output_of_an_arrow() {
        // Both product cursors are suspended above the arrow. Its input
        // visits a shared list, then its output or either cursor can
        // supply the only edge back to the outer product.
        for (output, inner, outer) in [(3, 3, 3), (0, 3, 3), (3, 0, 3), (3, 3, 0)] {
            let fields = |a, b| [(Field::Index(0), a), (Field::Index(1), b)].into();
            let products = [(0, fields(1, outer)), (1, fields(2, inner))]
                .into_iter()
                .collect();
            let arrow = Arrow {
                input: 3,
                output,
                latent: 0,
            };
            let graph = Classes::new(
                [None, None, Some(arrow), None, None].into_iter(),
                &products,
                &[(3, 4)].into_iter().collect(),
                &PortMap::default(),
            );
            assert_eq!(
                graph.acyclic().is_some(),
                output != 0 && inner != 0 && outer != 0
            );
        }
    }

    #[test]
    fn deep_shared_arrow_chains_finish_without_recursion() {
        let depth = 20_000;
        let mut graph = Classes::new(
            (0..=depth).map(|i| {
                (i < depth).then_some(Arrow {
                    input: i + 1,
                    output: i + 1,
                    latent: 0,
                })
            }),
            &PortMap::default(),
            &PortMap::default(),
            &PortMap::default(),
        );
        assert_eq!(graph.acyclic(), Some(()));
        assert_eq!(graph.close([(depth, 0)].into(), &BTreeMap::new()), None);
    }

    #[test]
    fn shared_children_and_collapsed_cycles_use_the_representative() {
        // An arrow points twice to a list, which points to a record.
        // Unify through aliases, leaving the old arrow on a non-root.
        let arrow = Arrow {
            input: 1,
            output: 2,
            latent: 0,
        };
        let mut graph = Classes::new(
            [Some(arrow), None, None, None, None, None].into_iter(),
            &[(3, [(Field::Index(0), 4)].into())].into_iter().collect(),
            &[(2, 3)].into_iter().collect(),
            &PortMap::default(),
        );
        assert_eq!(
            graph.close([(5, 0), (1, 2)].into(), &BTreeMap::new()),
            Some(())
        );
        assert_eq!(graph.close([(4, 5)].into(), &BTreeMap::new()), None);
    }

    #[test]
    fn shared_leaves_and_cycles_across_inline_storage_boundaries() {
        for n in [1, 16, 17, 32, 33] {
            let mut graph = Classes::new(
                (0..=n).map(|_| None),
                &PortMap::default(),
                &(0..n).map(|i| (i, n)).collect(),
                &PortMap::default(),
            );
            assert_eq!(graph.acyclic(), Some(()));
            // The same leaf now aliases a head, forming a self-loop.
            assert_eq!(graph.close([(n, 0)].into(), &BTreeMap::new()), None);
        }
    }

    #[test]
    fn conflicting_heads_on_one_port_survive_aliasing() {
        for edges in [vec![], vec![(0, 1)], vec![(1, 0)]] {
            let mut graph = Classes::new(
                [None, None, None].into_iter(),
                &[(0, Default::default())].into_iter().collect(),
                &[(0, 2)].into_iter().collect(),
                &PortMap::default(),
            );
            assert_eq!(graph.close(edges.into(), &BTreeMap::new()), None);
        }
    }

    #[test]
    fn even_an_empty_product_conflicts_with_a_list() {
        let mut graph = Classes::new(
            [None, None, None].into_iter(),
            &[(0, Default::default())].into_iter().collect(),
            &[(1, 2)].into_iter().collect(),
            &PortMap::default(),
        );
        assert_eq!(graph.close([(1, 0)].into(), &BTreeMap::new()), None);
    }
}

#[cfg(test)]
mod slot_tests {
    use super::*;

    #[test]
    fn free_roots_and_high_indices_use_disjoint_words() {
        assert_eq!(std::mem::size_of::<Cell>(), std::mem::size_of::<usize>());
        assert_eq!(Cell::FREE.parent(), None);
        assert_eq!(Cell::FREE.slot(), None);
        for i in [0, 1, 2, Cell::LINK / 2, Cell::LINK - 2] {
            assert_eq!(Cell::link(i).parent(), Some(i));
            assert_eq!(Cell::known(i).parent(), None);
            assert_eq!(Cell::known(i).slot(), Some(i));
        }
        assert_eq!(Cell::link(Cell::LINK - 1).parent(), Some(Cell::LINK - 1));
    }

    #[test]
    fn ascending_chains_detect_back_edges_across_both_walk_buffers() {
        for n in [4, 5, 6, 127, 128, 129, 1024] {
            // Seed in ascending order so the very first walk suspends
            // exactly n - 1 frames before unwinding along the whole chain.
            let mut graph = Classes::seeded(
                Arrows {
                    len: n + 1,
                    entries: &[],
                },
                &PortMap::default(),
                (0..n).map(|i| (i, i + 1)),
                &PortMap::default(),
            );
            assert!(graph.acyclic().is_some());
            assert!(graph.close([(n, 0)].into(), &BTreeMap::new()).is_none());
        }
    }

    #[test]
    fn descending_heads_need_no_start_until_a_leaf_is_identified() {
        assert!(size_of::<Slot>() <= size_of::<Shape<Option<usize>>>());
        // Arrows get slots before lists. Port order, not slot order,
        // certifies the chain 3 -> 2 -> 1 -> 0.
        let arrow = Arrow {
            input: 2,
            output: 2,
            latent: 0,
        };
        let seed = Classes::new(
            [None, None, None, Some(arrow)].into_iter(),
            &PortMap::default(),
            &[(2, 1), (1, 0)].into_iter().collect(),
            &PortMap::default(),
        );
        assert!(!seed.shape.iter().any(Slot::starts_walk));
        assert!(seed.acyclic().is_some());
        for edge in [(0, 3), (3, 0)] {
            let mut graph = seed.clone();
            assert!(graph.close([edge].into(), &BTreeMap::new()).is_none());
            assert_eq!(graph.shape.iter().filter(|s| s.starts_walk()).count(), 1);
        }
    }

    #[test]
    fn spread_can_close_a_cycle_through_an_initially_empty_product() {
        let products = [
            (0, Default::default()),
            (1, [(product::Field::Name("x".into()), 0)].into()),
        ]
        .into_iter()
        .collect();
        let mut g = Classes::new(
            [None; 2].into_iter(),
            &products,
            &PortMap::default(),
            &PortMap::default(),
        );
        assert!(g.acyclic().is_some());
        let spreads = [(
            0,
            product::Spread {
                tail: 1,
                fixed: Default::default(),
            },
        )]
        .into();
        assert!(g.close(VecDeque::new(), &spreads).is_none());
    }

    // A separate dense oracle. Union is a relabeling of the whole
    // partition. Repeatedly equate all pairs of children in a class.
    fn relabel(classes: &mut [usize; 4], a: usize, b: usize) {
        let (x, y) = (classes[a], classes[b]);
        for c in classes {
            if *c == y {
                *c = x;
            }
        }
    }

    fn dense(children: &[Option<usize>; 4], eq: [(usize, usize); 2]) -> ([usize; 4], bool) {
        let mut sets = [0, 1, 2, 3];
        for (a, b) in eq {
            relabel(&mut sets, a, b);
        }
        loop {
            let old = sets;
            for a in 0..4 {
                for b in 0..a {
                    if sets[a] == sets[b]
                        && let (Some(i), Some(j)) = (children[a], children[b])
                    {
                        relabel(&mut sets, i, j);
                    }
                }
            }
            if sets == old {
                break;
            }
        }
        let mut next = [None; 4];
        for (i, x) in children.iter().enumerate() {
            if let Some(j) = x {
                next[sets[i]] = Some(sets[*j]);
            }
        }
        // Four successive edges in a four-vertex graph force a cycle.
        let cycle = (0..4).any(|i| (0..4).try_fold(i, |k, _| next[k]).is_some());
        (sets, cycle)
    }

    #[test]
    fn cycles_and_unresolved_targets_agree_with_dense_closure_across_two_waves() {
        // No-op and every directed pair, including the orientation
        // where a live slot moves to a previously free parent.
        let mut pairs = vec![(0, 0)];
        pairs.extend((0..4).flat_map(|i| (0..4).filter(move |&j| j != i).map(move |j| (i, j))));
        for input in 0..5usize.pow(4) {
            let children =
                std::array::from_fn(|i| (input / 5usize.pow(i as u32) % 5).checked_sub(1));
            let lists = children
                .iter()
                .enumerate()
                .filter_map(|(i, x)| Some((i, (*x)?)))
                .collect();
            let seed = Classes::new(
                [None; 4].into_iter(),
                &PortMap::default(),
                &lists,
                &PortMap::default(),
            );
            assert_eq!(seed.shape.len(), lists.len());
            for &first in &pairs {
                for &second in &pairs {
                    let (sets, cycle) = dense(&children, [first, second]);
                    let mut forest = seed.clone();
                    forest.begin_readers([first].into_iter()).unwrap();
                    forest
                        .close_readers(&mut [second].into(), |_, _, _| {})
                        .unwrap();
                    forest.compress();
                    assert_eq!(
                        forest.acyclic().is_none(),
                        cycle,
                        "{children:?} {first:?} {second:?}"
                    );
                    // The full walk uses every live constructor as a start.
                    for head in &mut forest.shape {
                        head.mark();
                    }
                    assert_eq!(forest.acyclic().is_none(), cycle);
                    for i in 0..4 {
                        let mut seen = None;
                        for j in 0..4 {
                            let same = sets[i] == sets[j];
                            assert_eq!(forest.representative(i) == forest.representative(j), same);
                            if same && let Some(child) = children[j] {
                                seen = Some(sets[child]);
                            }
                        }
                        assert_eq!(forest.list(i).map(|child| sets[child]), seen);
                        assert_eq!(forest.unstructured(i), seen.is_none());
                    }
                }
            }
        }
    }

    #[test]
    fn a_self_equation_leaves_a_free_root_in_place() {
        let seed = Classes::new(
            [None; 130].into_iter(),
            &PortMap::default(),
            &PortMap::default(),
            &PortMap::default(),
        );
        let edges = (1..130).flat_map(|i| [(i, i - 1), (i - 1, i), (i, i)]);
        let done = seed.with_leaf_edges(edges).unwrap();
        assert!(done.shape.is_empty());
        assert!((0..130).all(|i| done.representative(i) == 129 && done.unstructured(i)));
        assert!(done.acyclic().is_some());
    }
}
