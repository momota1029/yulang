//! §4b. Keep constructor flow directional, even though element centers
//! are linked both ways. In particular a list consumer does not erase
//! an array producer's independent capabilities.
use super::super::super::dense::Function;
use super::*;

mod heads;
pub(super) use heads::Occurrence;

#[derive(Clone)]
pub(super) struct SequenceCell {
    id: Id,
    slot: usize,
    site: Node,
    supplied_list: bool,
}

impl Graph {
    pub(in super::super) fn sequence(&mut self, item: Id, provided: bool, kind: Container) -> Id {
        let id = self.list(item, provided);
        self.containers.insert(id, kind);
        id
    }

    // A captured location was already initialized at its written
    // type. Like a local initializer it supplies a sequence. Keep the
    // original required view and share its exact item center, so an
    // indexed write is checked in the reverse direction as well.
    pub(in super::super) fn supply_stored_sequence(&mut self, id: Id) {
        if let Some(item) = self.list_center(id) {
            let value = self.sequence(item, true, self.family(id));
            self.flow(value, id);
        }
    }

    // An index requires the sequence interface. It never supplies
    // a whole list to the location that contains the sequence.
    pub(in super::super) fn indexed_sequence(&mut self, item: Id) -> Id {
        let receiver = self.port();
        self.bind_indexed(receiver, item, false);
        receiver
    }

    pub(in super::super) fn bind_indexed(&mut self, id: Id, item: Id, provided: bool) {
        self.insert_list(id, item);
        self.list_sites.insert(id, provided);
        self.sequence_consumers.insert(id);
        self.open_sequence_head(id);
    }

    pub(in super::super) fn open_sequence_head(&mut self, id: Id) {
        self.indexed_inputs.entry(id).or_default();
    }

    pub(in super::super) fn set_container(&mut self, id: Id, ty: &Node) {
        if let Some(item) = self.list_center(id) {
            // SequenceHole.fresh_cap. A hole under option tags leaves
            // the payload open. Keep each tag as a separate demand.
            // A named type variable still identifies a shared center.
            let mut payload = item;
            for _ in 0..self.variants.len() {
                let Some(child) = self.option_payload(payload) else {
                    break;
                };
                payload = child;
            }
            if !self.unconstrained(payload)
                || !ty.descendants().any(|node| {
                    node.kind() == K::TypeExpression
                        && super::super::super::product::open_argument(&node) == Some(None)
                })
            {
                self.ports[item].item_origin = ItemOrigin::Declaration;
            }
        }
        let kind = match identifier(ty).as_deref() {
            Ok("array") => Container::Array,
            Ok("vec") => Container::Vector,
            Ok("mat") => Container::Matrix,
            _ => Container::List,
        };
        self.containers.insert(id, kind);
    }

    pub(in super::super) fn pin_array(&mut self, id: Id, item: Bound, provided: bool) {
        self.pin_list(id, item, provided);
        self.containers.insert(id, Container::Array);
    }

    // §4b.1, §6.3. A closed associated output has a fixed element
    // center and a directional constructor boundary on both sides.
    pub(in super::super) fn sequence_output(
        &mut self,
        kind: Container,
        base: Base,
        provided: bool,
    ) -> Id {
        let id = self.port();
        self.pin_list(id, Bound::scalar(base), provided);
        self.containers.insert(id, kind);
        id
    }

    pub(in super::super) fn sequence_cell(&mut self, id: Id, slot: usize, site: &Node) {
        self.sequence_cells.push(SequenceCell {
            id,
            slot,
            site: site.clone(),
            supplied_list: false,
        });
    }

    pub(in super::super) fn publish_sequence_cells(
        &mut self,
        uses: &mut super::super::super::arrays::Uses,
    ) {
        for cell in self.sequence_cells.drain(..) {
            uses.observe(
                cell.slot,
                cell.site,
                cell.supplied_list,
                self.ports[cell.id].sequence.required(),
            );
        }
    }

    pub(super) fn family(&self, id: Id) -> Container {
        self.containers.get(&id).copied().unwrap_or(Container::List)
    }

    pub(in super::super) fn numeric(&mut self, f: Function) -> Id {
        let row = self.row();

        match f {
            Function::Vec | Function::Mat => {
                let center = self.port();
                let matrix = matches!(f, Function::Mat);
                let input = if matrix {
                    // Read each row through the sequence interface. The
                    // outer invariant element may itself be an array.
                    let row = self.list(center, false);
                    self.containers.remove(&row);
                    self.sequence_consumers.insert(row);
                    row
                } else {
                    center
                };
                let source = self.list(input, false);
                let result = self.sequence(
                    center,
                    true,
                    if matrix {
                        Container::Matrix
                    } else {
                        Container::Vector
                    },
                );
                self.arrow(source, result, row)
            }
            Function::Dot => {
                let center = self.port();
                let scalar = self.literal(Bound::scalar(Base::Int));
                self.flow(center, scalar);
                let a = self.sequence(center, false, Container::Vector);
                let b = self.sequence(center, false, Container::Vector);
                let next = self.row();
                let tail = self.arrow(b, scalar, next);
                self.arrow(a, tail, row)
            }
            Function::QrUpdate => {
                let mut table = |provided| {
                    let item = self.port();
                    self.pin_list(item, Bound::scalar(Base::Float), provided);
                    self.list(item, provided)
                };
                let state = table(false);
                let input = table(false);
                let output = table(true);
                let next = self.row();
                let tail = self.arrow(input, output, next);
                self.arrow(state, tail, row)
            }
            Function::Right(_) | Function::QrRows(_) => unreachable!("runtime partial application"),
        }
    }

    pub(super) fn numeric_elements(&self) -> bool {
        self.containers
            .iter()
            .filter(|(_, k)| k.numeric())
            .all(|(i, _)| {
                let Some(center) = self.list_center(*i) else {
                    return false;
                };
                let numeric = |b: Bound| {
                    !b.unit && !b.range && b.scalars.is_subtype_of(Union::atom(Base::Float))
                };
                self.leaf(center)
                    && numeric(self.ports[center].lower)
                    && self.ports[center].upper.is_none_or(numeric)
            })
    }

    pub(in super::super) fn has_dense_operations(&self) -> bool {
        !self.dense_ops.is_empty() && self.containers.values().any(|k| k.numeric())
    }

    // Resolve the two input roles before lowering to scalar arithmetic.
    // Matrix × vector has different input heads. It must not unify them.
    pub(super) fn prepare_dense(&mut self) -> bool {
        if !self.has_dense_operations() {
            return true;
        }
        // Addition and subtraction preserve both heads. Multiplication
        // preserves the right head and requires a matrix on the left.
        // Propagate each known head once, including result annotations.
        let products: PortSet = self
            .dense_ops
            .iter()
            .filter_map(|&(_, _, c, op)| (op == Arithmetic::Mul).then_some(c))
            .collect();
        let mut adjacent = PortMap::<Vec<Id>>::default();
        for &(s, t) in &self.pending {
            if !products.contains(&t) {
                adjacent.entry(t).or_default().push(s);
                adjacent.entry(s).or_default().push(t);
            }
        }
        for &(_, right, out, op) in &self.dense_ops {
            if op == Arithmetic::Mul {
                adjacent.entry(right).or_default().push(out);
                adjacent.entry(out).or_default().push(right);
            }
        }
        let mut known = PortMap::default();
        let mut todo: Vec<_> = self
            .containers
            .iter()
            .filter_map(|(&i, &k)| k.numeric().then_some((i, k)))
            .collect();
        while let Some((i, k)) = todo.pop() {
            if let Some(old) = known.insert(i, k) {
                if old != k {
                    return false;
                }
                continue;
            }
            if self.containers.get(&i).is_some_and(|&t| t != k) {
                return false;
            }
            todo.extend(adjacent.get(&i).into_iter().flatten().map(|&j| (j, k)));
        }
        let mut replaced = PortSet::default();
        for (a, b, c, op) in std::mem::take(&mut self.dense_ops) {
            let left = known.get(&a).copied();
            let Some(right) = known.get(&b).copied().or(left) else {
                self.dense_ops.push((a, b, c, op));
                continue;
            };
            let kind = match op {
                Arithmetic::Add | Arithmetic::Sub => right,
                Arithmetic::Mul if left.is_none_or(|k| k == Container::Matrix) => Container::Matrix,
                _ => return false,
            };
            let item = self.port();

            let x = self.sequence(item, false, kind);
            let y = self.sequence(item, false, right);
            self.flow(a, x);
            self.flow(b, y);
            let result = if op == Arithmetic::Mul {
                let result = self.literal(Bound::scalar(Base::Int));
                self.flow(item, result);
                result
            } else {
                item
            };
            self.bind_list(c, result, true);
            self.containers.insert(c, right);
            replaced.insert(c);
        }
        self.pending.retain(|&(_, t)| !replaced.contains(&t));
        self.operators.retain(|(c, ..)| !replaced.contains(c));
        true
    }

    // Centers::finish equates invariant elements, not their containers.
    // On each indexed component a list producer fixes its successors to
    // list. An array demand fixes its predecessors to array (§4b.1).
    // All other receivers stay open, including a singleton in a wrapper.
    fn indexed_transfers(&mut self, edges: &[(Id, Id)]) {
        let centers: PortSet = self
            .indexed_inputs
            .keys()
            .filter_map(|id| self.list_center(*id))
            .collect();
        self.indexed_inputs.clear();
        if centers.is_empty() {
            return;
        }
        let mut work = Vec::new();
        for &id in self.list_heads.values() {
            let center = self.list_center(id).unwrap();
            if centers.contains(&center) {
                self.indexed_inputs.entry(id).or_default();
                if let Some(&kind @ (Container::List | Container::Array)) = self.containers.get(&id)
                {
                    work.push((id, kind));
                }
            }
        }
        let mut after = PortMap::<ProductLinks>::default();
        for &(from, to) in edges {
            if let Some(inputs) = self.indexed_inputs.get_mut(&to) {
                inputs.push(from);
                if !work.is_empty() {
                    after.entry(from).or_default().push(to);
                }
            }
        }
        while let Some((id, kind)) = work.pop() {
            let Some(inputs) = self.indexed_inputs.remove(&id) else {
                continue;
            };
            let next = if kind == Container::Array {
                inputs
            } else {
                after.remove(&id).unwrap_or_default()
            };
            work.extend(next.into_iter().map(|j| (j, kind)));
        }
    }
}

#[test]
fn only_a_consumer_can_require_the_array_head() {
    use Container::{Array, List, Literal};
    // All directed graphs on three distinct positions. Enumerate
    // concrete solutions independently of the two worklists.
    let edges = [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)];
    for seeds in 0..64 {
        let kinds = [0, 1, 2]
            .map(|i| [None, Some(Array), Some(List), Some(Literal)][(seeds >> (2 * i)) & 3]);
        for mask in 0..64 {
            let links: Vec<_> = edges
                .iter()
                .enumerate()
                .filter_map(|(bit, &pair)| (mask & (1 << bit) != 0).then_some(pair))
                .collect();
            let mut g = Graph::default();
            for kind in kinds {
                let id = g.port();
                if let Some(k) = kind {
                    g.containers.insert(id, k);
                }
            }
            // Also model each port as the contents of a reference.
            // A length or spread consumes it through the list interface.
            let mut refs = g.clone();
            let item = refs.port();
            for i in 0..3 {
                refs.open_sequence_head(i);
                refs.insert_list(i, item);
                refs.sequence_consumers.insert(i);
            }
            let solutions: Vec<_> = (0..8)
                .filter(|&bits| {
                    let head = |i: usize| if bits & (1 << i) == 0 { Array } else { List };
                    kinds.iter().enumerate().all(|(i, &k)| match k {
                        None | Some(Literal) => true,
                        Some(expected) => expected == head(i),
                    }) && links
                        .iter()
                        .all(|&(i, j)| head(i) == Array || head(j) == List)
                })
                .collect();
            assert_eq!(
                refs.resolve_families(links.clone(), Vec::new()),
                !solutions.is_empty(),
                "reference {kinds:?} {mask}"
            );
            assert_eq!(
                g.resolve_families(links, Vec::new()),
                !solutions.is_empty(),
                "{kinds:?} {mask}"
            );
            if !solutions.is_empty() {
                for i in 0..3 {
                    let forced = solutions.iter().all(|&bits| bits & (1 << i) == 0);
                    assert_eq!(
                        g.ports[i].sequence.required(),
                        forced,
                        "{kinds:?} {mask} {i}"
                    );
                    // ReferenceHeads.at_iff. Publish a variable exactly
                    // when both choices extend to a complete solution.
                    let can_array = solutions.iter().any(|bits| bits & (1 << i) == 0);
                    assert_eq!(
                        refs.indexed_inputs.contains_key(&i),
                        can_array && !forced,
                        "reference {kinds:?} {mask} {i}"
                    );
                }
            }
        }
    }
}

#[test]
fn numeric_heads_cross_joins_in_both_directions_but_reject_sequence_consumers() {
    for kind in [Container::Vector, Container::Matrix] {
        let mut graph = Graph::default();
        for _ in 0..6 {
            graph.port();
        }
        graph.containers.insert(0, kind);
        let edges = vec![(0, 1), (2, 1), (2, 3), (2, 4), (0, 1), (4, 2)];
        let mut receiver = graph.clone();
        receiver.sequence_consumers.insert(3);
        assert!(!receiver.resolve_families(edges.clone(), Vec::new()));
        assert!(graph.resolve_families(edges, Vec::new()));
        for i in 0..5 {
            assert_eq!(graph.containers.get(&i), Some(&kind));
            assert!(!graph.ports[i].sequence.required());
        }
        assert!(!graph.containers.contains_key(&5));
    }
}
