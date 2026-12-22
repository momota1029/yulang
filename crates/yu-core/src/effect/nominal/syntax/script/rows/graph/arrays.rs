//! §4b. Keep constructor flow directional, even though element centers
//! are linked both ways. In particular a list consumer does not erase
//! an array producer's independent capabilities.
use super::super::super::dense::Function;
use super::*;

impl Graph {
    pub(in super::super) fn sequence(&mut self, item: Id, provided: bool, kind: Container) -> Id {
        let id = self.list(item, provided);
        self.containers.insert(id, kind);
        id
    }

    pub(in super::super) fn set_container(&mut self, id: Id, ty: &Node) {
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
                let Some(&center) = self.lists.get(i) else {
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

    pub(super) fn has_dense_operations(&self) -> bool {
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

    pub(super) fn resolve_families(&mut self, edges: Vec<(Id, Id)>) -> bool {
        if self.containers.values().all(|k| *k == Container::List) {
            return true;
        }
        let mut after = PortMap::<Vec<Id>>::default();
        let mut before = PortMap::<Vec<Id>>::default();
        // Numeric heads are unrelated to every other constructor.
        // Equality propagates across both sides of a branch join.
        let mut numeric = self
            .containers
            .iter()
            .filter_map(|(&i, k)| k.numeric().then_some(i))
            .collect::<Vec<_>>();
        for (a, b) in edges {
            after.entry(a).or_default().push(b);
            before.entry(b).or_default().push(a);
        }
        while let Some(i) = numeric.pop() {
            let k = self.containers[&i];
            for &j in before.get(&i).into_iter().chain(after.get(&i)).flatten() {
                match self.containers.insert(j, k) {
                    Some(old) if old != k => return false,
                    None => numeric.push(j),
                    _ => (),
                }
            }
        }
        // A literal contributes a lower bound. Reopening its head
        // during handler routing must not manufacture an array demand.
        let mut required = self.containers.clone();
        required.retain(|_, k| *k != Container::Literal);
        for &source in &self.sequence_consumers {
            if required.entry(source).or_insert(Container::List).numeric() {
                return false;
            }
        }
        // A negative occurrence with no lower bound inherits the
        // narrowest requested interface, independently of worklist order.
        let mut todo = required.keys().copied().collect::<Vec<_>>();
        while let Some(b) = todo.pop() {
            let need = required[&b].head();
            for &a in before.get(&b).into_iter().flatten() {
                if let Some(&old) = required.get(&a) {
                    if need.accepts(old) {
                        continue;
                    }
                    if self
                        .containers
                        .get(&a)
                        .is_some_and(|k| *k != Container::Literal)
                        || !old.accepts(need)
                    {
                        return false;
                    }
                }
                required.insert(a, need);
                todo.push(a);
            }
        }
        let mut resolved = self.containers.clone();
        // An open parameter joined with a literal must still accept lists.
        // Only an actual downstream requirement can narrow that parameter.
        for a in self.ports.iter().filter_map(|p| p.arrow.map(|a| a.input)) {
            if self.sequence_consumers.contains(&a)
                || (after.contains_key(&a)
                    && (!before.contains_key(&a) || required.get(&a) == Some(&Container::List)))
            {
                resolved
                    .entry(a)
                    .or_insert_with(|| required.get(&a).copied().unwrap_or(Container::List));
            }
        }
        let mut todo = resolved.keys().copied().collect::<Vec<_>>();
        while let Some(a) = todo.pop() {
            let src = resolved[&a];
            for &b in after.get(&a).into_iter().flatten() {
                if let Some(&required) = self.containers.get(&b)
                    && required != Container::Literal
                {
                    if !required.accepts(src) {
                        return false;
                    }
                    continue;
                }
                let joined = match resolved.get(&b).copied() {
                    None => src,
                    Some(old) => {
                        let Some(joined) = old.join(src) else {
                            return false;
                        };
                        if joined == old {
                            continue;
                        }
                        joined
                    }
                };
                if resolved.insert(b, joined) != Some(joined) {
                    todo.push(b)
                }
            }
        }
        for (a, need) in required {
            self.ports[a].array_required = need == Container::Array;
            if !need.accepts(*resolved.entry(a).or_insert(need)) {
                return false;
            }
        }
        self.containers = resolved;
        true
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
                g.resolve_families(links),
                !solutions.is_empty(),
                "{kinds:?} {mask}"
            );
            if !solutions.is_empty() {
                for i in 0..3 {
                    let forced = solutions.iter().all(|&bits| bits & (1 << i) == 0);
                    assert_eq!(g.ports[i].array_required, forced, "{kinds:?} {mask} {i}");
                }
            }
        }
    }
}
