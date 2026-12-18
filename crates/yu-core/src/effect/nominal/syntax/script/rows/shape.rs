//! Acyclic value skeletons. Unite only the shape of related ports.
//! Their scalar bounds and effect variables remain directional.
use super::graph::{Arrow, Id, PortMap};
use super::{Head, Product, TREE_LIMIT, product};
use std::collections::{BTreeMap, HashMap, VecDeque};

// Every port has at most one structural head. Store its tag at the
// representative and keep variable-size payloads in compact side tables.
#[derive(Clone, Copy)]
enum Shape {
    Unknown,
    Arrow(Arrow),
    List(Id),
    Product(usize),
    Variant(usize),
    Conflict,
}

pub(super) struct Classes {
    parent: Vec<Id>,
    shape: Vec<Shape>,
    products: Vec<Product<Id>>,
    variants: Vec<(Head, Id)>,
}

impl Classes {
    pub fn new(
        shapes: impl Iterator<Item = Option<Arrow>>,
        products: &PortMap<Product<Id>>,
        lists: &PortMap<Id>,
        variants: &PortMap<(Head, Id)>,
    ) -> Self {
        let mut shape: Vec<_> = shapes
            .map(|a| a.map_or(Shape::Unknown, Shape::Arrow))
            .collect();
        let mut install = |i: Id, head| {
            shape[i] = match shape[i] {
                Shape::Unknown => head,
                _ => Shape::Conflict,
            };
        };
        for (&i, &child) in lists {
            install(i, Shape::List(child));
        }
        let mut fields = Vec::with_capacity(products.len());
        for (&i, p) in products {
            install(i, Shape::Product(fields.len()));
            fields.push(p.clone());
        }
        let mut heads = Vec::with_capacity(variants.len());
        for (&i, v) in variants {
            install(i, Shape::Variant(heads.len()));
            heads.push(v.clone());
        }
        Self {
            parent: (0..shape.len()).collect(),
            shape,
            products: fields,
            variants: heads,
        }
    }

    pub fn len(&self) -> usize {
        self.parent.len()
    }

    fn root(&mut self, mut i: Id) -> Id {
        while self.parent[i] != i {
            self.parent[i] = self.parent[self.parent[i]];
            i = self.parent[i];
        }
        i
    }

    pub fn representative(&self, i: Id) -> Id {
        self.parent[i]
    }

    pub fn arrow(&self, i: Id) -> Option<Arrow> {
        match self.shape[self.parent[i]] {
            Shape::Arrow(a) => Some(a),
            _ => None,
        }
    }

    fn product_index(&self, i: Id) -> Option<usize> {
        match self.shape[self.parent[i]] {
            Shape::Product(slot) => Some(slot),
            _ => None,
        }
    }

    pub fn product(&self, i: Id) -> Option<&Product<Id>> {
        Some(&self.products[self.product_index(i)?])
    }

    pub fn list(&self, i: Id) -> Option<Id> {
        match self.shape[self.parent[i]] {
            Shape::List(child) => Some(child),
            _ => None,
        }
    }

    pub fn variant(&self, i: Id) -> Option<&(Head, Id)> {
        match self.shape[self.parent[i]] {
            Shape::Variant(slot) => Some(&self.variants[slot]),
            _ => None,
        }
    }

    pub fn close(
        &mut self,
        mut work: VecDeque<(Id, Id)>,
        spreads: &BTreeMap<Id, product::Spread<Id>>,
    ) -> Option<()> {
        let mut left = TREE_LIMIT;
        loop {
            self.unite(&mut work)?;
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
        self.acyclic()
    }

    fn relay(
        &mut self,
        spreads: &BTreeMap<Id, product::Spread<Id>>,
        work: &mut VecDeque<(Id, Id)>,
        left: &mut usize,
    ) -> Option<()> {
        let mut links = HashMap::<_, Vec<_>>::new();
        for (&result, s) in spreads {
            let a = self.parent[result];
            let b = self.parent[s.tail];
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
        while let Some((a, key, i)) = todo.pop() {
            for &(b, fixed) in &links[&a] {
                if fixed.contains(&key) {
                    continue;
                }
                let slot = self.product_index(b)?;
                let fields = &mut self.products[slot];
                if let Some(&j) = fields.get(&key) {
                    if self.parent[i] != self.parent[j] {
                        work.push_back((i, j));
                    }
                } else {
                    *left = left.checked_sub(1)?;
                    fields.insert(key.clone(), i);
                    todo.push((b, key.clone(), i));
                }
            }
        }
        Some(())
    }

    fn unite(&mut self, work: &mut VecDeque<(Id, Id)>) -> Option<()> {
        while let Some((x, y)) = work.pop_front() {
            let (x, y) = (self.root(x), self.root(y));
            if x == y {
                continue;
            }
            self.parent[y] = x;
            match (self.shape[x], self.shape[y]) {
                (Shape::Unknown, head) => self.shape[x] = head,
                (_, Shape::Unknown) => (),
                (Shape::Arrow(a), Shape::Arrow(b)) => {
                    work.push_back((a.input, b.input));
                    work.push_back((a.output, b.output));
                }
                (Shape::List(a), Shape::List(b)) => work.push_back((a, b)),
                (Shape::Variant(a), Shape::Variant(b)) => {
                    let (other, left) = &self.variants[a];
                    let (head, right) = &self.variants[b];
                    if head.owner != other.owner {
                        return None;
                    }
                    work.push_back((*left, *right));
                }
                (Shape::Product(a), Shape::Product(b)) => {
                    let right = std::mem::take(&mut self.products[b]);
                    let left = &mut self.products[a];
                    if product::tuple(left) != product::tuple(&right)
                        || product::tuple(left) && left.len() != right.len()
                    {
                        return None;
                    }
                    for (key, v) in right {
                        if let Some(&u) = left.get(&key) {
                            work.push_back((u, v));
                        } else {
                            left.insert(key, v);
                        }
                    }
                }
                _ => return None,
            }
            self.shape[y] = Shape::Unknown;
        }
        for i in 0..self.len() {
            self.parent[i] = self.root(i);
        }
        Some(())
    }

    fn children(&self, i: Id, mut visit: impl FnMut(Id)) {
        match self.shape[i] {
            Shape::Arrow(a) => {
                visit(a.input);
                visit(a.output);
            }
            Shape::List(k) => visit(k),
            Shape::Variant(slot) => visit(self.variants[slot].1),
            Shape::Product(slot) => self.products[slot].values().copied().for_each(visit),
            Shape::Unknown | Shape::Conflict => (),
        }
    }

    fn acyclic(&self) -> Option<()> {
        // Non-roots were cleared during union. Count each occurrence
        // of a shared child, including repeated fields.
        let mut degree = vec![0usize; self.len()];
        for (i, head) in self.shape.iter().enumerate() {
            match head {
                Shape::Conflict => return None,
                Shape::Unknown => continue,
                _ => self.children(i, |k| degree[self.parent[k]] += 1),
            }
        }
        let has_children = |i| !matches!(self.shape[i], Shape::Unknown);
        let mut stack: Vec<_> = (0..self.len())
            .filter(|&i| has_children(i) && degree[i] == 0)
            .collect();
        while let Some(i) = stack.pop() {
            self.children(i, |k| {
                let j = self.parent[k];
                degree[j] -= 1;
                if degree[j] == 0 && has_children(j) {
                    stack.push(j);
                }
            });
        }
        degree.iter().all(|&n| n == 0).then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use product::Field;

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
    fn conflicting_heads_on_one_port_survive_aliasing() {
        for edges in [vec![], vec![(0, 1)], vec![(1, 0)]] {
            let mut graph = Classes::new(
                [None, None, None].into_iter(),
                &[(0, Product::new())].into_iter().collect(),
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
            &[(0, Product::new())].into_iter().collect(),
            &[(1, 2)].into_iter().collect(),
            &PortMap::default(),
        );
        assert_eq!(graph.close([(1, 0)].into(), &BTreeMap::new()), None);
    }
}
