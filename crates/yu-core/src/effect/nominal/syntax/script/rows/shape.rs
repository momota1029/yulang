//! Acyclic value skeletons. Unite only the shape of related ports.
//! Their scalar bounds and effect variables remain directional.
use super::graph::{Arrow, Id};
use super::{Head, Product, TREE_LIMIT, product};
use std::collections::{BTreeMap, HashMap, VecDeque};

pub(super) struct Classes {
    parent: Vec<Id>,
    shape: Vec<Option<Arrow>>,
    products: HashMap<Id, Product<Id>>,
    lists: HashMap<Id, Id>,
    variants: HashMap<Id, (Head, Id)>,
}

impl Classes {
    pub fn new(
        shapes: impl Iterator<Item = Option<Arrow>>,
        products: &HashMap<Id, Product<Id>>,
        lists: &HashMap<Id, Id>,
        variants: &HashMap<Id, (Head, Id)>,
    ) -> Self {
        let shape: Vec<_> = shapes.collect();
        Self {
            parent: (0..shape.len()).collect(),
            shape,
            products: products.clone(),
            lists: lists.clone(),
            variants: variants.clone(),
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
        self.shape[self.parent[i]]
    }

    pub fn product(&self, i: Id) -> Option<&Product<Id>> {
        self.products.get(&self.parent[i])
    }

    pub fn list(&self, i: Id) -> Option<Id> {
        self.lists.get(&self.parent[i]).copied()
    }

    pub fn variant(&self, i: Id) -> Option<&(Head, Id)> {
        self.variants.get(&self.parent[i])
    }

    fn children(&self, i: Id) -> impl Iterator<Item = Id> + '_ {
        self.shape[i]
            .into_iter()
            .flat_map(|a| [a.input, a.output])
            .chain(self.lists.get(&i).copied())
            .chain(self.variants.get(&i).map(|v| v.1))
            .chain(
                self.products
                    .get(&i)
                    .into_iter()
                    .flat_map(|p| p.values().copied()),
            )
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
            for (field, &child) in &self.products[&a] {
                todo.push((a, field.clone(), child));
            }
        }
        while let Some((a, key, i)) = todo.pop() {
            for &(b, fixed) in &links[&a] {
                if fixed.contains(&key) {
                    continue;
                }
                let fields = self.products.get_mut(&b)?;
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
                (Some(a), Some(b)) => {
                    work.push_back((a.input, b.input));
                    work.push_back((a.output, b.output));
                }
                (None, b) => self.shape[x] = b,
                _ => {}
            }
            if let Some(right) = self.lists.remove(&y) {
                if let Some(&left) = self.lists.get(&x) {
                    work.push_back((left, right));
                } else {
                    self.lists.insert(x, right);
                }
            }
            if let Some((head, right)) = self.variants.remove(&y) {
                if let Some((other, left)) = self.variants.get(&x) {
                    if head.owner != other.owner {
                        return None;
                    }
                    work.push_back((*left, right));
                } else {
                    self.variants.insert(x, (head, right));
                }
            }
            if let Some(right) = self.products.remove(&y) {
                if let Some(left) = self.products.get_mut(&x) {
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
                } else {
                    self.products.insert(x, right);
                }
            }
        }
        for i in 0..self.len() {
            self.parent[i] = self.root(i);
        }
        Some(())
    }

    fn acyclic(&self) -> Option<()> {
        // Kahn's algorithm also handles shared function types without
        // walking all paths in their tree expansion.
        let mut degree = vec![0; self.len()];
        for i in 0..self.len() {
            if self.parent[i] == i {
                let product = self.products.contains_key(&i);
                let arrow = self.shape[i].is_some();
                let list = self.lists.contains_key(&i);
                if (arrow && product)
                    || ((arrow || product) && list)
                    || ((arrow || product || list) && self.variants.contains_key(&i))
                {
                    return None;
                }
                for k in self.children(i) {
                    degree[self.parent[k]] += 1;
                }
            }
        }
        let mut stack: Vec<_> = (0..self.len())
            .filter(|&i| self.parent[i] == i && degree[i] == 0)
            .collect();
        while let Some(i) = stack.pop() {
            for k in self.children(i) {
                let j = self.parent[k];
                degree[j] -= 1;
                if degree[j] == 0 {
                    stack.push(j);
                }
            }
        }
        degree.iter().all(|&n| n == 0).then_some(())
    }
}
