//! §6.3, Fresh.RoleDemand. Work on one scope at a time. Slot ids
//! already reflect known equalities. A caller that discovers more
//! equalities presents the new representatives on the next pass.
use std::collections::{BTreeMap, HashMap, HashSet};

mod fusion;

/// Variables at the outer level of the lower union and upper intersection
/// participate in grouping. Term slots are constraints only.
#[derive(Clone, Debug, Default, serde::Deserialize)]
#[serde(default)]
pub struct Bounds {
    pub center: u64,
    pub lower: Vec<u64>,
    pub upper: Vec<u64>,
    pub lower_terms: Vec<u64>,
    pub upper_terms: Vec<u64>,
}

#[derive(Clone, Debug, serde::Deserialize)]
pub struct Demand {
    pub role: u64,
    pub inputs: Vec<Bounds>,
    pub outputs: Vec<(u64, Bounds)>,
}

/// Keep the source order independently of the union-find representative.
/// Each pair in constraints means source <= destination.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Group {
    pub role: u64,
    pub origins: Vec<usize>,
    pub inputs: Vec<u64>,
    pub outputs: BTreeMap<u64, u64>,
    pub constraints: Vec<(u64, u64)>,
}

/// Edges preserve every unnamed argument, in position order. An edge
/// R -> S means a use of R requires S. Named outputs stay with R.
#[derive(Default)]
pub struct Requirements(HashMap<u64, Vec<u64>>);

impl Requirements {
    pub fn require(&mut self, role: u64, needs: u64) {
        self.0.entry(role).or_default().push(needs);
    }

    pub fn reachable(&self, role: u64) -> Vec<u64> {
        let mut todo = vec![role];
        if !self.0.contains_key(&role) {
            return todo;
        }
        let mut seen = HashSet::from([role]);
        let mut next = 0;
        while next < todo.len() {
            if let Some(children) = self.0.get(&todo[next]) {
                todo.extend(children.iter().copied().filter(|x| seen.insert(*x)));
            }
            next += 1;
        }
        todo
    }

    /// Index failures for a fixed visibility scope, once per distinct head
    /// with a local implementation. The caller checks the root itself.
    /// See Fresh.Effect.Branch.Method.Mixed.Catalog.reverse_exact.
    pub fn blocked<H: Copy + Eq + std::hash::Hash>(
        &self,
        heads: impl IntoIterator<Item = H>,
        mut unique: impl FnMut(u64, H) -> bool,
    ) -> HashSet<(u64, H)> {
        let mut blocked = HashSet::new();
        if self.0.is_empty() {
            return blocked;
        }
        let mut users: HashMap<u64, Vec<u64>> = HashMap::new();
        for (&role, needs) in &self.0 {
            for &s in needs {
                users.entry(s).or_default().push(role);
            }
        }
        let mut todo = Vec::new();
        for head in heads.into_iter().collect::<HashSet<_>>() {
            for &s in users.keys() {
                if !unique(s, head) {
                    blocked.insert((s, head));
                    todo.push(s);
                }
            }
            while let Some(s) = todo.pop() {
                if let Some(parents) = users.get(&s) {
                    todo.extend(
                        parents
                            .iter()
                            .copied()
                            .filter(|&p| blocked.insert((p, head))),
                    );
                }
            }
        }
        blocked
    }

    /// Partition before asking for implementations. Group constraints can
    /// be fed back to the interval solver even for blocked requests.
    pub fn group(&self, items: &[Demand]) -> Vec<Group> {
        let mut reached = HashMap::new();
        let mut requests = Vec::new();
        for (site, d) in items.iter().enumerate() {
            let roles = reached
                .entry(d.role)
                .or_insert_with(|| self.reachable(d.role));
            for &r in roles.iter() {
                requests.push((site, r));
            }
        }
        let parents = fusion::partition(&requests, items);
        let mut indices = vec![None; requests.len()];
        let mut groups = Vec::new();
        for ((site, role), root) in requests.into_iter().zip(parents) {
            let d = &items[site];
            let index = *indices[root].get_or_insert_with(|| {
                let index = groups.len();
                groups.push(Group {
                    role,
                    origins: vec![],
                    inputs: d.inputs.iter().map(|b| b.center).collect(),
                    outputs: BTreeMap::new(),
                    constraints: vec![],
                });
                index
            });
            let g = &mut groups[index];
            g.origins.push(site);
            for (b, &pivot) in d.inputs.iter().zip(&g.inputs) {
                b.link(pivot, &mut g.constraints);
            }
            if role == d.role {
                for (name, b) in &d.outputs {
                    let pivot = *g.outputs.entry(*name).or_insert(b.center);
                    b.link(pivot, &mut g.constraints);
                }
            }
        }
        groups
    }
}

impl Bounds {
    fn vars(&self) -> impl Iterator<Item = u64> + '_ {
        std::iter::once(self.center).chain(self.lower.iter().chain(&self.upper).copied())
    }

    fn link(&self, pivot: u64, edges: &mut Vec<(u64, u64)>) {
        if self.center != pivot {
            edges.extend([(pivot, self.center), (self.center, pivot)]);
        }
        edges.extend(
            self.lower
                .iter()
                .chain(&self.lower_terms)
                .map(|&x| (x, pivot)),
        );
        edges.extend(
            self.upper
                .iter()
                .chain(&self.upper_terms)
                .map(|&x| (pivot, x)),
        );
    }
}
