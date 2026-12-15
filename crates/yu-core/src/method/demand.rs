//! §6.3, Fresh.RoleDemand. Work on one scope at a time. Slot ids
//! already reflect external equalities. Identifications discovered
//! while grouping inputs and outputs feed back within the same call.
use std::collections::{BTreeMap, HashMap, HashSet};

mod fusion;

/// Variables at the outer level of the lower union and upper intersection
/// participate in grouping. Term slots are constraints only.
#[derive(Clone, Debug, Default, serde::Deserialize)]
#[serde(default)]
pub struct Bounds<S = u64> {
    pub center: S,
    pub lower: Vec<S>,
    pub upper: Vec<S>,
    pub lower_terms: Vec<S>,
    pub upper_terms: Vec<S>,
}

#[derive(Clone, Debug, serde::Deserialize)]
#[serde(bound(deserialize = "Bounds<S>: serde::Deserialize<'de>"))]
pub struct Demand<S = u64> {
    pub role: u64,
    pub inputs: Vec<Bounds<S>>,
    pub outputs: Vec<(u64, Bounds<S>)>,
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

/// The projection pass already owns its value bounds and needs only
/// the origin partition. Skip superclass expansion and constraint
/// materialization for that case. Preserve the first occurrence order.
#[cfg(feature = "syntax")]
pub(crate) fn origin_groups(items: &[Demand]) -> Vec<Vec<usize>> {
    if let Some(groups) = flat_groups(items) {
        return groups;
    }
    let requests: Vec<_> = items.iter().enumerate().map(|(i, d)| (i, d.role)).collect();
    let mut indices = vec![None; items.len()];
    let mut groups = Vec::new();
    for (i, root) in fusion::partition(&requests, items).into_iter().enumerate() {
        let index = *indices[root].get_or_insert_with(|| {
            groups.push(Vec::new());
            groups.len() - 1
        });
        groups[index].push(i);
    }
    groups
}

// A flat projection has one representative per input. A shared
// variable must always denote the same representative, and no output
// can feed another input. Then two requests share all input positions
// iff their keys agree. Joining them cannot enable another match.
// In particular n reads with the same two inputs need no n² pair table.
#[cfg(feature = "syntax")]
fn flat_groups(items: &[Demand]) -> Option<Vec<Vec<usize>>> {
    let mut owners = HashMap::new();
    let mut indices = HashMap::new();
    let mut groups = Vec::new();
    for (site, d) in items.iter().enumerate() {
        let mut key = |b: &Bounds| {
            let mut vars = b.lower.iter().chain(&b.upper);
            let rep = vars.next().copied().unwrap_or(b.center);
            if vars.next().is_some() {
                return None;
            }
            for v in b.vars() {
                if *owners.entry(v).or_insert(rep) != rep {
                    return None;
                }
            }
            Some(rep)
        };
        let k = match d.inputs.as_slice() {
            [x] => (d.role, key(x)?, None),
            [x, y] => (d.role, key(x)?, Some(key(y)?)),
            _ => return None,
        };
        let i = *indices.entry(k).or_insert_with(|| {
            groups.push(Vec::new());
            groups.len() - 1
        });
        groups[i].push(site);
    }
    if items.iter().any(|d| {
        d.outputs
            .iter()
            .any(|(_, b)| owners.contains_key(&b.center))
    }) {
        return None;
    }
    Some(groups)
}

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

impl<S> Demand<S> {
    /// Resolve every referenced center without changing input position,
    /// output name or the distinction between terms and variables.
    pub fn try_map<T, E>(self, mut slot: impl FnMut(S) -> Result<T, E>) -> Result<Demand<T>, E> {
        let mut bounds = |b: Bounds<S>| -> Result<Bounds<T>, E> {
            Ok(Bounds {
                center: slot(b.center)?,
                lower: b
                    .lower
                    .into_iter()
                    .map(&mut slot)
                    .collect::<Result<_, _>>()?,
                upper: b
                    .upper
                    .into_iter()
                    .map(&mut slot)
                    .collect::<Result<_, _>>()?,
                lower_terms: b
                    .lower_terms
                    .into_iter()
                    .map(&mut slot)
                    .collect::<Result<_, _>>()?,
                upper_terms: b
                    .upper_terms
                    .into_iter()
                    .map(&mut slot)
                    .collect::<Result<_, _>>()?,
            })
        };
        Ok(Demand {
            role: self.role,
            inputs: self
                .inputs
                .into_iter()
                .map(&mut bounds)
                .collect::<Result<_, _>>()?,
            outputs: self
                .outputs
                .into_iter()
                .map(|(k, b)| Ok((k, bounds(b)?)))
                .collect::<Result<_, E>>()?,
        })
    }
}

impl<S> Bounds<S> {
    pub fn at(center: S) -> Self {
        Self {
            center,
            lower: vec![],
            upper: vec![],
            lower_terms: vec![],
            upper_terms: vec![],
        }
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

#[cfg(all(test, feature = "syntax"))]
mod tests {
    use super::*;

    #[test]
    fn flat_projection_agrees_with_full_fusion_and_detects_feedback() {
        let mut ds = Vec::new();
        for i in 0..80 {
            let x = Bounds {
                lower: vec![i % 3],
                ..Bounds::at(100 + 2 * i)
            };
            let y = Bounds {
                upper: vec![5 + i % 2],
                ..Bounds::at(101 + 2 * i)
            };
            ds.push(Demand {
                role: i % 5,
                inputs: if i % 7 == 0 { vec![x] } else { vec![x, y] },
                outputs: vec![(0, Bounds::at(300 + i))],
            });
        }
        let full = |ds: &[Demand]| {
            Requirements::default()
                .group(ds)
                .into_iter()
                .map(|g| g.origins)
                .collect::<Vec<_>>()
        };
        assert_eq!(flat_groups(&ds).unwrap(), full(&ds));
        ds[1].inputs[1].lower.push(300);
        assert_eq!(flat_groups(&ds), None);
        assert_eq!(origin_groups(&ds), full(&ds));
        ds[1].inputs[1].upper.clear();
        assert_eq!(flat_groups(&ds), None);
        assert_eq!(origin_groups(&ds), full(&ds));
    }
}
