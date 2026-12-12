//! Component-local centers are dense. Exported even slots denote
//! captures (zero denotes the offered arrow), odd slots private centers.
//! An imported scheme allocates a new private namespace for every call.

use std::collections::HashMap;

use super::lower::{Group, arrow};
use crate::interval::{
    Term::{self, Hole},
    projection::{self, Bounds},
};

#[derive(Default)]
pub(super) struct Captures {
    pub names: Vec<u64>,
    id: HashMap<u64, u64>,
}

impl Captures {
    pub fn new(names: &[u64]) -> Self {
        let mut out = Self::default();
        for &n in names {
            out.id.entry(n).or_insert_with(|| {
                out.names.push(n);
                out.names.len() as u64 - 1
            });
        }
        out
    }
}

#[derive(Default)]
struct Scope {
    local: HashMap<u64, u64>,
    count: u64,
}

impl Scope {
    fn fresh(&mut self) -> u64 {
        let id = self.count;
        self.count += 1;
        id
    }

    fn slot(&mut self, name: u64) -> u64 {
        if let Some(&id) = self.local.get(&name) {
            return id;
        }
        let id = self.fresh();
        self.local.insert(name, id);
        id
    }
}

#[derive(Default)]
pub(super) struct View {
    scope: Scope,
    bounds: Bounds,
}

impl View {
    pub fn build(
        group: &Group,
        ids: &[usize],
        index: &[usize],
        saved: &[Option<Bounds>],
        captures: &Captures,
    ) -> Self {
        let mut view = View::default();
        for &i in ids {
            view.bounds
                .extend(rename(&group.bounds[i], |x| view.scope.slot(x)));
            for call in &group.calls[i] {
                let j = call.target;
                if index[i] != index[j] && saved[j].is_none() {
                    continue;
                }
                let arg = call.arg.rename(&mut |x| view.scope.slot(x));
                let out = Hole(view.scope.slot(call.result));
                let requested = arrow(arg, out);
                if index[i] == index[j] {
                    let input = group.params[j].rename(&mut |x| view.scope.slot(x));
                    let local = arrow(input, Hole(view.scope.slot(group.names[j])));
                    view.bounds.push((local, requested));
                } else if let Some(scheme) = &saved[j] {
                    view.demand(scheme, requested, captures);
                }
            }
        }
        view
    }

    fn demand(&mut self, scheme: &Bounds, requested: Term, captures: &Captures) {
        let mut instance = HashMap::new();
        let offer = self.scope.fresh();
        self.bounds.extend(rename(scheme, |x| match x {
            0 => offer,
            x if x % 2 == 0 => self.scope.slot(captures.names[(x / 2 - 1) as usize]),
            _ => *instance.entry(x).or_insert_with(|| self.scope.fresh()),
        }));
        // Keep the two existential endpoints of Scc.demand distinct.
        let request = self.scope.fresh();
        point(&mut self.bounds, request, requested);
        self.bounds.push((Hole(offer), Hole(request)));
    }

    pub fn heads(&self) -> HashMap<u64, std::collections::HashSet<&str>> {
        let mut heads = projection::heads(&self.bounds);
        self.scope
            .local
            .iter()
            .filter_map(|(&slot, dense)| Some((slot, heads.remove(dense)?)))
            .collect()
    }

    pub fn save(
        mut self,
        group: &Group,
        ids: &[usize],
        saved: &mut [Option<Bounds>],
        captures: &Captures,
    ) -> Option<()> {
        let table = projection::generalize(&self.bounds)?;
        let mut offers = Vec::with_capacity(ids.len());
        // An unconstrained parameter may not occur anywhere in the bounds.
        for &i in ids {
            let arg = group.params[i].rename(&mut |x| self.scope.slot(x));
            offers.push(arrow(arg, Hole(self.scope.slot(group.names[i]))));
        }
        let shared: HashMap<_, _> = self
            .scope
            .local
            .iter()
            .filter_map(|(name, &id)| Some((id, 2 * (captures.id.get(name)? + 1))))
            .collect();
        let mut project = |x| shared.get(&x).copied().unwrap_or(2 * x + 1);
        let projected: Bounds = rename(&table, project).collect();
        for (&i, ty) in ids.iter().zip(offers) {
            let mut scheme = Vec::with_capacity(2 + projected.len());
            point(&mut scheme, 0, ty.rename(&mut project));
            scheme.extend_from_slice(&projected);
            saved[i] = Some(scheme);
        }
        Some(())
    }
}

/// The leading slot is hidden even for functions that have no clients.
/// All captures refer to one shared environment across components.
pub(super) fn required(schemes: &[Option<Bounds>]) -> Bounds {
    let mut out = Vec::new();
    let mut next = 1;
    for scheme in schemes.iter().flatten() {
        let mut local = HashMap::new();
        out.extend(rename(scheme, |i| {
            if i != 0 && i % 2 == 0 {
                i - 2
            } else {
                *local.entry(i).or_insert_with(|| {
                    let id = next;
                    next += 2;
                    id
                })
            }
        }));
    }
    out
}

fn point(bounds: &mut Bounds, i: u64, t: Term) {
    bounds.extend([(Hole(i), t.clone()), (t, Hole(i))]);
}

fn rename<'a>(
    cs: &'a Bounds,
    mut f: impl FnMut(u64) -> u64 + 'a,
) -> impl Iterator<Item = (Term, Term)> + 'a {
    cs.iter()
        .map(move |(a, b)| (a.rename(&mut f), b.rename(&mut f)))
}

impl Term {
    fn rename(&self, f: &mut impl FnMut(u64) -> u64) -> Self {
        match self {
            Self::Hole(i) => Self::Hole(f(*i)),
            Self::Atom(b) => Self::Atom(*b),
            Self::Any => Self::Any,
            Self::Field(k, a) => Self::Field(k.clone(), Box::new(a.rename(f))),
            Self::Arr(a, b) => Self::Arr(Box::new(a.rename(f)), Box::new(b.rename(f))),
        }
    }
}
