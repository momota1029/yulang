//! DispatchMap.{get_iff,faithful,work}. Attach a representation to a
//! scalar occurrence after solving. The selected branch supplies the data,
//! while the common type supplies the key used by later dictionaries.
use super::*;

#[cfg(test)]
mod observations;

// DispatchRepresentation.get_iff and InstantiatedDispatch.read_iff.
// A producer in the body and a producer provided by the caller each
// supply independent lower and upper bits. A missing hit does not imply
// that it is safe to discard the exclusion bit for future calls.
#[derive(Debug)]
struct Marks {
    hit: Vec<bool>,
    excluded: Vec<bool>,
}

#[derive(Debug)]
struct Table {
    wide: Marks,
    rational: Marks,
}

fn transpose(g: &Graph) -> Vec<Vec<Id>> {
    let mut after = vec![Vec::new(); g.ports.len()];
    for (to, port) in g.ports.iter().enumerate() {
        for &from in &port.before {
            after[from].push(to);
        }
    }
    after
}

impl Table {
    fn build(g: &Graph, after: &[Vec<Id>]) -> Self {
        let table = Self::propagate(after, |i| {
            let cap = g.ports[i].lower;
            let least = g
                .assumed
                .alternatives
                .get(i)
                .copied()
                .flatten()
                .unwrap_or(cap);
            (least, cap)
        });
        table
    }

    fn propagate(after: &[Vec<Id>], bounds: impl Fn(Id) -> (Bound, Bound)) -> Self {
        let mut work = Vec::new();
        let mut collect = |base: Base| {
            let mut hit = vec![false; after.len()];
            let mut excluded = vec![false; after.len()];
            let ceiling = Bound::scalar(base);
            for i in 0..after.len() {
                if bounds(i).0.scalars.downward().contains(base) {
                    work.push(i);
                }
            }
            mark(after, &mut hit, &mut work);
            for i in 0..after.len() {
                if bounds(i).1.join(ceiling) != ceiling {
                    work.push(i);
                }
            }
            mark(after, &mut excluded, &mut work);
            Marks { hit, excluded }
        };
        Self {
            wide: collect(Base::Float),
            rational: collect(Base::Rat),
        }
    }

    fn get(&self, i: Id) -> Option<Base> {
        self.read(self, i)
    }

    fn read(&self, incoming: &Table, i: Id) -> Option<Base> {
        let accept =
            |s: &Marks, d: &Marks| (s.hit[i] || d.hit[i]) && !s.excluded[i] && !d.excluded[i];
        if accept(&self.wide, &incoming.wide) {
            Some(Base::Float)
        } else if accept(&self.rational, &incoming.rational) {
            Some(Base::Rat)
        } else {
            None
        }
    }
}

// SccProjection.Broadcast.fromTranspose, with the seed list already on
// the stack. A port contributes its outgoing edges once per predicate.
fn mark(after: &[Vec<Id>], bits: &mut [bool], work: &mut Vec<Id>) {
    while let Some(i) = work.pop() {
        if !std::mem::replace(&mut bits[i], true) {
            work.extend_from_slice(&after[i]);
        }
    }
}

impl Graph {
    // The formal port, not just the particular value that arrived,
    // determines which instance of a shared callback must be entered.
    pub(in super::super) fn argument_site(&mut self, callee: Id, argument: &Node) {
        if let Some(arrow) = self.ports[callee].arrow {
            self.representation_site(arrow.input, argument);
        }
    }

    pub(in super::super) fn representation_site(&mut self, i: Id, n: &Node) {
        self.representation_sites.push((i, n.clone()));
    }

    pub(in super::super) fn prepare_dispatch(&mut self, open: bool) -> Option<Arc<Cache>> {
        let sites = std::mem::take(&mut self.representation_sites);
        if sites.is_empty() {
            return None;
        }
        let has_wide = self
            .ports
            .iter()
            .any(|p| p.lower.scalars.contains(Base::Rat) || p.lower.scalars.contains(Base::Float));
        if !open && !has_wide {
            #[cfg(test)]
            observations::record(self, None);
            return None;
        }
        let after = transpose(self);
        let base = Table::build(self, &after);
        #[cfg(test)]
        let snapshot = observations::record(self, Some(&base));
        if has_wide {
            self.inner_representations.extend(
                sites
                    .iter()
                    .filter_map(|(i, n)| Some((n.clone(), base.get(*i)?))),
            );
        }
        open.then(|| {
            Arc::new(Cache {
                after,
                #[cfg(test)]
                snapshot,
                base,
                has_wide,
                sites: sites
                    .into_iter()
                    .map(|(i, n)| (Site::new(&n, 0), i))
                    .collect(),
            })
        })
    }

    pub(in super::super) fn take_representations(&mut self) -> Vec<(Node, Base)> {
        self.prepare_dispatch(false);
        std::mem::take(&mut self.inner_representations)
    }
}

// Use offsets relative to the definition when a cached scheme is moved.
// Different nested postfix tails can have the same head position.
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
struct Site(i64, u32, K);

fn offset(n: &Node) -> i64 {
    i64::from(u32::from(n.text_range().start()))
}

impl Site {
    fn new(n: &Node, delta: i64) -> Self {
        Site(offset(n) + delta, n.text_range().len().into(), n.kind())
    }
}

#[derive(Debug)]
pub(in super::super) struct Cache {
    after: Vec<Vec<Id>>,
    #[cfg(test)]
    snapshot: Option<String>,
    base: Table,
    has_wide: bool,
    sites: HashMap<Site, Id>,
}

#[derive(Debug, Clone)]
pub(in super::super) struct Bindings {
    cache: Arc<Cache>,
    body: i64,
    inputs: Box<[(String, Id)]>,
}

pub(in super::super::super) struct Instance {
    cache: Arc<Cache>,
    delta: i64,
    incoming: Table,
}

impl Cache {
    pub(in super::super) fn bind(
        self: &Arc<Self>,
        f: &Definition,
        params: &HashMap<String, Id>,
    ) -> Option<Box<Bindings>> {
        (!params.is_empty()).then(|| {
            Box::new(Bindings {
                cache: self.clone(),
                body: offset(&f.body),
                inputs: params.iter().map(|(n, &i)| (n.clone(), i)).collect(),
            })
        })
    }
}

impl Scheme {
    pub(in super::super::super) fn specialize_dispatch(&self, f: &Definition, local: &mut Env) {
        let Some(s) = &self.dispatch else { return };
        let entries = || {
            s.inputs
                .iter()
                .filter_map(|(name, i)| Some((*i, local.get(name)?.upper_tag()?)))
        };
        // Without a wide source no new widening can be selected.
        if !s.cache.has_wide && !entries().any(|(_, b)| matches!(b, Base::Float | Base::Rat)) {
            #[cfg(test)]
            observations::instance(&s.cache, entries(), None);
            return;
        }
        let mut ports = vec![Bound::NEVER; s.cache.after.len()];
        for (i, b) in entries() {
            ports[i] = Bound::scalar(b).join(ports[i]);
        }
        let incoming = Table::propagate(&s.cache.after, |i| (ports[i], ports[i]));
        #[cfg(test)]
        observations::instance(&s.cache, entries(), Some(&incoming));
        local.representations = Some(Rc::new(Instance {
            cache: s.cache.clone(),
            incoming,
            delta: s.body - offset(&f.body),
        }));
    }
}

impl Instance {
    fn lookup(&self, node: &Node) -> Option<Option<Base>> {
        let i = *self.cache.sites.get(&Site::new(node, self.delta))?;
        Some(self.cache.base.read(&self.incoming, i))
    }
}

impl Driver<'_> {
    // A tag is an upper bound. Conversion stays lazy (Data::represented)
    // so a display of the unconverted payload keeps the original value.
    pub(in super::super::super) fn at_representation(
        &self,
        env: &Env,
        node: &Node,
        value: Data,
    ) -> Data {
        if self.representations.is_empty() && env.representations.is_none() {
            return value;
        }
        let Some(actual) = value.upper_tag() else {
            return value;
        };
        let selected = env
            .representations
            .as_ref()
            .and_then(|p| p.lookup(node))
            .unwrap_or_else(|| self.representations.get(node).copied());
        if let Some(b) = selected
            && b != actual
            && actual.below(b)
            && let Data::Scalar(_, e) | Data::Inferred(e, _) = value
        {
            Data::Inferred(e, Some(b))
        } else {
            value
        }
    }
}
