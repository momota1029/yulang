//! A bare resume puts all the remaining sends at one instruction. Keep
//! their old coordinates so the next handler can restrict the graph to
//! *remaining* sites before computing a second suffix (ScriptSuffix.exact).
use super::*;

pub(in super::super) struct Origin {
    region: Rc<Graph>,
    leaf: usize,
    pc: usize,
    inner: Option<Rc<Origin>>,
}

struct Region<'a> {
    graph: &'a Graph,
    sites: Vec<(usize, usize, Option<&'a Origin>)>,
}

#[derive(Default)]
struct Traversal<'a> {
    pending: Vec<Region<'a>>,
    groups: HashMap<usize, usize>,
}

impl<'a> Traversal<'a> {
    fn descend(&mut self, index: usize, pc: usize, old: &'a Origin) {
        let group = *self.groups.entry(pc).or_insert_with(|| {
            self.pending.push(Region {
                graph: &old.region,
                sites: Vec::new(),
            });
            self.pending.len() - 1
        });
        let target = &mut self.pending[group];
        debug_assert!(std::ptr::eq(target.graph, old.region.as_ref()));
        target.sites.push((index, old.pc, old.inner.as_deref()));
    }
}

impl Origin {
    pub(super) fn save(region: &Rc<Graph>, q: &Occurrence) -> Self {
        Self {
            region: region.clone(),
            leaf: Self::leaf(q),
            pc: q.pc,
            inner: q.origin.clone(),
        }
    }

    fn leaf(q: &Occurrence) -> usize {
        q.origin.as_ref().map_or(q.pc, |o| o.leaf)
    }

    // For a nonrecursive call retain distinct send sites. Repeated
    // expansion of one leaf through a diamond would enumerate paths.
    // At such joins use the finite component summary instead.
    pub(in super::super) fn preserve(region: Rc<Graph>, sends: &mut [Occurrence]) -> bool {
        let Some(first) = sends.first() else {
            return true;
        };
        if sends.iter().all(|q| q.pc == first.pc) {
            // Pure forwarding needs no new layer unless the site loops.
            return !region.successors([first.pc])[first.pc - region.owner];
        }
        let mut seen = HashSet::new();
        if !sends
            .iter()
            .all(|q| seen.insert((Self::leaf(q), q.operation, q.packet, q.ports)))
        {
            return false;
        }
        for q in sends {
            q.origin = Some(Rc::new(Self::save(&region, q)));
        }
        true
    }

    // Never seed the traversal from a previously consumed site.
    // Distinct calls to the same continuation have different outer PCs.
    pub(super) fn following(
        sends: &[Occurrence],
        op: usize,
        owner: Option<usize>,
        active: impl Fn(usize) -> bool,
    ) -> Vec<bool> {
        let visible = |i: usize| {
            let q = &sends[i];
            q.operation == op && !owner.is_some_and(|h| q.hidden.contains(&h))
        };
        let mut later = vec![false; sends.len()];
        // Most sites represent individual sends. Only a collapsed
        // resumption or procedure needs to visit an earlier graph.
        let mut visit = Traversal::default();
        for (i, q) in sends.iter().enumerate() {
            if active(q.pc) {
                match q.origin.as_deref() {
                    Some(origin) => visit.descend(i, q.pc, origin),
                    None => later[i] = q.before.has(op),
                }
            }
        }
        while let Some(Region { graph, sites }) = visit.pending.pop() {
            let starts: HashSet<_> = sites
                .iter()
                .filter(|(i, _, _)| visible(*i))
                .map(|(_, pc, _)| *pc)
                .collect();
            if starts.is_empty() {
                continue;
            }
            let live = graph.successors(starts.iter().copied());
            visit.groups.clear();
            for (i, pc, origin) in sites {
                later[i] |= live[pc - graph.owner];
                if starts.contains(&pc) {
                    match origin {
                        Some(inner) => visit.descend(i, pc, inner),
                        None => later[i] |= sends[i].before.has(op),
                    }
                }
            }
        }
        later
    }
}
