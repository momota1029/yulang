//! A row exports one slot per distinct interface, not one copy per path.
//! A route keeps the call position and the child's original slot. Several
//! routes can feed the same slot even after taking a shallow suffix.
use super::*;

mod slice;
use slice::Frame;

#[derive(Clone)]
pub(in super::super) struct Origin {
    row: Rc<Row>,
    pub(super) slot: usize,
}

struct Row {
    region: Rc<Graph>,
    routes: Vec<Route>,
    width: usize,
}

#[derive(Clone)]
struct Route {
    pc: usize,
    slot: usize,
    inner: Option<Origin>,
    prior: Before,
}

impl Route {
    fn new(slot: usize, q: &Occurrence) -> Self {
        Self {
            pc: q.pc,
            slot,
            inner: q.origin.clone(),
            prior: q.before.clone(),
        }
    }
}

impl Origin {
    // Nonrecursive callers can share a row even through a diamond.
    // Keep different type constraints in separate slots. The visibility
    // of a published procedure is established at each invocation.
    pub(in super::super) fn publish(region: Rc<Graph>, sends: &mut Vec<Occurrence>) {
        let Some(first) = sends.first() else { return };
        if sends.iter().all(|q| q.pc == first.pc)
            && !region.possible([first.pc])[first.pc - region.owner]
        {
            // A pure forwarder adds neither order nor multiplicity.
            return;
        }
        let routes = sends
            .iter()
            .enumerate()
            .map(|(i, q)| Route::new(i, q))
            .collect();
        *sends = Self::pack(region, sends, routes);
    }

    // Contract slots only when *all* their external observations agree.
    // This applies at both call and resume boundaries. Otherwise two
    // uses of k at every layer would double the next exported row.
    fn pack(region: Rc<Graph>, sends: &[Occurrence], mut routes: Vec<Route>) -> Vec<Occurrence> {
        if routes.is_empty() {
            return Vec::new();
        }
        let mut slots = HashMap::new();
        let mut remap = vec![None; sends.len()];
        for r in &routes {
            remap[r.slot] = Some(0);
        }
        let mut representatives = Vec::new();
        for (i, q) in sends.iter().enumerate() {
            if let Some(target) = &mut remap[i] {
                let key = (
                    q.operation,
                    q.packet,
                    q.ports,
                    q.hidden.as_ref(),
                    q.protected.as_ref(),
                    q.assumed_by,
                );
                *target = *slots.entry(key).or_insert_with(|| {
                    representatives.push(q);
                    representatives.len() - 1
                });
            }
        }
        for r in &mut routes {
            r.slot = remap[r.slot].unwrap();
        }
        let row = Rc::new(Row {
            region,
            routes,
            width: representatives.len(),
        });
        representatives
            .into_iter()
            .enumerate()
            .map(|(slot, q)| Occurrence {
                origin: Some(Self {
                    row: row.clone(),
                    slot,
                }),
                before: Before::Empty,
                ..q.clone()
            })
            .collect()
    }

    pub(super) fn suffix(
        graph: &Rc<Graph>,
        sends: &[Occurrence],
        op: usize,
        handler: usize,
        starts: &HashSet<usize>,
        live: &[bool],
    ) -> Rc<[Occurrence]> {
        let routes = Frame::new(
            op,
            sends.iter().enumerate().map(|(i, q)| Route::new(i, q)),
            |i| sends[i].operation == op && !sends[i].hidden.contains(&handler),
            |pc| starts.contains(&pc),
            |pc| live[pc - graph.owner],
            Some(graph),
        )
        .resolve(op);
        Self::pack(graph.clone(), sends, routes).into()
    }

    // Recursive components keep only the operation order. Here the
    // enclosing CFG has already been scanned by Graph::collapse.
    pub(super) fn following(
        sends: &[Occurrence],
        op: usize,
        active: impl Fn(usize) -> bool,
    ) -> Vec<bool> {
        let routes = Frame::new(
            op,
            sends.iter().enumerate().map(|(i, q)| Route::new(i, q)),
            |i| sends[i].operation == op,
            active,
            |_| false,
            None,
        )
        .resolve(op);
        let mut later = vec![false; sends.len()];
        for route in routes {
            later[route.slot] = true;
        }
        later
    }
}

struct Cut {
    row: Rc<Row>,
    kept: Vec<bool>,
}

impl Cut {
    fn new(region: Rc<Graph>, width: usize, routes: Vec<Route>) -> Self {
        let mut kept = vec![false; width];
        for r in &routes {
            kept[r.slot] = true;
        }
        Self {
            row: Rc::new(Row {
                region,
                routes,
                width,
            }),
            kept,
        }
    }
}
