//! Fresh.ScriptReinstall. A reinstated continuation that cannot enter
//! another operation arm runs its raw suffix and the return clauses.
//! Summarize that sequence at each call, keeping return addresses local.
use super::*;

pub(in super::super) struct Reinstall {
    handled: HashSet<usize>,
    returns: Rc<[Occurrence]>,
}

#[derive(Clone)]
pub(in super::super) struct Suffix {
    pub bare: Rc<[Occurrence]>,
    pub wrapped: Option<Rc<[Occurrence]>>,
}

impl Reinstall {
    pub(in super::super) fn new(
        spec: &Template,
        yield_pc: usize,
        steps: &[Step],
        routes: &HashMap<usize, Routes>,
        values: &[Occurrence],
    ) -> Self {
        let handled = spec.operations.iter().map(|(op, _, _)| *op).collect();
        let mut returns = values.to_vec();
        if !returns.is_empty() {
            let graph = Graph::build(yield_pc, steps, routes);
            Origin::publish(Rc::new(graph), &mut returns);
        }
        Self {
            handled,
            returns: returns.into(),
        }
    }

    pub(in super::super) fn suffix(
        &self,
        graph: &Rc<Graph>,
        action: &[Occurrence],
        op: usize,
    ) -> Suffix {
        let bare = graph.residual(action, op, graph.owner);
        let reenters = bare
            .iter()
            .any(|q| self.handled.contains(&q.operation) && !q.hidden.contains(&graph.owner));
        let wrapped = (!reenters).then(|| self.join(&bare));
        Suffix { bare, wrapped }
    }

    fn join(&self, bare: &Rc<[Occurrence]>) -> Rc<[Occurrence]> {
        if self.returns.is_empty() {
            return bare.clone();
        }
        if bare.is_empty() {
            return self.returns.clone();
        }
        let graph = Graph {
            owner: 0,
            end: 2,
            edges: Edges::rows(vec![smallvec::smallvec![1], Successors::new()]),
            gates: HashMap::new(),
            suspended: HashSet::new(),
        };
        let mut sequence = Vec::with_capacity(bare.len() + self.returns.len());
        for (pc, row) in [bare, &self.returns].into_iter().enumerate() {
            sequence.extend(row.iter().cloned().map(|mut q| {
                q.pc = pc;
                q
            }));
        }
        Origin::publish(Rc::new(graph), &mut sequence);
        sequence.into()
    }
}
