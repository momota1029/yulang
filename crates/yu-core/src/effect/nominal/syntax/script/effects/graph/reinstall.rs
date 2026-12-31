//! Fresh.ScriptReinstall. A reinstated continuation that cannot enter
//! another operation arm runs its raw suffix and the return clauses.
//! Summarize that sequence at each call, keeping return addresses local.
use super::*;

pub(in super::super) struct Reinstall {
    handled: HashSet<usize>,
    queries: Option<Residuals>,
    returns: Option<Rc<[Occurrence]>>,
}

#[derive(Clone)]
pub(in super::super) struct Suffix {
    pub bare: Rc<[Occurrence]>,
    pub wrapped: Option<Rc<[Occurrence]>>,
}

impl Reinstall {
    pub(in super::super) fn new(
        spec: &Template,
        owner: usize,
        steps: &[Step],
        action: &mut [Occurrence],
        routes: &HashMap<usize, Routes>,
    ) -> Self {
        let handled: HashSet<_> = spec.arms.operations.iter().map(|(op, _, _)| *op).collect();
        let queue = spec.queue.as_ref().map(|q| q.operation);
        // A resume can only start at a visible request for one of
        // these operations. A total cut is a subset of the same sites.
        // Sort even when all requests will escape to the outer handler.
        action.sort_by_key(|q| q.pc);
        let hit = action.iter().any(|q| {
            (handled.contains(&q.operation) || queue == Some(q.operation))
                && !q.hidden.contains(&owner)
        });
        Self {
            handled,
            queries: hit.then(|| Residuals::new(Graph::build(owner, steps, routes))),
            returns: None,
        }
    }

    pub(in super::super) fn publish_returns(
        &mut self,
        yield_pc: usize,
        steps: &[Step],
        routes: &HashMap<usize, Routes>,
        values: &[Occurrence],
    ) {
        if !values.is_empty() {
            let mut returns = values.to_vec();
            let graph = Graph::build(yield_pc, steps, routes);
            Origin::publish(Rc::new(graph), &mut returns);
            self.returns = Some(returns.into());
        }
    }

    pub(in super::super) fn suffix(&mut self, action: &[Occurrence], op: usize) -> Suffix {
        let (bare, reenters) = match &mut self.queries {
            Some(queries) => {
                let owner = queries.graph.owner;
                let bare = queries.residual(action, op, owner);
                let reenters = bare
                    .iter()
                    .any(|q| self.handled.contains(&q.operation) && !q.hidden.contains(&owner));
                (bare, reenters)
            }
            None => (Rc::from([]), false),
        };
        // Return clauses remain visible even if there is no bare suffix.
        let wrapped = (!reenters).then(|| self.join(&bare));
        Suffix { bare, wrapped }
    }

    pub(in super::super) fn record_suspended(
        &self,
        steps: &[Step],
        action: &[Occurrence],
        covered: &HashSet<usize>,
        routes: &mut Routes,
    ) {
        if let Some(queries) = &self.queries {
            queries
                .graph
                .record_suspended(steps, action, covered, routes);
        }
    }

    fn join(&self, bare: &Rc<[Occurrence]>) -> Rc<[Occurrence]> {
        let Some(returns) = &self.returns else {
            return bare.clone();
        };
        if bare.is_empty() {
            return returns.clone();
        }
        let graph = Graph {
            owner: 0,
            end: 2,
            edges: Edges::rows(vec![smallvec::smallvec![1], Successors::new()]),
            gates: HashMap::new(),
            suspended: HashSet::new(),
        };
        let mut sequence = Vec::with_capacity(bare.len() + returns.len());
        for (pc, row) in [bare, returns].into_iter().enumerate() {
            sequence.extend(row.iter().cloned().map(|mut q| {
                q.pc = pc;
                q
            }));
        }
        Origin::publish(Rc::new(graph), &mut sequence);
        sequence.into()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn request(operation: usize, pc: usize) -> Occurrence {
        Occurrence {
            assumed_by: None,
            packet: None,
            ports: Default::default(),
            operation,
            hidden: Arc::from([]),
            protected: Arc::from([]),
            pc,
            before: Before::Empty,
            origin: None,
            site: Node::new_root(rowan::GreenNode::new(K::Root.into(), [])),
        }
    }

    #[test]
    fn a_miss_keeps_the_visible_order_and_the_wrapped_return() {
        let arm = catalog::Arm {
            pattern: None,
            guard: None,
            body: catalog::Body::User(request(0, 0).site),
        };
        let mut spec = Template {
            argument_row: None,
            position: None,
            definition: None,
            queue: None,
            parameters: Default::default(),
            wrap: None,
            ty: None,
            result: None,
            arms: Rc::new(catalog::Arms {
                values: Vec::new(),
                operations: vec![(7, arm, "k".into())],
            }),
        };
        let mut sends = [request(9, 3), request(7, 1), request(8, 1)];
        sends[1].hidden = Arc::from([0]);
        let steps = [0, 1, 2, 3, 4, 5].map(Step::Eval);
        let routes = HashMap::new();
        let mut plan = Reinstall::new(&spec, 0, &steps[..4], &mut sends, &routes);
        assert!(plan.queries.is_none());
        assert_eq!(sends.each_ref().map(|s| s.operation), [7, 8, 9]);
        plan.publish_returns(4, &steps, &routes, &[request(11, 5)]);
        let suffix = plan.suffix(&sends, 7);
        assert!(suffix.bare.is_empty());
        let wrapped = suffix.wrapped.unwrap();
        assert_eq!(wrapped.len(), 1);
        assert_eq!(wrapped[0].operation, 11);

        // A queue can ask for a suffix even without a named continuation.
        spec.queue = Some(queue::Entry {
            function: "loop".into(),
            queue: "q".into(),
            operation: 9,
        });
        let queued = Reinstall::new(&spec, 0, &steps[..4], &mut sends, &routes);
        assert!(queued.queries.is_some());

        spec.queue = None;
        sends[0].hidden = Arc::from([4]);
        let mut visible = Reinstall::new(&spec, 0, &steps[..4], &mut sends, &routes);
        assert!(visible.queries.is_some());
        let suffix = visible.suffix(&sends, 7);
        assert_eq!(suffix.bare.len(), 1);
        assert_eq!(suffix.bare[0].operation, 9);
    }
}
