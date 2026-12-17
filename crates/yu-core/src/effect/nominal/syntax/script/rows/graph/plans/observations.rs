//! Graph::project_region, including the early exit when no consumer is needed.
use super::super::super::computation::observations::{chain, grant, graph};
use super::*;
use crate::recursive::branch::handlers::observations::REPORT;

#[derive(Default)]
pub(super) struct Region {
    visited: Vec<Id>,
    eligible: Option<Vec<Id>>,
    pub(super) origin: Option<super::super::computation::observations::Origin>,
}

impl Region {
    pub(super) fn begin(&mut self, visited: &[Id]) {
        self.visited.clear();
        self.eligible = None;
        if REPORT.with_borrow(Option::is_some) {
            self.visited.extend_from_slice(visited);
        }
    }

    pub(super) fn restrict(&mut self, b: &Boundary, g: &Graph) {
        if self.visited.is_empty() {
            return;
        }
        let mut ids: Vec<_> = b
            .consumers
            .keys()
            .chain(g.handled.keys())
            .copied()
            .collect();
        ids.sort_unstable();
        ids.dedup();
        self.eligible = Some(ids);
    }
}

#[derive(Default)]
pub(super) struct Trace {
    consumers: Vec<(Id, Option<Id>)>,
    cuts: Vec<Id>,
    walks: Vec<Vec<Id>>,
}

impl Trace {
    pub(super) fn candidate(&mut self, at: Id, receiver: Option<Id>) {
        self.consumers.push((at, receiver));
    }

    pub(super) fn start(&mut self, row: Id) {
        if !self.walks.is_empty() {
            self.cuts.push(row);
        }
        self.walks.push(Vec::new());
    }

    pub(super) fn visit(&mut self, row: Id) {
        self.walks.last_mut().unwrap().push(row);
    }

    pub(super) fn finish(
        self,
        g: &Graph,
        region: &Region,
        endpoints: (&[Id], Id),
        mask: &Permission,
        required: bool,
        plan: Option<&GraphPlan>,
    ) {
        REPORT.with_borrow_mut(|report| {
            let Some(lines) = report else { return };
            let (sources, to) = endpoints;
            let mut candidates = Vec::new();
            for (id, consumer) in self.consumers {
                let receiver = consumer.map_or_else(|| "none".to_owned(), |index| {
                    format!("some ({index}, {})", grant(&g.calls[&id].1))
                });
                let handled = g.handled.get(&id).map(Vec::as_slice).unwrap_or_default();
                candidates.push(format!("({id}, {receiver}, {handled:?})"));
            }
            let eligible = region.eligible.as_ref().map_or_else(|| "none".into(), |xs| format!("some {xs:?}"));
            let projected = if let Some(p) = plan {
                lines.cover("plan cuts", !self.cuts.is_empty());
                lines.cover("removal test", p.nodes.iter().any(|(_, t)| matches!(t, Transfer::Remove(_))));
                format!("some ⟨{:?}, {:?}, {}⟩", self.cuts, self.walks, graph(&p.nodes))
            } else {
                lines.cover("skipped plan", true);
                "none".to_owned()
            };
            lines.cover("concrete candidates", region.eligible.is_some());
            if let Some(origin) = &region.origin {
                assert!(region.eligible.is_none() && required);
                lines.cover("origin plan", plan.is_some());
                origin.plan(lines, format!(
                    "⟨{to}, {:?}, [{}], {}, {projected}⟩",
                    region.visited, candidates.join(", "), grant(mask)
                ));
                return;
            }
            let rows: Vec<_> = g.rows.iter().enumerate().filter(|(_, xs)| !xs.is_empty()).collect();
            lines.insert(format!(
                "Yulang.PlanReplay.check ⟨{rows:?}, {sources:?}, {to}, {:?}, {eligible}, [{}], {}, {required}⟩ ({projected}) = true",
                region.visited, candidates.join(", "), grant(mask)
            ));
        });
    }
}

// Only the compiler correspondence test pays for individual projection.
// It emits a PlanReplay check on the source rows. A batched graph must
// coincide exactly, while a compressed chain has to exhibit a linear path
// through the individual graph and the same ordered, masked consumers.
pub(super) fn batch(
    b: &Boundary,
    g: &Graph,
    to: Id,
    origins: &[Id],
    plans: &HashMap<Id, Box<Plan>>,
) {
    if !REPORT.with_borrow(Option::is_some) {
        return;
    }
    assert!(plans.keys().all(|id| origins.contains(id)));
    for &id in origins {
        let individual = b.plan(g, id, to);
        let actual = plans.get(&id).map(Box::as_ref);
        REPORT.with_borrow_mut(|report| {
            let lines = report.as_mut().unwrap();
            if let (Some(Plan::Graph(p)), Some(Plan::Chain(c))) = (individual.as_deref(), actual) {
                let mut order = vec![1];
                let mut at = 1;
                while at != 0 {
                    assert!(order.len() <= p.nodes.len(), "cycle in a linear chain");
                    let [next] = p.nodes[at - 1].0.as_slice() else {
                        panic!("nonlinear chain")
                    };
                    at = *next;
                    order.push(at);
                }
                lines.cover("chain projection", true);
                lines.insert(format!(
                    "Yulang.PlanChain.check {} {} {order:?} = true",
                    graph(&p.nodes),
                    chain(c)
                ));
            } else {
                assert_eq!(individual.as_deref(), actual, "batch {id} -> {to}");
                lines.cover("batch projection", actual.is_some());
            }
        });
    }
}

pub(super) fn before(plan: &GraphPlan) -> Option<String> {
    REPORT.with_borrow(|report| report.is_some().then(|| graph(&plan.nodes)))
}

pub(super) fn bypass(direct: bool, before: Option<String>, plan: &GraphPlan) {
    if let Some(original) = before {
        REPORT.with_borrow_mut(|r| {
            let lines = r.as_mut().unwrap();
            let after = graph(&plan.nodes);
            lines.cover("immediate and deferred", direct);
            lines.cover("additional bypass", direct && original != after);
            lines.insert(format!(
                "Yulang.PlanBypass.check {direct} {original} {after} = true"
            ));
        });
    }
}
