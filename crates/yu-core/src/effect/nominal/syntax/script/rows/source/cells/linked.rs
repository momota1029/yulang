//! §3c.6, §4b.1. The linked initializer and its later uses normally have
//! separate graphs. An empty payload needs the invariant center of the cell
//! before allocating its first register. Solve consecutive statements
//! as a local block, keeping only their top-level cell layouts.
use super::super::super::super::super::modules::{self, At};
use super::*;

type Plans = Vec<(Node, ColumnPlan)>;

impl Driver<'_> {
    pub(in super::super::super::super) fn plan_linked_cells(
        &mut self,
        position: Option<usize>,
        declaration: &Node,
        head: &Node,
        structured: bool,
    ) {
        let Some((link, start)) = self.link.zip(position) else {
            return;
        };
        let at = link.at(start);
        // A local declaration can inherit the linked position of its
        // enclosing function. Its layout belongs to that function's graph.
        if start < self.stored.cells_until || !at.is_declaration(declaration) {
            return;
        }
        let mut end = start + 1;
        let init = structured.then_some(declaration);
        let mut plans = self.cell_region(at, head, init, usize::MAX, &mut end);
        self.stored.cells_until = end;

        // A later root may be opaque or ill-typed. It must not move its
        // error to an earlier write. Discard the entire failed graph and
        // keep only a prefix accepted independently by the solver. Bound
        // the search even if no prefix yields a concrete representation.
        if plans.is_none() {
            let mut lo = start + 1;
            let mut hi = end;
            while lo < hi {
                let mid = lo + (hi - lo).div_ceil(2);
                let mut seen = start + 1;
                if let Some(solved) = self.cell_region(at, head, init, mid, &mut seen) {
                    plans = Some(solved);
                    lo = mid;
                } else {
                    hi = (mid - 1).min(seen);
                }
            }
        }
        if let Some(plans) = plans {
            self.decisions.column_plans.extend(plans);
        }
    }

    fn cell_region(
        &self,
        at: At<'_>,
        head: &Node,
        init: Option<&Node>,
        limit: usize,
        end: &mut usize,
    ) -> Option<Plans> {
        let mut roots = rustc_hash::FxHashSet::default();
        roots.insert(head.clone());
        let (mut g, _) = at.link.without_test_reads(|| {
            self.probe(&Env::at(Some(at.position)), head, |s, mut now| {
                s.g.linked_cells = Some(Box::default());
                let mut env = LexicalPorts::new();
                let empty = s.g.empty_literal();
                if let Some(item) = init {
                    // The initialized fields and offsets stay in the
                    // graph. Only an empty child acquires a new layout.
                    s.local_value(&mut env, item, &mut now)?;
                } else {
                    s.g.bind_value(empty);
                    s.reference_binding(&mut env, head, empty, &mut now)?;
                }
                for (i, item) in at.scope_tail().take_while(|(i, _)| *i < limit) {
                    s.position = Some(i);
                    match item.kind() {
                        // Function headers are already in the linked scope.
                        K::BindingStatement if modules::function(item) => (),
                        K::BindingStatement => {
                            let before = s.g.reference_centers.len();
                            s.local_value(&mut env, item, &mut now)?;
                            if s.g.reference_centers.len() > before {
                                roots.insert(item.first_child()?.first_child()?.first_child()?);
                            }
                        }
                        K::OperatorChain | K::ForStatement | K::PostfixIfExpression => {
                            s.scoped(&env).ordered(now, |s, r| s.expr(item, r))?;
                        }
                        _ => break,
                    }
                    if s.schedule.waiting
                        || s.schedule.missing.is_some()
                        || s.schedule.invalid.is_some()
                    {
                        return None;
                    }
                    *end = i + 1;
                }
                Some(empty)
            })
        })?;
        if g.selection_error.is_some() {
            return None;
        }
        // No other decisions, including lambdas or method choices,
        // escape the query. Each statement still has its ordinary check.
        g.column_sites.clear();
        g.column_plans.clear();
        g.reference_centers
            .retain(|site| roots.contains(&site.node));
        g.resolve_column_plans(self);
        Some(g.column_plans)
    }
}
