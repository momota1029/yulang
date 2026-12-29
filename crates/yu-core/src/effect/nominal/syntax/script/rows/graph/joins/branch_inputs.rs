//! BranchInputs.least. An open parameter can supply a value
//! independently of a product on another branch. A positional demand
//! already constrains every incoming branch (DefaultTuple.both).
use super::*;

#[cfg(test)]
mod report;

pub(super) struct Inputs {
    pub(super) marked: Vec<bool>,
    #[cfg(test)]
    pub(super) evidence: Option<report::Report>,
}

impl Graph {
    // The graph contains representatives, with a compact slot only
    // for classes touching a join. Never mark the shared empty slot.
    pub(super) fn branch_inputs(
        &self,
        shapes: &shape::JoinProbe<'_>,
        edges: &JoinGraph,
        known: &[bool],
        demanded: &mut [bool],
        work: &mut Vec<Id>,
    ) -> Inputs {
        // A projection constrains an otherwise free branch input.
        // It does not give incompatible concrete heads a common shape.
        // Keep those heads as alternatives for the projection check.
        let projections = self
            .tuple_reads
            .iter()
            .map(|&id| shapes.representative(id))
            .filter(|&id| edges.slots[id] != 0);
        #[cfg(test)]
        let mut evidence = report::begin(edges, demanded, projections.clone());
        work.extend(
            edges
                .active()
                .filter_map(|(t, row)| (demanded[t] && !row.incoming.is_empty()).then_some(t)),
        );
        while let Some(t) = work.pop() {
            for &s in &edges[t].incoming {
                if !demanded[s] {
                    demanded[s] = true;
                    work.push(s);
                }
            }
        }

        let mut projected = Vec::new();
        if !self.products.is_empty() {
            work.extend(projections);
        }
        if !work.is_empty() {
            projected.resize(edges.rows.len(), false);
            while let Some(t) = work.pop() {
                if !demanded[t] && !std::mem::replace(&mut projected[edges.slots[t]], true) {
                    work.extend_from_slice(&edges[t].incoming);
                }
            }
        }
        let blocked =
            |i: Id| demanded[i] || projected.get(edges.slots[i]).copied().unwrap_or(false);
        #[cfg(test)]
        if let Some(report) = &mut evidence {
            report.blocked(edges, blocked);
        }
        let mut marked = vec![false; edges.rows.len()];
        if !self.products.is_empty() {
            let mut visited = PortSet::default();
            for &id in &self.members {
                let mut cursor = id;
                while let Some(a) = self.ports[cursor].arrow {
                    if !visited.insert(cursor) {
                        break;
                    }
                    let input = shapes.representative(a.input);
                    if edges.slots[input] != 0 && shapes.unstructured(input) && !known[input] {
                        #[cfg(test)]
                        if let Some(r) = &mut evidence {
                            r.input(input);
                        }
                        if !blocked(input) {
                            work.push(input);
                        }
                    }
                    cursor = a.output;
                }
            }
            while let Some(s) = work.pop() {
                if !std::mem::replace(&mut marked[edges.slots[s]], true) {
                    work.extend_from_slice(&edges[s].outgoing);
                }
            }
        }
        Inputs {
            marked,
            #[cfg(test)]
            evidence,
        }
    }
}
