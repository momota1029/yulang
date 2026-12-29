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
        for &id in &self.tuple_reads {
            demanded[shapes.representative(id)] = true;
        }
        #[cfg(test)]
        let mut evidence = report::begin(edges, demanded);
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
                        if !demanded[input] {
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
