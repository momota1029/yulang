//! Fresh.FlowShare. Keep cheap individual walks, then switch to a
//! single topological sweep per 64 input components when walks overlap heavily.
use super::{Diagnostic, Error, Function, Profile, Range, Shape, Signature, System, graph};

impl System {
    /// Return the edge work charged by FlowBatch. This excludes building
    /// the SCC index. Use a double-width sum across all sweeps.
    pub(super) fn project(
        &mut self,
        members: &[usize],
        functions: &[Function],
        extra: Range<usize>,
        work: &mut Vec<usize>,
        saved: &mut [Option<Profile>],
    ) -> Result<u128, Diagnostic> {
        // Role demand variables follow all ordinary declaration ranges.
        let mut budget = self.validate(extra.clone(), members[0])?;
        for &i in members {
            budget += self.validate(functions[i].range.clone(), i)?;
        }

        let mut visits = 0;
        for (pos, &i) in members.iter().enumerate() {
            let f = &functions[i];
            let input = f.range.start;
            let spent = self.mark(input, f.outputs(), work);
            visits += spent as u128;
            saved[i] = Some(self.profile(f, |j| self.rows[j].mark == input));
            let Some(left) = budget.checked_sub(spent) else {
                let rest = &members[pos + 1..];
                if !rest.is_empty() {
                    visits += self.packed(members, functions, extra, rest, saved);
                }
                break;
            };
            budget = left;
        }
        Ok(visits)
    }

    // Fresh.FlowShare.isolated. This is after attaching calls, roles
    // and precision constraints. Even internal cells must be consistent.
    pub(super) fn isolated(&self, i: usize, f: &Function) -> Result<Option<Profile>, Diagnostic> {
        let mut valid = true;
        for row in &self.rows[f.range.clone()] {
            if !row.successors.slice(&self.lists).is_empty()
                || !row.predecessors.slice(&self.lists).is_empty()
            {
                return Ok(None);
            }
            valid &= row.lower.subset(row.upper);
        }
        if !valid {
            return Err(Diagnostic {
                function: i,
                error: Error::Inconsistent,
            });
        }
        Ok(Some(self.profile(f, |j| j == f.range.start)))
    }

    // Keep condensation and the lane buffers off the individual path.
    #[inline(never)]
    fn packed(
        &mut self,
        members: &[usize],
        functions: &[Function],
        extra: Range<usize>,
        rest: &[usize],
        saved: &mut [Option<Profile>],
    ) -> u128 {
        let cells = members
            .iter()
            .flat_map(|&i| functions[i].range.clone())
            .chain(extra);
        let flow = self.condense(cells);
        self.sweep(flow, functions, rest, saved)
    }

    fn validate(&self, cells: Range<usize>, function: usize) -> Result<usize, Diagnostic> {
        let mut edges = 0;
        for row in &self.rows[cells] {
            if !row.lower.subset(row.upper) {
                return Err(Diagnostic {
                    function,
                    error: Error::Inconsistent,
                });
            }
            edges += row.successors.slice(&self.lists).len();
        }
        Ok(edges)
    }

    fn profile(&self, f: &Function, forwards: impl Fn(usize) -> bool) -> Profile {
        let upper = self.rows[f.range.start].upper;
        let column = |j: usize| Signature {
            lower: self.rows[j].lower,
            upper,
            forwards: forwards(j),
        };
        match f.result.shape {
            Shape::Named { owner, .. } => Profile::Named(owner, f.outputs().map(column).collect()),
            Shape::Scalar => Profile::Scalar(column(f.result.first)),
            Shape::Bottom => Profile::Bottom(column(f.result.first)),
        }
    }

    fn mark(&mut self, input: usize, outputs: Range<usize>, work: &mut Vec<usize>) -> usize {
        // Each inspected successor costs one edge, even if its destination
        // was previously visited. Stop once every output column is known.
        let mut spent = 0;
        let mut left = outputs.len();
        work.push(input);
        while let Some(i) = work.pop() {
            let row = &mut self.rows[i];
            if row.mark == input {
                continue;
            }
            row.mark = input;
            if outputs.contains(&i) {
                left -= 1;
                if left == 0 {
                    work.clear();
                    break;
                }
            }
            let successors = row.successors.slice(&self.lists);
            spent += successors.len();
            work.extend_from_slice(successors);
        }
        spent
    }

    // All constraints of this group are final. Subsequent groups use
    // only the published signatures, so reuse the successor buffers.
    fn condense(&mut self, cells: impl Iterator<Item = usize> + Clone) -> Flow {
        for (local, i) in cells.clone().enumerate() {
            self.rows[i].mark = local;
        }
        let edges: Vec<_> = cells
            .clone()
            .map(|i| {
                let mut out = self.rows[i].successors.take(&mut self.lists);
                for j in &mut out {
                    *j = self.rows[*j].mark;
                }
                // The generated SCC kernel consumes Vec rows. Only a
                // condensed component needs to materialize inline edges.
                out
            })
            .collect();
        let parts = graph::partition(&edges, std::iter::empty());
        for (i, &component) in cells.zip(&parts.index) {
            self.rows[i].mark = component;
        }
        let mut transfers = Vec::new();
        // The call scheduler numbers sinks first. Here we push from
        // sources to sinks, so consume its components in reverse.
        for (src, group) in parts.members.iter().enumerate().rev() {
            for &cell in group {
                for &target in &edges[cell] {
                    let dst = parts.index[target];
                    if src != dst {
                        debug_assert!(src > dst);
                        transfers.push((src, dst));
                    }
                }
            }
        }
        Flow {
            transfers,
            bits: vec![0; parts.members.len()],
            touched: Vec::new(),
        }
    }

    fn sweep(
        &self,
        mut flow: Flow,
        functions: &[Function],
        rest: &[usize],
        saved: &mut [Option<Profile>],
    ) -> u128 {
        let component = |pos: usize| self.rows[functions[rest[pos]].range.start].mark;
        let mut heads = smallvec::SmallVec::<[usize; 64]>::new();
        let mut next = Vec::new();
        if rest.len() <= u64::BITS as usize {
            // Already one sweep. Skip the index and keep the lanes inline.
            heads.extend(0..rest.len());
        } else {
            // Use the zeroed masks as one-based list heads until the first
            // sweep. Only input components need to be reset. Store positions
            // in rest, since function ids can be sparse and unordered.
            next.reserve(rest.len());
            for pos in 0..rest.len() {
                let c = component(pos);
                if flow.bits[c] == 0 {
                    heads.push(c);
                }
                next.push(flow.bits[c] as usize);
                flow.bits[c] = (pos + 1) as u64;
            }
            for head in &mut heads {
                *head = std::mem::take(&mut flow.bits[*head]) as usize - 1;
            }
        }

        let mut visits = 0;
        for group in heads.chunks(u64::BITS as usize) {
            for (bit, &head) in group.iter().enumerate() {
                flow.add(component(head), 1 << bit);
            }
            flow.propagate();
            visits += flow.transfers.len() as u128;
            for (bit, &head) in group.iter().enumerate() {
                // Share only the source bit. Each function reads its own
                // columns, including those outside the input component.
                let link = |&pos: &usize| next.get(pos)?.checked_sub(1);
                for pos in std::iter::successors(Some(head), link) {
                    let i = rest[pos];
                    saved[i] = Some(self.profile(&functions[i], |j| {
                        flow.bits[self.rows[j].mark] & (1 << bit) != 0
                    }));
                }
            }
            flow.clear();
        }
        visits
    }
}

impl Function {
    fn outputs(&self) -> Range<usize> {
        self.result.first..self.result.first + self.result.shape.width()
    }
}

struct Flow {
    transfers: Vec<(usize, usize)>,
    bits: Vec<u64>,
    touched: Vec<usize>,
}

impl Flow {
    fn add(&mut self, i: usize, mask: u64) {
        if self.bits[i] == 0 {
            self.touched.push(i);
        }
        self.bits[i] |= mask;
    }

    fn propagate(&mut self) {
        for i in 0..self.transfers.len() {
            let (src, dst) = self.transfers[i];
            let mask = self.bits[src];
            if mask != 0 {
                self.add(dst, mask);
            }
        }
    }

    fn clear(&mut self) {
        // Isolated cells need no scan between words.
        for i in self.touched.drain(..) {
            self.bits[i] = 0;
        }
    }
}
