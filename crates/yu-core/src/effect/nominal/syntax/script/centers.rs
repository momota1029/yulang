//! §6.5, Fresh.ScriptCenters. A fixed parameter flows both ways through
//! transfers, including every possible result of a handler. In contrast,
//! a spread constructs a new list and has no edge to its input.
use super::*;

impl Driver<'_> {
    pub(super) fn resolve_centers(&mut self, site: &Node) -> Check<()> {
        if self.list_writers.is_empty() || (self.list_links.is_empty() && self.weak.ties.is_empty())
        {
            return Ok(());
        }
        // A delayed builder may now be a scalar instruction.
        let list = |i: usize| matches!(self.publish[i], Event::List);
        let mut todo = self
            .list_writers
            .keys()
            .filter_map(|&i| {
                if list(i) {
                    self.fixed_list(i).map(|b| (i, b))
                } else {
                    None
                }
            })
            .collect::<Vec<_>>();
        if todo.is_empty() {
            return Ok(());
        }
        let mut edges = HashMap::<usize, Vec<usize>>::new();
        for &(i, j) in self.list_links.iter().chain(&self.weak.ties) {
            // Each use of the bare empty literal is fresh. Its aliases
            // have separate builders when the value restriction applies.
            if !list(i) || !list(j) || self.general_empty(i) || self.general_empty(j) {
                continue;
            }
            edges.entry(i).or_default().push(j);
            edges.entry(j).or_default().push(i);
        }
        let mut seen = HashMap::new();
        while let Some((i, target)) = todo.pop() {
            if let Some(old) = seen.insert(i, target) {
                if old != target {
                    return Err(mismatch(site));
                }
                continue;
            }
            let neighbors = edges.remove(&i).unwrap_or_default();
            todo.extend(neighbors.iter().map(|&j| (j, target)));
            // Only the original builders need to convert elements.
            // Transfers copy the immutable chunk unchanged.
            if let Some(lists::Writer::Build(pc)) = self.list_writers.get(&i) {
                use crate::recursive::branch::lists::Op as ListOp;
                let Step::List(writer) = &mut self.steps[*pc] else {
                    unreachable!("resolved list builder")
                };
                // An alias from [..xs] is itself a builder. Only a
                // linked copy can rely on the type of its source.
                if matches!(writer.op, ListOp::Select { .. })
                    || matches!(writer.op, ListOp::Alias(src) if neighbors.contains(&src))
                    || matches!(writer.op, ListOp::Append(a, b)
                        if neighbors.contains(&a) || neighbors.contains(&b))
                {
                    writer.cast = None;
                } else {
                    self.pin_list(i, target, site)?;
                }
            }
        }
        Ok(())
    }
}
