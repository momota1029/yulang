//! §3c.6, ClosureFolds.all_prefixes. A function read before the last
//! iteration can refer to any later write on a back edge. Keep the
//! initial packet and every installed alternative, including those
//! copied from other cells in the same loop.
use super::*;

#[cfg(test)]
mod replay;

pub(super) struct Cell {
    first: usize,
    signature: Option<rows::ReturnedSignature>,
    active: Option<Accumulator>,
}

struct Accumulator {
    root: usize,
    writes: Vec<usize>,
}

impl Driver<'_> {
    pub(in super::super::super) fn declare_function_cell(
        &mut self,
        seed: &Data,
        site: &Node,
    ) -> Check<Data> {
        let Data::Closure(slot) = self.snapshot_function(seed, site)? else {
            return Err(mismatch(site));
        };
        self.effects.returns.cells.insert(
            slot,
            Cell {
                first: self.labels.len(),
                signature: rows::ReturnedSignature::stored_function(self, seed),
                active: None,
            },
        );
        Ok(Data::Closure(slot))
    }

    // The first read or write within a repeating region gets a fresh
    // table. Snapshots taken before the loop retain their old table.
    pub(in super::super) fn function_loop(
        &mut self,
        slot: usize,
        write: Option<usize>,
        site: &Node,
    ) -> Check<bool> {
        let Some(cell) = self.effects.returns.cells.get(&slot) else {
            return Ok(false);
        };
        if cell.active.is_none() {
            let Some(label) = (cell.first..self.labels.len())
                .find(|&i| self.labels[i].repeats && !self.labels[i].closed)
            else {
                return Ok(false);
            };
            let state = self.function_accumulator(slot, cell.signature.clone(), site)?;
            self.effects.origins.insert(slot, state.root);
            let tables = &mut self.effects.returns;
            tables.cells.get_mut(&slot).unwrap().active = Some(state);
            tables.loops.entry(label).or_default().push(slot);
        }
        if let Some(from) = write {
            let cell = self.effects.returns.cells.get_mut(&slot).unwrap();
            cell.active.as_mut().unwrap().writes.push(from);
        }
        Ok(true)
    }

    pub(in super::super::super) fn close_function_loops(
        &mut self,
        label: usize,
        site: &Node,
    ) -> Check<()> {
        let Some(cells) = self.effects.returns.loops.remove(&label) else {
            return Ok(());
        };
        let mut pending = BTreeMap::new();
        for slot in cells {
            let cell = self.effects.returns.cells.get_mut(&slot).unwrap();
            cell.first = self.labels.len();
            let state = cell.active.take().unwrap();
            pending.insert(state.root, state.writes);
        }
        self.finish_functions(pending, site)
    }

    pub(in super::super::super) fn fold_function(
        &mut self,
        source: Data,
        seed: Data,
        site: &Node,
        mut step: impl FnMut(&mut Self, Data, Data) -> Check<Data>,
    ) -> Check<Data> {
        let signature = rows::ReturnedSignature::stored_function(self, &seed);
        let Port::Closure(from) = self.port(seed, site)? else {
            return Err(mismatch(site));
        };
        let mut state = self.function_accumulator(from, signature, site)?;
        let to = state.root;
        self.steps.push(Step::Set { to, from });
        self.traverse_from(source, site, 0, |d, item, _| {
            let result = step(d, Data::Closure(to), item)?;
            if !matches!(result, Data::Never(_)) {
                let Port::Closure(from) = d.port(result, site)? else {
                    return Err(mismatch(site));
                };
                state.writes.push(from);
                d.steps.push(Step::Set { to, from });
            }
            Ok(())
        })?;
        self.finish_functions(BTreeMap::from([(to, state.writes)]), site)?;
        Ok(Data::Closure(to))
    }

    fn function_accumulator(
        &mut self,
        slot: usize,
        signature: Option<rows::ReturnedSignature>,
        site: &Node,
    ) -> Check<Accumulator> {
        let Port::Closure(root) = self.join_closures(&[Port::Closure(slot)], site)? else {
            return Err(mismatch(site));
        };
        if let Some(sig) = signature {
            self.effects.returns.open_function(root, sig, site)?;
        } else {
            self.effects.returns.open(root, site)?;
        }
        Ok(Accumulator {
            root,
            writes: Vec::new(),
        })
    }

    pub(in super::super) fn finish_tree_callbacks(
        &mut self,
        roots: Vec<usize>,
        site: &Node,
    ) -> Check<()> {
        if roots.is_empty() {
            return Ok(());
        }
        let mut pending = BTreeMap::new();
        for root in roots {
            let writes = self
                .effects
                .returns
                .pending
                .get_mut(&root)
                .and_then(|family| family.tree_writes.take())
                .ok_or_else(|| unsupported(site))?;
            pending.insert(root, writes);
        }
        self.finish_functions(pending, site)
    }

    fn finish_functions(&mut self, pending: BTreeMap<usize, Vec<usize>>, site: &Node) -> Check<()> {
        // Resolve all copy edges before closing any family. For a swap,
        // each location sees both initial values. A capture in a lambda
        // already has a tag of its own and is never such a copy.
        #[cfg(test)]
        let graph = replay::graph(self, &pending);
        #[cfg(test)]
        let mut paths = BTreeMap::<usize, Vec<usize>>::new();
        let mut closed = Vec::with_capacity(pending.len());
        for &root in pending.keys() {
            let mut tags = BTreeMap::new();
            let mut seen = std::collections::HashSet::new();
            let mut work = vec![root];
            while let Some(slot) = work.pop() {
                let origin = self.effects.origin(slot);
                if !seen.insert(origin) {
                    continue;
                }
                #[cfg(test)]
                paths.entry(root).or_default().push(origin);
                for arm in self.effects.closures[&origin].iter() {
                    tags.entry(arm.tag).or_insert_with(|| arm.clone());
                }
                if let Some(seed) = self.effects.returns.roots.get(&origin) {
                    // An enclosing producer still has an open set of
                    // returns. This loop cannot close it in its place.
                    let writes = pending.get(seed).ok_or_else(|| unsupported(site))?;
                    if origin == *seed {
                        work.extend_from_slice(writes);
                    } else {
                        work.push(*seed);
                    }
                }
            }
            let all = self.opaque(Kind::Closure);
            self.effects
                .closures
                .insert(all, tags.into_values().collect());
            closed.push((root, all));
        }
        // Additional branches jump back to the original call. They
        // must never be entered from the traversal's normal fallthrough.
        let skip = self.steps.len();
        self.steps.push(Step::Jump(usize::MAX));
        for (root, all) in closed {
            if !self.complete_returns(root, all, site)?.is_empty() {
                return Err(unsupported(site));
            }
            #[cfg(test)]
            replay::record(self, &graph, root, &paths[&root]);
        }
        self.patch(skip);
        Ok(())
    }
}
