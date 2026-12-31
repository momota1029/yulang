//! §6.5, CallbackProducts.factors_iff. The domain of a callback can
//! demand a tuple before any argument reaches it. Aligning that tuple
//! with all the calls in one shape equation would assign a nominal
//! field to the scalar from a different call, before trying its cast.
use super::*;

#[cfg(test)]
mod reports;

impl Graph {
    pub(super) fn separate_product_inputs(&mut self) {
        let roots = std::mem::take(&mut self.casts.as_mut().unwrap().product_inputs);
        if roots.is_empty() || self.products.len() < 2 {
            return;
        }
        // Follow directed aliases back to the calls. Stop at a
        // declared shape, a container or a reference boundary.
        let mut before = PortMap::<ProductLinks>::default();
        for &(s, t) in &self.pending {
            if self.leaf(t) && !self.ports[t].annotated() && !self.ports[t].top() {
                before.entry(t).or_default().push(s);
            }
        }
        // A forwarded callback retains its original input even if
        // its result port was materialized only at the later call.
        let mut relays = PortMap::<ProductLinks>::default();
        for (&id, given) in &self.casts.as_ref().unwrap().forwarded {
            if let Some(wanted) = self.arrow_at(id)
                && given.input != wanted.input
            {
                relays.entry(given.input).or_default().push(wanted.input);
            }
        }
        let mut work: Vec<_> = roots.into_iter().collect();
        let mut split = PortMap::default();
        let mut budget = TREE_LIMIT;
        while let Some(t) = work.pop() {
            if let Some(inputs) = relays.remove(&t) {
                work.extend(inputs);
            }
            let Some(xs) = before.remove(&t) else {
                continue;
            };
            work.extend(xs.iter().copied());
            if xs.len() > 1
                && let Some(p) = self.incoming_product(&xs, DEPTH, &mut budget)
            {
                split.insert(t, p);
            }
        }
        if split.is_empty() {
            return;
        }
        #[cfg(test)]
        let original = reports::sources(self, &split);
        self.pending.retain(|(_, t)| !split.contains_key(t));
        for (t, p) in split {
            #[cfg(test)]
            let start = self.pending.len();
            let s = self.project_inputs(p);
            #[cfg(test)]
            reports::observe(self, &original[&t], s, start);
            self.flow(s, t);
        }
    }

    // Only unzip matching, required fields. Leave every non-product
    // (in particular an invariant list) as a single unchanged input.
    fn incoming_product(
        &self,
        sources: &[Id],
        depth: usize,
        budget: &mut usize,
    ) -> Option<Projection> {
        let depth = depth.checked_sub(1)?;
        let row = self.products.get(&sources[0])?;
        *budget = budget.checked_sub(row.len().checked_mul(sources.len())?)?;
        if row.is_empty()
            || !sources.iter().all(|id| {
                self.provided.contains(id)
                    && !self.optional.contains_key(id)
                    && self
                        .products
                        .get(id)
                        .is_some_and(|xs| xs.keys().eq(row.keys()))
            })
        {
            return None;
        }
        let mut mixed = false;
        let mut columns = Product::new();
        for k in row.keys() {
            let xs: ProductLinks = sources.iter().map(|id| self.products[id][k]).collect();
            if xs.iter().any(|i| self.field_writes.contains(i)) {
                return None;
            }
            let p = if let Some(p) = self.incoming_product(&xs, depth, budget) {
                mixed = true;
                p
            } else {
                mixed |= xs.iter().any(|i| self.variants.contains_key(i))
                    && xs.iter().any(|&i| self.ports[i].lower != Bound::NEVER);
                Projection::Values(xs)
            };
            columns.insert(k.clone(), p);
        }
        mixed.then_some(Projection::Fields(columns))
    }

    fn project_inputs(&mut self, p: Projection) -> Id {
        let id = self.port();
        match p {
            Projection::Fields(columns) => {
                let items = columns
                    .into_iter()
                    .map(|(k, v)| (k, self.project_inputs(v)))
                    .collect();
                self.product(id, items, true);
            }
            Projection::Values(xs) => {
                for x in xs {
                    self.flow(x, id);
                }
            }
        }
        id
    }
}

enum Projection {
    Fields(Product<Projection>),
    Values(ProductLinks),
}
