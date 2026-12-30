//! TreeCallbacks.install / retain. A callable parameter has one table
//! per tree specialization and a separate handle at each occurrence.
//! Freeze the incoming site once, and keep forwarding a packet from
//! that table without recursively wrapping its own dispatcher.
use super::*;

impl Driver<'_> {
    pub(in super::super) fn begin_tree_callbacks(
        &mut self,
        local: &Env,
        products: &[String],
        site: &Node,
    ) -> Check<Vec<usize>> {
        let mut opened = Vec::new();
        for name in products {
            let slot = match local.get(name) {
                Some(Data::Variant(i, _)) => *i,
                Some(Data::Packed(xs)) => xs.array,
                _ => continue,
            };
            if let Some(tree) = self.effects.trees.get(&self.effects.origin(slot)) {
                for &root in tree.callbacks.values() {
                    if self.effects.returns.open_tree(root, site)? {
                        opened.push(root);
                    }
                }
            }
        }
        Ok(opened)
    }

    // A balanced node may reuse a callback taken from either child.
    // An intervening product join can already have frozen the plain
    // parameter wrapper. In that case restore its actual captured slot.
    pub(super) fn stage_tree_callback(
        &mut self,
        root: usize,
        value: &Data,
        site: &Node,
    ) -> Check<usize> {
        if let Data::Callback(cb) = value
            && let Some(slot) = cb.forwarded_tree_field()
            && self.effects.origin(slot) == root
        {
            return Ok(slot);
        }
        let Port::Closure(from) = self.port(value.clone(), site)? else {
            return Err(mismatch(site));
        };
        if self.effects.accepts_callback(root, from) {
            return Ok(from);
        }
        let origin = self.effects.origin(from);
        let arms = self
            .effects
            .closures
            .get(&origin)
            .ok_or_else(|| unsupported(site))?;
        if let [arm] = &**arms
            && let Data::Callback(cb) = &arm.body
            && let Some(offset) = cb.forwarded_tree_field()
            && self
                .saved_cell(arm.tag, offset)
                .is_some_and(|slot| self.effects.origin(slot) == root)
        {
            let to = self.copy_closure(root, site)?;
            self.dispatch(from, site, |d, item| {
                let Data::Callback(cb) = item else {
                    return Err(mismatch(site));
                };
                let from = cb.forwarded_tree_field().ok_or_else(|| mismatch(site))?;
                d.steps.push(Step::Set { to, from });
                Ok(Data::unit())
            })?;
            return Ok(to);
        }
        // Calls emitted on an earlier path must also recognize writes on
        // a later back edge. Close these tables together at the frame exit.
        if !self.effects.returns.write_tree(root, from) {
            let Port::Closure(table) =
                self.join_closures(&[Port::Closure(root), Port::Closure(from)], site)?
            else {
                return Err(mismatch(site));
            };
            self.link_returns(root, self.effects.closures[&table].clone());
        }
        Ok(from)
    }
}
