//! §3c.1–3. Lexical return is a direct edge to the matching block's
//! result. Other operations stay in the enclosing computation row.
use super::*;

impl Source<'_, '_> {
    // A qualified path reaches the prelude only after module,
    // constructor and locally declared operation resolution.
    pub(super) fn escape_path(
        &mut self,
        owner: &str,
        name: &str,
        mut parts: impl Iterator<Item = Node>,
        now: Id,
    ) -> Option<Id> {
        let lib = self.d.lib;
        if let Some(mark) = lib.exit_operation(owner, name) {
            let arg = parts.next()?;
            if parts.next().is_some() {
                return None;
            }
            let value = if arg.kind() == K::CallTail && arg.first_child().is_none() {
                self.g.literal(Bound::UNIT)
            } else {
                self.actual(&single(&arg).ok()?, now)?
            };
            return self.leave((mark.parent, mark.op), value);
        }
        let mark = lib.escapes.handlers.get(name)?;
        lib.exports.acts.get(owner)?.handlers.get(name)?;
        self.sub((mark.parent, mark.op), parts, now)
    }

    pub(super) fn leave(&mut self, key: Key, value: Id) -> Option<Id> {
        let (target, result) = self.exit?;
        if key != target {
            return None;
        }
        self.g.flow(value, result);
        Some(self.g.literal(Bound::default()))
    }

    pub(super) fn sub(
        &mut self,
        key: Key,
        parts: impl Iterator<Item = Node>,
        now: Id,
    ) -> Option<Id> {
        let args: Vec<_> = parts.collect();
        args.first()?;
        let (label, body, used) = labels::receiver(&args).ok()?;
        if label.is_some() {
            return None;
        }
        let result = self.g.port();
        let mut block = self.scoped(self.params);
        block.exit = Some((key, result));
        let normal = block.expr(&body, now)?;
        self.g.flow(normal, result);
        self.arguments(result, args.into_iter().skip(used), now)
    }

    pub(super) fn for_in(&mut self, n: &Node, now: Id) -> Option<Id> {
        let mut parts = n.children();
        let pattern = parts.next().filter(|p| p.kind() == K::Pattern)?;
        let iterable = one(&parts.next()?, K::OperatorChain).ok()?;
        let body = parts.next()?;
        if parts.next().is_some() {
            return None;
        }
        let source = self.expr(&iterable, now)?;
        // The iterable is evaluated once. Only the pattern defaults
        // and the body can run again on a later item.
        let inside = self.g.row();
        self.g.repeated.insert(inside);
        let item = self.g.fold_item(source);
        let mut scope = self.params.clone();
        let mut defaults = Vec::new();
        products::bind(self.g, &mut scope, &pattern, item, inside, &mut defaults)?;
        let mut nested = self.scoped(&scope);
        nested.defaults(&defaults)?;
        nested.expr(&body, inside)?;
        if let Some(ops) = &self.d.loops {
            self.g.residual(inside, ops.keys(), now);
        } else {
            self.g.include(inside, now);
        }
        Some(self.g.literal(Bound::UNIT))
    }
}
