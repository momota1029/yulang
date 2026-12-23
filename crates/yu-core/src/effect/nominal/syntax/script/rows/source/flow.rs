//! §3c.1–4, §5.4. An unlabelled return travels on the computation row.
//! Its payload reaches only a handler that can see this occurrence.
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
            return self.leave((mark.parent, mark.op), value, now);
        }
        let mark = lib.escapes.handlers.get(name)?;
        lib.exports.acts.get(owner)?.handlers.get(name)?;
        self.sub((mark.parent, mark.op), parts, now)
    }

    // Escapes::resolve has checked the single payload parameter and
    // the non-resuming arm. Use the same exchange as a user-defined act.
    fn exit_site(&self, key: Key, value: Id, action: Option<Id>) -> Option<Exchange<Id>> {
        let name = self.d.lib.escapes.owners.get(&key.0)?.clone();
        Some(Exchange {
            family: Arc::new(Family { name, arity: 1 }),
            key,
            action,
            consumed: false,
            payload: Some((0, value)),
            reply: None,
            callbacks: Box::default(),
        })
    }

    pub(super) fn leave(&mut self, key: Key, value: Id, now: Id) -> Option<Id> {
        let request = self.exit_site(key, value, None)?;
        self.g.emit(
            Operation {
                parent: key.0,
                op: key.1,
                name: request.family.name.as_str().into(),
            },
            now,
        );
        self.g.exchange(now, request);
        Some(self.g.literal(Bound::NEVER))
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
        if let Some(label) = label {
            // A residual lambda is a value, so its latent row is not part
            // of the handled computation. The same applies when the source
            // spells that residual lambda explicitly.
            let (lambda, supplied) = match &body {
                labels::Receiver::Curried(n) => (n.clone(), 1),
                labels::Receiver::Body(n) => {
                    let call = bindings::values::Application::read(n)?;
                    if call.head.kind() != K::LambdaExpression || !call.arguments.is_empty() {
                        return None;
                    }
                    (call.head, 0)
                }
            };
            let value = self.lambda_from(&lambda, supplied, Some(&label))?;
            return self.arguments(value, args.into_iter().skip(used), now);
        }
        let result = self.g.port();
        let action = self.g.row();
        let (normal, exit) = self.completed_expression(body.site(), action)?;
        if exit != Some(key) {
            self.g.flow(normal, result);
        }
        self.g
            .exchange(action, self.exit_site(key, result, Some(action))?);
        self.g.residual(action, vec![key], now);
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
        members::binding(self.d, self.g, &pattern, &scope);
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
