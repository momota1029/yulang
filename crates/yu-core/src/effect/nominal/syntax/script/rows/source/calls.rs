//! C-style calls share their written argument plan with the emitter.
//! Only strict named expressions are folded into a single record.
use super::*;

impl Source<'_, '_> {
    pub(super) fn c_call(&mut self, mut f: Id, tail: &Node, now: Id) -> Option<Id> {
        let call = apply::Arguments::read(tail).ok()?;
        let input = self.g.callable(f).input;
        let optional = self.g.automatic.contains(&input);
        let mut fields = Product::new();
        let mut args = Vec::new();
        for (key, arg) in call.items {
            if let Some(name) = key {
                let value = self.actual(&arg, now)?;
                fields.entry(Field::Name(name)).or_insert(value);
            } else {
                let before = self.g.emissions();
                let dots = self.dots.len();
                let waiting = self.g.pending_calls.len();
                let r = self.g.row();
                let x = self.actual(&arg, r)?;
                let row = self.g.argument(
                    r,
                    before,
                    dots != self.dots.len() || waiting != self.g.pending_calls.len(),
                );
                args.push((x, row));
            }
        }
        if call.named {
            let record = self.g.port();
            self.g.product(record, fields, true);
            f = self.g.call(f, record, None, now);
            return Some(self.g.positions(f, args, now, false));
        }
        // A projection or a join need not have its producer's domain
        // yet. An explicit record always settles the plan immediately.
        if let Some(record) = self.g.record_kind(args.first()?.0)
            && (record || optional)
        {
            self.g.plans.push((tail.clone(), !record));
            return Some(self.g.positions(f, args, now, !record));
        }
        let result = self.g.port();
        self.g.pending_calls.push(defaults::Pending {
            site: tail.clone(),
            input,
            callee: f,
            args,
            now,
            result,
        });
        Some(result)
    }
}

impl Driver<'_> {
    // If omission would shift the first expression onto a computation
    // parameter, evaluating it for its shape could run the wrong handler.
    // Query the ordinary constraints without emitting any code.
    pub(in super::super::super) fn record_argument(&self, env: &Env, node: &Node) -> Option<bool> {
        if syntax::argument_record(node).is_some() {
            return Some(true);
        }
        let head = if node.kind() == K::IdentifierExpression {
            Ok(node.clone())
        } else {
            super::super::super::super::expressions::strip(node)
                .and_then(|n| one(&n, K::IdentifierExpression))
        };
        if let Ok(head) = head
            && let Ok(name) = identifier(&head)
            && let Some(v) = env
                .get(&name)
                .or_else(|| self.lookup_global(env, &name, &head).ok().flatten())
        {
            return match v {
                Data::Computation(c) => c.record_kind(self),
                Data::Abstract(_) | Data::Pending(_) => None,
                Data::Record(None, _) => Some(true),
                _ => Some(false),
            };
        }
        self.probe_record(env, |src, now| src.actual(node, now))
    }

    pub(in super::super::super) fn record_group(
        &self,
        env: &Env,
        group: Group<'_>,
    ) -> Option<bool> {
        if let Group::Operand([n]) = &group {
            return self.record_argument(env, n);
        }
        self.probe_record(env, |src, now| src.group(group, now))
    }

    fn probe_record(
        &self,
        env: &Env,
        query: impl FnOnce(&mut Source<'_, '_>, Id) -> Option<Id>,
    ) -> Option<bool> {
        let mut g = Graph::default();
        let now = g.row();
        let mut schedule = Schedule::default();
        let mut dots = Vec::new();
        let mut params = HashMap::new();
        for (name, v) in &env.names {
            let id = match v {
                Data::Function(f) if let Some(s) = f.inferred.get() => s.instantiate(&mut g),
                _ => g.constant(v).unwrap_or_else(|| g.port()),
            };
            params.insert(name.clone(), id);
        }
        let locals = HashMap::new();
        let mut src = Source {
            d: self,
            position: env.position,
            g: &mut g,
            params: &params,
            locals: &locals,
            dots: &mut dots,
            schedule: &mut schedule,
            owner: 0,
            in_arm: false,
            exit: None,
        };
        let value = query(&mut src, now)?;
        if !handler::resolve(self, &locals, &mut g, dots, &mut schedule)? || !g.solve()? {
            return None;
        }
        g.record_kind(value)
    }
}
