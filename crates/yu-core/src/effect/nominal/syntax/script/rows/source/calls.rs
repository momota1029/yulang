//! C-style calls share their written argument plan with the emitter.
//! Only strict named expressions are folded into a single record.
use super::*;

impl Graph {
    // The VM owns the primitive signatures. The enclosing Yulang code
    // constructs options, products and any public associated methods.
    pub(super) fn primitive(&mut self, op: crate::recursive::branch::primitive::Op) -> Id {
        use crate::recursive::branch::primitive::Op;
        let (inputs, outputs) = op.signature();
        let mut result = if op == Op::Encode {
            // The VM slot holds the representation, not the public type.
            products::opaque(self, text::BYTES, true)
        } else if let [ty] = outputs {
            if op.list_result() {
                let id = self.port();
                self.pin_list(id, Bound::scalar(*ty), true);
                id
            } else {
                self.literal(Bound::scalar(*ty))
            }
        } else {
            let fields = outputs
                .iter()
                .enumerate()
                .map(|(i, &ty)| (Field::Index(i), self.literal(Bound::scalar(ty))))
                .collect();
            let tuple = self.port();
            self.product(tuple, fields, true);
            tuple
        };
        let inputs = if op == Op::SliceRange {
            let range = self.port();
            self.require(range, Bound::RANGE);
            let row = self.row();
            result = self.arrow(range, result, row);
            &inputs[..1]
        } else {
            inputs
        };
        for (index, &ty) in inputs.iter().enumerate().rev() {
            let input = self.port();
            if op.list_input(index) {
                self.pin_list(input, Bound::scalar(ty), false);
            } else {
                self.require(input, Bound::scalar(ty));
            }
            let latent = self.row();
            result = self.arrow(input, result, latent);
        }
        result
    }
}

impl Source<'_, '_> {
    pub(super) fn c_call(&mut self, mut f: Id, tail: &Node, now: Id) -> Option<Id> {
        let call = apply::Arguments::read(tail).ok()?;
        let input = self.g.callable(f).input;
        let optional = self.g.automatic.contains(&input);
        let mut fields = Product::new();
        let mut args = Vec::new();
        let mut early = 0;
        // §3.3: f() supplies one positional unit, so even a domain
        // resolved later must see the same omission choice as f(()).
        if call.items.is_empty() {
            args.push((self.g.literal(Bound::UNIT), None, tail.clone()));
        }
        for (index, (key, arg)) in call.items.into_iter().enumerate() {
            if let Some(name) = key {
                let value = self.actual(&arg, now)?;
                fields.entry(Field::Name(name)).or_insert(value);
            } else {
                let (value, row) = self.computation(|s, r| s.actual(&arg, r))?;
                early += usize::from(index < call.named_end);
                args.push((value, row, arg));
            }
        }
        if call.named_end != 0 {
            let record = self.g.port();
            self.g.product(record, fields, true);
            f = self.g.call_from_source(f, record, None, now, tail);
            for (index, (value, row, site)) in args.into_iter().enumerate() {
                let callee = f;
                f = self.g.call_from_source(f, value, row, now, tail);
                self.g.argument_site(callee, &site);
                if index < early {
                    let formal = self.g.callable(callee).input;
                    self.g.buffered.push((site, formal));
                }
            }
            return Some(f);
        }
        if let Some(&(value, _, _)) = args.first() {
            self.g.call_site(f, value, tail);
        }
        // A known partial value has a declaration and a fixed arity.
        // An omitted optional argument, if any, is not a value stage.
        if self.g.locals.contains_key(&f) && !optional {
            return Some(self.g.positions(f, args, now, false, tail));
        }
        // A unit domain cannot receive an inserted record. Keep the direct
        // result port so a closed nominal result can retain its type when
        // reopened through this call. Unresolved domains still defer.
        if !optional
            && matches!(args.as_slice(), [(value, _, _)] if self.g.fixed_unit_call(input, *value))
        {
            return Some(self.g.positions(f, args, now, false, tail));
        }
        // A projection or a join need not have its producer's domain
        // yet. An explicit record always settles the plan immediately.
        if let Some(record) = self.g.record_kind(args.first()?.0)
            && (record || optional)
        {
            self.g.plans.push((tail.clone(), !record));
            return Some(self.g.positions(f, args, now, !record, tail));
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
        let (g, value) = self.probe(env, query)?;
        g.record_kind(value)
    }

    // When the enclosing function has no open scheme we can still
    // specialize the known callee with the shapes of the named fields.
    // Run once per such call, outside the public inference graph.
    pub(in super::super::super) fn probe_buffered(
        &self,
        env: &Env,
        callee: &Data,
        tail: &Node,
    ) -> Option<std::collections::HashSet<Node>> {
        let (g, _) = self.probe(env, |src, now| {
            src.schedule.shape_only = true;
            let f = src.global(callee, None)?;
            src.c_call(f, tail, now)
        })?;
        Some(
            g.buffered
                .into_iter()
                .filter_map(|(site, formal)| g.computations.contains_key(&formal).then_some(site))
                .collect(),
        )
    }

    fn probe(
        &self,
        env: &Env,
        query: impl FnOnce(&mut Source<'_, '_>, Id) -> Option<Id>,
    ) -> Option<(Graph, Id)> {
        let mut g = Graph::with_casts(self);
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
            marker: None,
            d: self,
            position: env.position,
            g: &mut g,
            params: &params,
            locals: &locals,
            dots: &mut dots,
            schedule: &mut schedule,
            owner: 0,
            in_arm: false,
        };
        let value = query(&mut src, now)?;
        if !handler::resolve(self, &locals, &mut g, dots, &mut schedule)? {
            return None;
        }
        Some((g, value))
    }
}
