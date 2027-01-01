//! C-style calls share their written argument plan with the emitter.
//! Only strict named expressions are folded into a single record.
use super::*;

impl Graph {
    pub(super) fn direct_call(&self, first: Option<&Node>) -> bool {
        !self.has_casts()
            && first.is_some_and(|p| {
                matches!(
                    p.kind(),
                    K::MlArgument | K::ColonApplicationTail | K::CallTail
                )
            })
    }

    // Stop before a C-style call, which may pack, omit or defer
    // arguments. A C-style head alone can still consume one stage.
    pub(super) fn consumed_prefix(
        &self,
        parts: &mut std::iter::Peekable<impl ExactSizeIterator<Item = Node> + Clone>,
    ) -> usize {
        if !self.direct_call(parts.peek()) {
            return 0;
        }
        if parts.len() == 1 || parts.peek().is_some_and(|p| p.kind() == K::CallTail) {
            return 1;
        }
        parts
            .clone()
            .take_while(|p| matches!(p.kind(), K::MlArgument | K::ColonApplicationTail))
            .count()
    }

    // DirectArrow.project_iff. A fresh builtin declaration has no
    // consumer other than its first positional application.
    pub(super) fn builtin_head(
        &mut self,
        input: Id,
        output: Id,
        latent: Id,
        direct: bool,
    ) -> CallTarget {
        if direct {
            self.direct_stage(graph::Arrow {
                input,
                output,
                latent,
            })
        } else {
            self.arrow(input, output, latent).into()
        }
    }

    // The VM owns the primitive signatures. The enclosing Yulang code
    // constructs options, products and any public associated methods.
    pub(super) fn primitive(
        &mut self,
        op: crate::recursive::branch::primitive::Op,
        direct: usize,
    ) -> CallTarget {
        use crate::recursive::branch::primitive::Op;
        // The declaration is built from the inside out. Only the
        // known prefix can refer to the next stage without a value.
        let stage = |g: &mut Graph, index, input, output: CallTarget, latent| {
            if index < direct {
                g.direct_stage(graph::Stage {
                    input,
                    output,
                    latent,
                })
            } else {
                g.arrow(input, output.expect_value(), latent).into()
            }
        };
        let (inputs, outputs) = op.signature();
        let mut output = |ty| {
            if op.list_result() {
                let id = self.port();
                self.pin_list(id, Bound::scalar(ty), true);
                id
            } else {
                self.literal(Bound::scalar(ty))
            }
        };
        let result = if op == Op::Encode {
            // The VM slot holds the representation, not the public type.
            products::opaque(self, text::BYTES, true)
        } else if op == Op::Rows {
            let row = output(Base::Str);
            self.list(row, true)
        } else if let [ty] = outputs {
            output(*ty)
        } else {
            let fields = outputs
                .iter()
                .enumerate()
                .map(|(i, &ty)| (Field::Index(i), output(ty)))
                .collect();
            let tuple = self.port();
            self.product(tuple, fields, true);
            tuple
        };
        let mut result = CallTarget::Value(result);
        let inputs = if op == Op::SliceRange {
            let range = self.port();
            self.require(range, Bound::RANGE);
            let row = self.row();
            result = stage(self, 1, range, result, row);
            &inputs[..1]
        } else if op == Op::Project {
            let field_list = self.port();
            self.pin_list(field_list, Bound::scalar(Base::Str), false);
            let table = self.list(field_list, false);
            let latent = self.row();
            result = stage(self, 1, table, result, latent);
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
            result = stage(self, index, input, result, latent);
        }
        result
    }
}

impl Source<'_, '_> {
    pub(super) fn c_call(&mut self, f: CallTarget, tail: &Node, now: Id) -> Option<Id> {
        let call = apply::Arguments::read(tail).ok()?;
        let input = f.callable(self.g).input;
        let optional = self.g.automatic.contains(&input);
        let mut fields = Product::new();
        let mut sites = Product::new();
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
                let key = Field::Name(name);
                if self.g.has_casts() {
                    sites.entry(key.clone()).or_insert((value, arg));
                }
                fields.entry(key).or_insert(value);
            } else {
                let (value, row) = self.actual_computation(&arg, now)?;
                early += usize::from(index < call.named_end);
                args.push((value, row, arg));
            }
        }
        if call.named_end != 0 {
            let record = self.g.port();
            self.g.product(record, fields, true);
            self.g.construction_fields(record, sites);
            let record = self.g.constructor_record(record, input);
            let mut f = self.g.call_from_source(f, record, None, now, tail);
            for (index, (value, row, site)) in args.into_iter().enumerate() {
                let callee = CallTarget::Value(f);
                let input = self.g.constructor_argument(callee, value, &site);
                f = self.g.call_from_source(f.into(), input, row, now, tail);
                self.g.argument_site(callee, &site);
                if index < early {
                    let formal = callee.callable(self.g).input;
                    self.g.buffered.push((site, formal));
                }
            }
            return Some(f);
        }
        if let Some(&(value, _, _)) = args.first() {
            self.g.call_site(f, value, tail);
        }
        // §3.3. A known partial has fixed arity. A non-record domain
        // also rules out insertion, independently of the actual argument.
        // Keep the result connected: an omission probe would otherwise
        // have to solve consumers (e.g. comparisons) without their input.
        if !optional
            && (f.value().is_some_and(|i| self.g.locals.contains_key(&i))
                || self.g.record_kind(input) == Some(false)
                || self.g.invariant_input(input))
        {
            return Some(self.g.positions(f, args, now, false, tail));
        }
        // A projection or a join need not have its producer's domain
        // yet. An explicit record always settles the plan immediately.
        let first = args.first()?.0;
        let record = self
            .g
            .record_kind(first)
            .or_else(|| self.g.direct_record_argument(first, input).then_some(true));
        if let Some(record) = record
            && (record || optional)
        {
            self.g.plans.push((tail.clone(), !record));
            return Some(self.g.positions(f, args, now, !record, tail));
        }
        let result = self.g.port();
        self.g.await_method(result);
        self.g.pending_calls.push(defaults::Pending {
            site: tail.clone(),
            input,
            callee: f,
            args,
            now,
            result,
            block_draws: Vec::new(),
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
        self.probe_record(env, node, |src, now| src.actual(node, now))
    }

    pub(in super::super::super) fn record_group(
        &self,
        env: &Env,
        group: Group<'_>,
    ) -> Option<bool> {
        if let Group::Operand([n]) = &group {
            return self.record_argument(env, n);
        }
        let site = group.first()?;
        self.probe_record(env, site, |src, now| src.group(group, now))
    }

    fn probe_record(
        &self,
        env: &Env,
        site: &Node,
        query: impl FnOnce(&mut Source<'_, '_>, Id) -> Option<Id>,
    ) -> Option<bool> {
        let (g, value) = self.probe(env, site, query)?;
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
        let (g, _) = self.probe(env, tail, |src, now| {
            src.schedule.shape_only = true;
            let f = src.global(callee, None)?;
            src.c_call(f.into(), tail, now)
        })?;
        Some(
            g.buffered
                .into_iter()
                .filter_map(|(site, formal)| g.computations.contains_key(&formal).then_some(site))
                .collect(),
        )
    }

    pub(super) fn probe(
        &self,
        env: &Env,
        site: &Node,
        query: impl FnOnce(&mut Source<'_, '_>, Id) -> Option<Id>,
    ) -> Option<(Graph, Id)> {
        let mut g = Graph::with_casts(self, site);
        let now = g.row();
        let mut schedule = Schedule::default();
        let mut dots = Vec::new();
        let mut params = LexicalPorts::new();
        for (name, v) in env.names.iter() {
            let id = match v {
                Data::Function(f) if let Some(s) = f.inferred.get() => s.instantiate(&mut g),
                _ => g.constant(v).unwrap_or_else(|| g.port()),
            };
            params.insert(name, id);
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

#[cfg(test)]
mod primitive_tests {
    use super::*;
    use crate::recursive::branch::primitive::Op;

    #[test]
    fn builtin_prefixes_stop_exactly_at_the_first_unsupplied_stage() {
        for op in [
            Op::IntMod,
            Op::Partition,
            Op::Split,
            Op::SliceRange,
            Op::Project,
        ] {
            let arity = op.source_arity();
            let mut full = Graph::default();
            let root = full.primitive(op, 0);
            for requested in 0..=arity + 1 {
                let mut g = Graph::default();
                let mut short = g.primitive(op, requested);
                let mut long = root;
                let hidden = requested.min(arity);
                assert_eq!(full.next_port(), g.next_port() + hidden);
                for i in 0..arity {
                    assert_eq!(short.value().is_none(), i < hidden);
                    let a = long.arrow(&full).unwrap();
                    let b = short.arrow(&g).unwrap();
                    // Inner arrows come before this input in allocation order.
                    assert_eq!(a.input, b.input + hidden.saturating_sub(i + 1));
                    assert_eq!(a.latent, b.latent);
                    long = a.output;
                    short = b.output;
                }
                assert_eq!(long.expect_value(), short.expect_value());
            }
        }
    }

    #[test]
    fn direct_builtin_keeps_the_same_input_result_and_latent_row() {
        for op in [
            Op::Trim,
            Op::IntMod,
            Op::Partition,
            Op::Split,
            Op::SliceRange,
            Op::Project,
        ] {
            let mut full = Graph::default();
            let root = full.primitive(op, 0);
            assert!(root.value().is_some());
            let mut direct = Graph::default();
            let head = direct.primitive(op, 1);
            assert!(head.value().is_none());
            let mut l = root.arrow(&full);
            let mut r = head.arrow(&direct);
            for _ in 0..op.source_arity() {
                let a = l.unwrap();
                let b = r.unwrap();
                assert_eq!((a.input, a.output, a.latent), (b.input, b.output, b.latent));
                l = a.output.arrow(&full);
                r = b.output.arrow(&direct);
            }
            assert!(l.is_none() && r.is_none());
        }
    }
}
