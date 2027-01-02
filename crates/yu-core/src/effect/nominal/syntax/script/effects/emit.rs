//! One static region per installed handler. Every successful arm
//! transfers a value to the same join. The continuation of a plain
//! resume returns the raw action result, skipping the value arms.
use super::*;

pub(super) struct Action {
    pub owner: usize,
    pub start: usize,
    first: usize,
}

struct Gate {
    miss: Vec<usize>,
    total: bool,
    optional: patterns::Optional,
}

impl Driver<'_> {
    pub(super) fn begin_action(&mut self, env: &mut Env, parents: Rc<Vec<u64>>) -> Action {
        let owner = self.steps.len();
        let first = self.cells.len();
        let start = self.effects.sends.len();
        self.steps.push(Step::Jump(owner + 1));
        self.effects.parents.insert(owner, parents);
        self.effects.active.push(owner);
        env.visible.push(owner);
        Action {
            owner,
            first,
            start,
        }
    }

    // A user catch can decline a request or re-emit it when a bare
    // resumption runs. Let the ordinary handler consume that residual.
    // A pure test still has no handler frame at run time.
    pub(in super::super) fn library_condition(
        &mut self,
        env: &mut Env,
        parent: u64,
        spec: Rc<Template>,
        site: &Node,
        run: impl FnOnce(&mut Self, &mut Env) -> Check<Data>,
    ) -> Check<Data> {
        let region = self.begin_action(env, Rc::new(vec![parent]));
        let value = run(self, env)?;
        let owner = region.owner;
        env.visible.pop(owner);
        let needed = self.effects.sends[region.start..].iter().any(|q| {
            self.effects.catalog.ops[q.operation].mark.parent == parent
                && !q.hidden.contains(&owner)
        });
        if !needed {
            self.effects.active.pop();
            self.effects.parents.remove(&owner);
            return Ok(value);
        }
        let mut local = Env::at(spec.position);
        local.inherit(env);
        self.finish_action(region, local, spec, site, value)
    }

    pub(super) fn handler_parents(&self, spec: &Template) -> Rc<Vec<u64>> {
        let mut parents: Vec<_> = spec
            .arms
            .operations
            .iter()
            .map(|(op, _, _)| self.effects.catalog.ops[*op].mark.parent)
            .collect();
        parents.sort_unstable();
        parents.dedup();
        Rc::new(parents)
    }

    pub(in super::super) fn install(
        &mut self,
        caller: &Env,
        local: Env,
        spec: Rc<Template>,
        site: &Node,
        action: impl FnOnce(&mut Self, &mut Env) -> Check<Data>,
    ) -> Check<Data> {
        let parents = self.handler_parents(&spec);
        self.install_with_parents(caller, local, spec, parents, site, action)
    }

    pub(super) fn install_with_parents(
        &mut self,
        caller: &Env,
        local: Env,
        spec: Rc<Template>,
        parents: Rc<Vec<u64>>,
        site: &Node,
        action: impl FnOnce(&mut Self, &mut Env) -> Check<Data>,
    ) -> Check<Data> {
        let mut inside = caller.clone();
        let region = self.begin_action(&mut inside, parents);
        let value = action(self, &mut inside)?;
        self.finish_action(region, local, spec, site, value)
    }

    pub(super) fn finish_action(
        &mut self,
        region: Action,
        local: Env,
        spec: Rc<Template>,
        site: &Node,
        value: Data,
    ) -> Check<Data> {
        // Only arms generate recursive handler code. Nested actions like
        // h (h x) have already finished here. Direct reinstalls emitted a
        // Resume instead. A repeated installation edge on this path needs
        // a recursive procedure, not another inline copy of these arms.
        if self
            .effects
            .emitting_arms
            .iter()
            .any(|(handler, call)| Rc::ptr_eq(handler, &spec) && call == site)
        {
            return Err(unsupported(site));
        }
        self.effects
            .emitting_arms
            .push((spec.clone(), site.clone()));
        let result = self.emit_arms(region, local, spec, site, value);
        self.effects.emitting_arms.pop();
        result
    }

    fn emit_arms(
        &mut self,
        region: Action,
        mut local: Env,
        spec: Rc<Template>,
        site: &Node,
        value: Data,
    ) -> Check<Data> {
        let Action {
            owner,
            first,
            start,
        } = region;
        let value = if let Some(name) = &spec.wrap {
            // Keep the success alternative for checking case arms even
            // when the action cannot return. No instruction can reach
            // this pack after a non-resumable request or a fatal exit.
            Data::Symbol(Tag::Ok(Some(name.clone())), Some(Rc::new(value)))
        } else {
            value
        };
        let mut raw = match spec.ty {
            Some(ty) => self.typed_port(value, ty, site)?,
            None if spec.arms.values.is_empty() => self.return_port(&spec, value, site)?,
            None => self.port(value, site)?,
        };
        // A pending computation writes its result back to the Yield
        // slot. Never overwrite a captured register outside the action.
        if let Port::Scalar(i, tag) = raw
            && i < first
            && !spec.arms.operations.is_empty()
        {
            self.push(Expr::Read(i + 1), Event::Private);
            raw = Port::Scalar(self.cells.len() - 1, tag);
        }
        self.note_late_operations(owner, &spec, start);
        self.effects.active.pop();
        let mut action = self.effects.sends.split_off(start);
        let mut reinstall =
            graph::Reinstall::new(&spec, owner, &self.steps, &mut action, &self.effects.routes);
        self.effects.route(owner, &action, &spec);
        let body_end = self.cells.len();
        let (state, initial) = self.arm_parameters(&mut local, &spec, owner, site)?;
        let mut results = Vec::new();
        let yield_pc = self.steps.len();
        self.emit_control(Control::Yield(owner));
        if spec.arms.values.is_empty() {
            self.finish_arm(owner, raw, &mut results);
        } else {
            let returned = self.open_result(raw, spec.ty, site)?;
            let mut covered = false;
            let mut candidates = patterns::Candidates::matching_tags();
            for arm in &spec.arms.values {
                let mut env = local.clone();
                let Some(Gate {
                    miss,
                    total,
                    optional,
                }) = self.arm_gate(&mut env, arm, &returned, None, None)?
                else {
                    continue;
                };
                covered |= total;
                if !covered && let Some(pat) = &arm.pattern {
                    candidates.add(pat, optional, arm.guard.is_some());
                }
                let catalog::Body::User(body) = &arm.body else {
                    return Err(unsupported(site));
                };
                let value = self.expr(&mut env, body)?;
                let source = self.return_port(&spec, value, body)?;
                self.finish_arm(owner, source, &mut results);
                for jump in miss {
                    self.patch(jump);
                }
            }
            if !covered {
                candidates.check(self, site)?;
            }
        }
        // Seed recursive calls from normal returns. At the final join we
        // also connect every recursive result to the complete output.
        let mut wrapped = self.join_arms(&results, site)?;
        let arm_start = self.effects.sends.len();
        reinstall.publish_returns(
            yield_pc,
            &self.steps,
            &self.effects.routes,
            &self.effects.sends[start..],
        );
        let mut clauses = Vec::new();
        let mut suffixes = HashMap::new();
        let mut incoming = HashMap::<usize, Vec<_>>::new();
        if spec.arms.operations.iter().any(|(id, arm, _)| {
            matches!(arm.body, catalog::Body::Error(_))
                || matches!(
                    self.effects.catalog.ops[*id].input,
                    Ty::Packet(_) | Ty::Nominal(_) | Ty::Param(_)
                )
        }) {
            for q in &action {
                if !q.hidden.contains(&owner) {
                    incoming.entry(q.operation).or_default().push(q.packet);
                }
            }
        }
        let mut covered = std::collections::HashSet::new();
        // Seed recursive cases with every nonresuming clause. An
        // abortive action can leave no normal return as a seed.
        // Dispatch still visits clauses in their original source order.
        let mut order: Vec<_> = spec.arms.operations.iter().enumerate().collect();
        let mut seed = matches!(wrapped, Port::Variant(_) | Port::Never);
        if seed {
            order.sort_by_key(|(_, (_, _, k))| k != "_");
        }
        for (index, (id, arm, k)) in order {
            if seed && k != "_" {
                wrapped = self.join_arms(&results, site)?;
                seed = false;
            }
            let (input, reply) = self.effects.open_signature(*id);
            let packets = incoming.get(id);
            // A wrap builds the full result type, even for a pure
            // action. An up arm may send a new effect only if its
            // source is present. Missing from payloads are represented
            // by the corresponding narrow arms in the same wrapper.
            let generated = matches!(arm.body, catalog::Body::Error(_));
            if generated
                && packets.is_none()
                && (spec.wrap.is_none() || self.effects.catalog.is_link(*id))
            {
                continue;
            }
            // The graph checked this arm against the declaration. Without
            // a visible send there is no closure layout to materialize,
            // and no control edge to enter the arm (including late sends).
            if packets.is_none()
                && (matches!(input, Ty::Nominal(_))
                    || self.effects.catalog.signature(*id).has_callback())
            {
                continue;
            }
            let payload = match (input, packets) {
                (Ty::Packet(_) | Ty::Nominal(_), Some(ps)) => self.packet_input(ps, site)?,
                (Ty::Packet(_), None) => Port::Unit,
                (Ty::Param(_), Some(ps)) if ps.iter().any(Option::is_some) => {
                    self.packet_input(ps, site)?
                }
                _ => self.fresh_port(input),
            };
            self.effects.ports.receive(owner, *id, payload);
            clauses.push((
                index,
                Clause {
                    operation: *id,
                    payload: payload.slot(),
                    entry: self.steps.len(),
                },
            ));
            let mut env = local.clone();
            let continuation = if k != "_" {
                let suffix = suffixes
                    .entry(*id)
                    .or_insert_with(|| reinstall.suffix(&action, *id))
                    .clone();
                Some((
                    k.as_str(),
                    Data::Resume(Rc::new(Resumption {
                        source: None,
                        spec: spec.clone(),
                        owner,
                        operation: *id,
                        reply,
                        raw,
                        yield_pc,
                        wrapped,
                        suffix,
                        state: state.clone(),
                        forward_tail: match (&arm.body, wrapped) {
                            (
                                catalog::Body::User(body),
                                Port::Product(_) | Port::Closure(_) | Port::Never,
                            ) => state::tail_sites(body, &spec.parameters),
                            _ => None,
                        },
                    })),
                ))
            } else {
                None
            };
            let argument = match (input, packets) {
                (Ty::Nominal(_), Some(_)) => self.dispatch(
                    payload.slot().ok_or_else(|| mismatch(site))?,
                    site,
                    |_, v| Ok(v),
                )?,
                (Ty::Packet(id), Some(_)) => self.open_packet(id, payload.data(None), site)?,
                (Ty::Packet(id), None) => self.absent_packet(id, site)?,
                _ => self.open_result(payload, Some(input), site)?,
            };
            let signature = &self.effects.catalog.ops[*id];
            let scalar = match (signature.family.is_none(), signature.input) {
                (true, Ty::Scalar(base)) => Some(base),
                _ => None,
            };
            let Some(Gate { miss, total, .. }) =
                self.arm_gate(&mut env, arm, &argument, continuation, scalar)?
            else {
                self.emit_control(Control::Pass(owner));
                continue;
            };
            if total {
                covered.insert(*id);
            }
            if let Some(entry) = &spec.queue
                && let catalog::Body::User(body) = &arm.body
                && let Some(split) = self.queue_split(&env, body, k == "_")
            {
                if !miss.is_empty() || !total {
                    return Err(unsupported(body));
                }
                let operation = entry.operation;
                let reply = self.effects.catalog.ops[operation].output;
                let suffix = reinstall.suffix(&action, operation);
                let saved = Resumption {
                    source: None,
                    spec: spec.clone(),
                    owner,
                    operation,
                    reply,
                    raw,
                    yield_pc,
                    wrapped,
                    suffix,
                    state: state.clone(),
                    forward_tail: None,
                };
                self.split_shots(&env, split, saved, &mut results)?;
                continue;
            }
            let value = match &arm.body {
                catalog::Body::User(body) => self.expr(&mut env, body)?,
                catalog::Body::Error(route) => {
                    self.route_error(&env, *id, route, argument, site)?
                }
            };
            // A bare [] has no element layout of its own. Instantiate
            // it at the row shape established by the normal return arm.
            let value = if let Data::Sequence(i) = value
                && self.general_empty(i)
                && let Some(shape) = self.column_shape(wrapped)
            {
                self.empty_columns(shape)
            } else {
                value
            };
            let source = self.return_port(&spec, value, site)?;
            // An absent polymorphic payload has no scalar/list layout
            // to contribute to a packed return. Keep actual alternatives
            // for pattern checks. Late recursive sends are in action.
            let disjoint = matches!(
                (wrapped, source),
                (Port::Product(_), Port::Scalar(_, _)) | (Port::Scalar(_, _), Port::Product(_))
            ) || (wrapped.packet().is_some() && matches!(source, Port::Pending(_)));
            if disjoint
                && !action
                    .iter()
                    .any(|q| q.operation == *id && !q.hidden.contains(&owner))
            {
                // Finish itself would write to the incompatible slot.
                self.emit_control(Control::Pass(owner));
            } else {
                self.finish_arm(owner, source, &mut results);
            }
            if !miss.is_empty() {
                for jump in miss {
                    self.patch(jump);
                }
                self.emit_control(Control::Pass(owner));
            }
        }
        let out = self.join_arms(&results, site)?;
        // Only returning branches determine the result of a tail cycle.
        // This also preserves unit (no register) and compound results.
        if let Some(sites) = self.effects.forwards.remove(&owner) {
            for (resume, finish) in sites {
                let Step::Handler(op) = &mut self.steps[resume] else {
                    unreachable!()
                };
                let Control::Resume { dest, .. } = op.as_mut() else {
                    unreachable!()
                };
                *dest = out.slot();
                let Step::Handler(op) = &mut self.steps[finish] else {
                    unreachable!()
                };
                let Control::Finish { result, .. } = op.as_mut() else {
                    unreachable!()
                };
                *result = out.slot();
            }
        }
        let keys = if let (Port::Closure(seed), Port::Closure(result)) = (wrapped, out) {
            self.complete_returns(seed, result, site)?
        } else {
            Vec::new()
        };
        self.close_replies(owner, &spec, &mut action, &suffixes, arm_start);
        self.defer_shots(owner, &action, yield_pc, &covered);
        let arm_end = self.effects.sends.len();
        let mut families = Vec::new();
        if let Some(uses) = self.effects.recursive.remove(&owner) {
            if let (Port::Variant(seed), Port::Variant(result))
            | (Port::Product(seed), Port::Product(result)) = (wrapped, out)
            {
                families = self.recursive_cases(owner, seed, result, site)?;
            } else {
                let output = out.slot().ok_or_else(|| mismatch(site))?;
                for i in uses {
                    self.same_layout(output, i, site)?;
                    self.weak.ties.push((output, i));
                }
            }
        }
        clauses.sort_unstable_by_key(|(i, _)| *i);
        let clauses = clauses.into_iter().map(|(_, c)| c).collect();
        let limit = self.cells.len();
        self.complete_thunks(owner, &families, &action, site)?;
        self.effects.parents.remove(&owner);
        let mut code = Code {
            collect: None,
            snapshot: true,
            first,
            body_end,
            initial,
            limit,
            extent: self.cells.len(),
            value: raw.slot(),
            out: out.slot(),
            after: self.steps.len(),
            clauses,
        };
        code.snapshot = !code.tail_only(owner, &self.steps);
        let routes = self.effects.routes.entry(owner).or_default();
        routes.capture(owner, &action, &code.clauses, &covered);
        // For a tail reinstall with no arm effects, the direct successor
        // of each send already represents its continuation. Connecting
        // all send sites to every other site would invent cycles.
        if !code.snapshot
            && self.effects.sends[arm_start..arm_end].iter().all(|q| {
                matches!(&self.steps[q.pc], Step::Handler(op) if matches!(op.as_ref(),
                Control::Resume { owner: id, wrap: true, .. } if *id == owner))
            })
        {
            routes.wraps.clear();
            self.effects.sends.drain(arm_start..arm_end);
        }
        reinstall.record_suspended(&self.steps, &action, &covered, routes);
        // A guarded or partial arm still has a forwarding path.
        self.effects.sends.extend(
            action
                .into_iter()
                .filter(|q| !covered.contains(&q.operation) || q.hidden.contains(&owner)),
        );
        self.steps[owner] = Step::Handler(Box::new(Control::Enter(code)));
        let mut result = self.open_result(out, None, site)?;
        for key in keys.into_iter().rev() {
            result = Data::Restricted(key, Rc::new(result));
        }
        match &spec.result {
            Some(ty)
                if spec
                    .definition
                    .as_ref()
                    .is_some_and(|f| f.inferred.get().is_some())
                    && product::value_variable(ty).is_some() =>
            {
                Ok(result)
            }
            Some(ty) if identifier(ty).ok().as_deref() != Some("_") => {
                let body = spec.definition.as_ref().map_or(ty, |f| &f.body);
                let header = spec
                    .definition
                    .as_ref()
                    .is_some_and(|f| f.inferred.get().is_some());
                self.writes(ty, site, body, |d| d.expect_in(result, ty, site, header))
            }
            _ => Ok(result),
        }
    }

    pub(super) fn finish_arm(&mut self, owner: usize, source: Port, results: &mut Vec<Port>) {
        if !matches!(source, Port::Never) {
            self.emit_control(Control::Finish {
                owner,
                result: source.slot(),
            });
            results.push(source);
        }
    }

    pub(super) fn join_arms(&mut self, values: &[Port], site: &Node) -> Check<Port> {
        let Some(first) = values.first() else {
            return Ok(Port::Never);
        };
        if matches!(first, Port::Unit) {
            return if values.iter().all(|p| matches!(p, Port::Unit)) {
                Ok(Port::Unit)
            } else {
                Err(mismatch(site))
            };
        }
        if values
            .iter()
            .any(|p| matches!(p, Port::Closure(_) | Port::Variant(_) | Port::Product(_)))
        {
            return self.join_closures(values, site);
        }
        let mut kind = *first;
        let mut joined = first.scalar_tag();
        let mut slots = Vec::with_capacity(values.len());
        let first = first.slot().ok_or_else(|| mismatch(site))?;
        for &p in values {
            let slot = p.slot().ok_or_else(|| mismatch(site))?;
            if first != slot {
                self.same_layout(first, slot, site)?;
            }
            if matches!(kind, Port::Pending(_)) {
                kind = p;
            }
            if !slots.is_empty() {
                joined = joined.join(p.scalar_tag());
            }
            slots.push(slot);
        }
        let out = self.copy_port(kind, super::super::lists::center(&slots));
        if let Port::Scalar(i, _) = out {
            return Ok(Port::Scalar(i, joined));
        }
        if let Port::Sequence(to) | Port::Pending(to) = out {
            let source = kind.slot();
            self.list_links.extend(
                slots
                    .into_iter()
                    .filter_map(|i| (Some(i) != source).then_some((to, i))),
            );
        }
        Ok(out)
    }

    fn arm_gate(
        &mut self,
        env: &mut Env,
        arm: &catalog::Arm,
        subject: &Data,
        continuation: Option<(&str, Data)>,
        scalar_operation: Option<Base>,
    ) -> Check<Option<Gate>> {
        let mut miss = Vec::new();
        let mut total = true;
        let mut optional = Vec::new();
        if let Some(pat) = &arm.pattern {
            let found = match scalar_operation {
                Some(input) => self.match_operation_scalar(env, subject, pat, input)?,
                None => self.match_pattern(env, subject, pat)?,
            };
            if found.impossible() {
                return Ok(None);
            }
            total = found.total;
            optional = found.optional;
            for (id, value) in found.bindings {
                if continuation.as_ref().is_some_and(|(k, _)| id == *k) {
                    return Err(error(pat, Cause::Duplicate(id)));
                }
                env.insert(id, value);
            }
            if !matches!(found.test, Data::Scalar(_, Expr::Literal(Value::Bit(true)))) {
                miss.push(self.unless(found.test, pat)?);
            }
        }
        if let Some((k, value)) = continuation {
            env.insert(k.to_owned(), value);
        }
        if let Some(guard) = &arm.guard {
            let gate = self.condition_expr(env, guard)?;
            miss.push(self.unless(gate, guard)?);
            total = false;
        }
        Ok(Some(Gate {
            miss,
            total,
            optional,
        }))
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_tail_call_returning_the_product_keeps_no_arm_frame() {
        let source = include_str!("../../../../../../../../examples/10_effect_handler.yu");
        let code = Prelude::standard()
            .unwrap()
            .compile_script(source.into())
            .unwrap();
        let steps = code.steps.read();
        let entry = steps
            .iter()
            .find_map(|step| match step {
                Step::Handler(op) => match op.as_ref() {
                    Control::Enter(h) if !h.initial.is_empty() => Some(h),
                    _ => None,
                },
                _ => None,
            })
            .expect("stateful handler");
        assert!(!entry.snapshot);
    }

    #[test]
    fn only_straight_tail_reinstallation_omits_the_local_copy() {
        let prelude = Prelude::standard().unwrap();
        for (body, copy) in [
            ("h (k 1)", false),
            ("h (k 1) + h (k 2)", true),
            ("k 1 + k 2", true),
            ("{my x = h (k 1); x+1}", true),
        ] {
            let text = format!(
                "act ask:\n    our get: () -> int\nmy h (a:[ask] _) = catch a: ask::get(), k -> {body}\nh (ask::get() + 3)"
            );
            let s = prelude.compile_script(text.into()).unwrap();
            let steps = s.steps.read();
            let mode = steps.iter().find_map(|step| match step {
                Step::Handler(op) => match op.as_ref() {
                    Control::Enter(h) => Some(h.snapshot),
                    _ => None,
                },
                _ => None,
            });
            assert_eq!(mode, Some(copy), "{body}");
        }
    }
}
