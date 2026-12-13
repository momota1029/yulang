//! One static region per installed handler. Every successful arm
//! transfers a value to the same join. The continuation of a plain
//! resume returns the raw action result, skipping the value arms.
use super::*;

impl Driver<'_> {
    pub(in super::super) fn install(
        &mut self,
        caller: &Env,
        local: Env,
        spec: Rc<Template>,
        site: &Node,
        action: impl FnOnce(&mut Self, &mut Env) -> Check<Data>,
    ) -> Check<Data> {
        let owner = self.steps.len();
        let first = self.cells.len();
        self.steps.push(Step::Jump(usize::MAX));
        let start = self.effects.sends.len();
        self.effects.active.push(owner);
        let mut inside = caller.clone();
        inside.visible.push(owner);
        let value = action(self, &mut inside)?;
        let raw = match spec.ty {
            Some(ty) => self.typed_port(value, ty, site)?,
            None => self.port(value, site)?,
        };
        self.effects.active.pop();
        let mut action = self.effects.sends.split_off(start);
        let choices = choice_edges(owner, &self.steps);
        mark_loops(owner, &self.steps, &mut action, &choices);
        let body_end = self.cells.len();
        let stop = self.steps.len();
        let mut results = Vec::new();
        self.emit_control(Control::Yield(owner));
        if spec.values.is_empty() {
            self.finish_arm(owner, raw, &mut results);
        } else {
            let mut covered = false;
            for arm in &spec.values {
                let mut env = local.clone();
                let (miss, total) = self.arm_gate(&mut env, arm, raw.data(spec.ty), None)?;
                covered |= total;
                let value = self.expr(&mut env, &arm.body)?;
                let source = self.port(value, &arm.body)?;
                self.finish_arm(owner, source, &mut results);
                for jump in miss {
                    self.patch(jump);
                }
            }
            if !covered {
                return Err(error(site, Cause::NonExhaustiveCase));
            }
        }
        // Seed recursive calls from normal returns. At the final join we
        // also connect every recursive result to the complete output.
        let wrapped = self.join_arms(&results, site)?;
        let mut clauses = Vec::new();
        let mut suffixes = HashMap::new();
        let mut covered = std::collections::HashSet::new();
        for (id, arm, k) in &spec.operations {
            let sig = &self.effects.catalog.ops[*id];
            let (input, reply) = (sig.input, sig.output);
            let payload = self.fresh_port(input);
            clauses.push(Clause {
                operation: *id,
                payload: payload.slot(),
                entry: self.steps.len(),
            });
            let mut env = local.clone();
            let continuation = if k != "_" {
                let suffix = suffixes
                    .entry(*id)
                    .or_insert_with(|| residual(&self.steps[..stop], &action, *id, owner, &choices))
                    .clone();
                Some((
                    k.as_str(),
                    Data::Resume(Rc::new(Resumption {
                        spec: spec.clone(),
                        owner,
                        reply,
                        raw,
                        wrapped,
                        suffix,
                    })),
                ))
            } else {
                None
            };
            let (miss, total) =
                self.arm_gate(&mut env, arm, payload.data(Some(input)), continuation)?;
            if total {
                covered.insert(*id);
            }
            let value = self.expr(&mut env, &arm.body)?;
            let source = self.port(value, &arm.body)?;
            self.finish_arm(owner, source, &mut results);
            if !miss.is_empty() {
                for jump in miss {
                    self.patch(jump);
                }
                self.emit_control(Control::Pass(owner));
            }
        }
        // A partial or guarded operation pattern still has a forwarding
        // path, even when its actual payload happened to match.
        self.effects.sends.extend(
            action
                .into_iter()
                .filter(|q| !covered.contains(&q.operation) || q.hidden.contains(&owner)),
        );
        let out = self.join_arms(&results, site)?;
        if let Some(uses) = self.effects.recursive.remove(&owner) {
            let output = out.slot().ok_or_else(|| mismatch(site))?;
            self.weak.ties.extend(uses.into_iter().map(|i| (output, i)));
        }
        let code = Code {
            first,
            body_end,
            limit: self.cells.len(),
            value: raw.slot(),
            out: out.slot(),
            after: self.steps.len(),
            clauses,
        };
        self.steps[owner] = Step::Handler(Box::new(Control::Enter(code)));
        let result = out.data(None);
        match &spec.result {
            Some(ty) if identifier(ty).ok().as_deref() != Some("_") => {
                self.expect(result, ty, site)
            }
            _ => Ok(result),
        }
    }

    fn finish_arm(&mut self, owner: usize, source: Port, results: &mut Vec<Port>) {
        if !matches!(source, Port::Never) {
            self.emit_control(Control::Finish {
                owner,
                result: source.slot(),
            });
            results.push(source);
        }
    }

    fn join_arms(&mut self, values: &[Port], site: &Node) -> Check<Port> {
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
        let mut rows = Vec::new();
        for p in &values[1..] {
            let i = p.slot().ok_or_else(|| mismatch(site))?;
            rows.push((Expr::Literal(Value::Bit(false)), Expr::Read(i + 1)));
        }
        let initial = Expr::Read(first.slot().ok_or_else(|| mismatch(site))? + 1);
        let expr = if rows.is_empty() {
            initial
        } else {
            Expr::Select(rows, Box::new(initial))
        };
        Ok(Port::Scalar(self.transfer_cell(expr)))
    }

    fn arm_gate(
        &mut self,
        env: &mut Env,
        arm: &catalog::Arm,
        subject: Data,
        continuation: Option<(&str, Data)>,
    ) -> Check<(Vec<usize>, bool)> {
        let mut miss = Vec::new();
        let mut total = true;
        if let Some(pat) = &arm.pattern {
            let found = self.match_pattern(env, &subject, pat)?;
            total = found.total;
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
            let gate = self.expr(env, guard)?;
            miss.push(self.unless(gate, guard)?);
            total = false;
        }
        Ok((miss, total))
    }
}

// A junction can retry the suffix strictly after an offer. It does
// not re-evaluate the earlier operands of the comparison.
fn choice_edges(owner: usize, steps: &[Step]) -> HashMap<usize, Vec<usize>> {
    let mut choices = HashMap::<usize, Vec<usize>>::new();
    for (pc, step) in steps.iter().enumerate().skip(owner + 1) {
        if let Step::Offer { end, .. } = step {
            choices.entry(*end).or_default().push(pc + 1);
        }
    }
    choices
}

// A later occurrence with the same operation does not by itself
// imply a cycle. Only a backwards edge enclosing a send can repeat it.
// Carry this fact when a resume summarizes several sites at one PC.
fn mark_loops(
    owner: usize,
    steps: &[Step],
    action: &mut [Occurrence],
    choices: &HashMap<usize, Vec<usize>>,
) {
    if action.is_empty() {
        return;
    }
    action.sort_by_key(|q| q.pc);
    let mut start = steps.len();
    let mut at = action.len();
    for pc in (owner + 1..steps.len()).rev() {
        if let Step::Jump(target) = steps[pc]
            && target > owner
            && target <= pc
        {
            start = start.min(target);
        }
        if let Step::Resolve { .. } = steps[pc]
            && let Some(target) = choices.get(&pc).and_then(|v| v.first())
        {
            start = start.min(*target);
        }
        while at > 0 && action[at - 1].pc == pc {
            at -= 1;
            action[at].repeats |= start <= pc;
        }
    }
}

// ScriptSuffix.exact. Start after each matching request, not at
// the request. Only a back edge can revisit the very same send.
// Each distinct operation shares a traversal across all its arms.
fn residual(
    steps: &[Step],
    action: &[Occurrence],
    id: usize,
    owner: usize,
    choices: &HashMap<usize, Vec<usize>>,
) -> Rc<[Occurrence]> {
    let mut todo = Vec::new();
    // One resume instruction can stand for several successive requests
    // from an earlier continuation. Retain their source order at this site.
    let mut earliest = HashMap::new();
    for (i, q) in action.iter().enumerate() {
        if q.operation == id && !q.hidden.contains(&owner) {
            todo.push(q.pc + 1);
            earliest.entry(q.pc).or_insert(i);
        }
    }
    if todo.is_empty() {
        return Rc::from([]);
    }
    let mut live = vec![false; steps.len() - owner];
    while let Some(pc) = todo.pop() {
        if pc <= owner || pc >= steps.len() || std::mem::replace(&mut live[pc - owner], true) {
            continue;
        }
        match &steps[pc] {
            Step::Jump(target) => {
                todo.push(*target);
                continue;
            }
            Step::Unless { target, .. } => todo.push(*target),
            Step::Resolve { .. } => {
                if let Some(xs) = choices.get(&pc) {
                    todo.extend(xs);
                }
            }
            Step::Handler(op) => match op.as_ref() {
                Control::Enter(h) => todo.extend(h.clauses.iter().map(|c| c.entry)),
                Control::Finish { owner: id, .. } => {
                    if let Step::Handler(op) = &steps[*id]
                        && let Control::Enter(h) = op.as_ref()
                    {
                        todo.push(h.after);
                    }
                    continue;
                }
                _ => (),
            },
            _ => (),
        }
        todo.push(pc + 1);
    }
    let mut out = Vec::new();
    for (i, q) in action.iter().enumerate() {
        let same = earliest.get(&q.pc);
        let reached = live[q.pc - owner];
        if reached || same.is_some_and(|n| i > *n || q.repeats) {
            out.push(q.clone());
        }
    }
    out.into()
}
