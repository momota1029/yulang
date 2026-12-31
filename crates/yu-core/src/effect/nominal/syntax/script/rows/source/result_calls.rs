//! Receiver-free members use the same argument stages, flow graph and
//! latent effects as ordinary functions. Resolve only after closing all
//! constraints, including the surrounding result annotation.
use super::*;
use result_members::{Instance, Signature};

#[derive(Clone)]
pub(in super::super) struct ResultCall {
    pub site: Node,
    pub path: Vec<u32>,
    pub signature: Arc<Signature>,
    pub inputs: Vec<Id>,
    pub result: Id,
    pub opened: Option<Id>,
    pub choice: Option<usize>,
}

impl Source<'_, '_> {
    pub(super) fn result_member(&mut self, signature: &Arc<Signature>, site: &Node) -> Option<Id> {
        let mut vars = HashMap::new();
        let inputs = signature
            .inputs
            .iter()
            .map(|t| self.g.term_port(self.d, t, &mut vars, false, None))
            .collect::<Option<Vec<_>>>()?;
        let result = self
            .g
            .term_port(self.d, &signature.result, &mut vars, true, None)?;
        let mut root = result;
        for (i, input) in inputs.iter().rev().enumerate() {
            let effects = self.g.row();
            if i == 0 {
                self.g.offer(effects, &signature.effects);
            }
            root = self.g.arrow(*input, root, effects);
        }
        self.g
            .result_calls
            .get_or_insert_default()
            .push(ResultCall {
                site: site.clone(),
                opened: None,
                path: Vec::new(),
                signature: signature.clone(),
                inputs,
                result,
                choice: None,
            });
        Some(root)
    }
}

impl ResultCall {
    fn select(&self, d: &Driver<'_>, g: &Graph) -> Check<Option<usize>> {
        let mut vars = HashMap::new();
        let member = &self.signature;
        let bad = || mismatch(&self.site);
        let actual = g.constructor_at(d, self.result).ok_or_else(bad)?;
        if !member.result.constrain(&actual, &mut vars) {
            return Err(bad());
        }
        // The key must already follow from the result. Arguments can
        // check it and refine independently quantified variables.
        let chosen = d.attached.results.select(d, member, &self.site, &vars)?;
        for (ty, &port) in member.inputs.iter().zip(&self.inputs) {
            if let Some(actual) = g.constructor_at(d, port)
                && !ty.constrain(&actual, &mut vars)
            {
                return Err(bad());
            }
        }
        Ok(chosen)
    }
}

impl Graph {
    pub(super) fn result_choices(&mut self, d: &Driver<'_>) -> Check<()> {
        let Some(mut requests) = self.result_calls.take() else {
            return Ok(());
        };
        for call in requests.iter_mut() {
            call.choice = call.select(d, self).map_err(|e| d.locate(&call.site, e))?;
            if call.choice.is_none() && self.members.is_empty() && self.initializer.is_none() {
                return Err(d.locate(
                    &call.site,
                    error(
                        &call.site,
                        Cause::UnresolvedResult(call.signature.name.clone()),
                    ),
                ));
            }
        }
        self.result_calls = Some(requests);
        Ok(())
    }
}

impl Graph {
    pub(super) fn take_result_plans(&mut self, d: &Driver<'_>) -> Vec<(Node, Vec<u32>, Data)> {
        let mut plans = self
            .local_result_plans
            .take()
            .map(|p| *p)
            .unwrap_or_default();
        if let Some(mut requests) = self.result_calls.take() {
            for r in requests.drain(..) {
                let value = match r.choice {
                    Some(i) => d.attached.results.value(i).clone(),
                    None if self.initializer.is_some_and(|v| self.is_arrow(v))
                        && r.path.is_empty() =>
                    {
                        apply::OpenMember::value(&r.site, r.signature.inputs.len())
                    }
                    None => continue,
                };
                plans.push((r.site, r.path, value));
            }
        }
        plans
    }
}

impl Driver<'_> {
    pub(super) fn publish_results(&mut self, g: &mut Graph) {
        if g.local_result_plans.is_none() && g.result_calls.is_none() {
            return;
        }
        for (site, path, value) in g.take_result_plans(self) {
            Rc::make_mut(self.decisions.result_members.entry(site).or_default())
                .insert(&path, value);
        }
    }

    // Every implementation must work for an arbitrary member variable.
    // Share rigid ports between the arguments and the promised result.
    pub(in super::super::super) fn check_result_member(
        &mut self,
        instance: &Instance,
    ) -> Check<()> {
        let signature = &instance.signature;
        let f = &instance.function;
        let expr = &f.body;
        let mut g = Graph::with_casts(self, expr);
        let substitutions = signature
            .parameters
            .iter()
            .cloned()
            .zip(instance.key.iter().cloned())
            .collect();
        let boundary = g.port();
        let mut vars = HashMap::new();
        let mut params = LexicalPorts::new();
        for (arg, ty) in f.params.iter().zip(&signature.inputs) {
            let concrete = ty.subst(&substitutions);
            let port = g
                .term_port(self, &concrete, &mut vars, true, Some(boundary))
                .ok_or_else(|| unsupported(expr))?;
            match arg {
                Param::Unit if concrete == kinds::Term::known(kinds::Constructor::Unit) => (),
                Param::Pattern {
                    node,
                    effective,
                    computation: false,
                    ..
                } => {
                    let shape = effective.open(node).ok_or_else(|| unsupported(node))?;
                    if !shape.aliases.is_empty() || shape.head.kind() != K::IdentifierPattern {
                        return Err(unsupported(node));
                    }
                    if let Some(ty) = &shape.annotation {
                        annotate_value(self, &mut g, port, ty, false)
                            .ok_or_else(|| unsupported(ty))?;
                    }
                    let key = identifier(&shape.head)?;
                    if key != "_" && params.insert(&key, port).is_some() {
                        return Err(error(node, Cause::Duplicate(key)));
                    }
                }
                _ => return Err(mismatch(&instance.site)),
            }
        }
        let result = signature.result.subst(&substitutions);
        let expected = g
            .term_port(self, &result, &mut vars, false, Some(boundary))
            .ok_or_else(|| unsupported(expr))?;
        let now = g.row();
        let mut schedule = Schedule::default();
        let mut dots = Vec::new();
        let locals = HashMap::new();
        let mut source = Source {
            marker: None,
            d: self,
            position: f.position,
            params: &params,
            locals: &locals,
            g: &mut g,
            dots: &mut dots,
            in_arm: false,
            owner: 0,
            schedule: &mut schedule,
        };
        let Some(out) = source.expr(expr, now) else {
            return Err(schedule
                .invalid
                .or(schedule.missing)
                .unwrap_or_else(|| unsupported(expr)));
        };
        g.settle(out);
        g.flow(out, expected);
        if let Some(ty) = &f.result {
            annotate_value(self, &mut g, out, ty, false).ok_or_else(|| unsupported(ty))?;
        }
        let solved = handler::resolve(self, &locals, &mut g, dots, &mut schedule);
        if let Some(e) = schedule.invalid.or(schedule.missing) {
            return Err(e);
        }
        let attached::Row::Fixed(allowed) = &signature.effects else {
            return Err(unsupported(expr));
        };
        if solved != Some(true) || methods::unresolved(&g) || !g.covered(now, &[]) {
            return Err(methods::inconsistent(self, &g, expr));
        }
        methods::bounded(self, &g, now, allowed, expr)?;
        self.publish_plans(&mut g);
        Ok(())
    }
}

// A reusable scheme contains ordered paths, never a red source node or
// a process-local dictionary index. The caller solves a fresh obligation.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(in super::super) struct ResultRequirement {
    pub signature: Arc<Signature>,
    pub path: Vec<u32>,
    pub inputs: Vec<Ty>,
    pub result: Ty,
}

impl ResultRequirement {
    pub(in super::super) fn open(
        &self,
        site: &Node,
        root: Id,
        g: &mut Graph,
        instance: &mut super::super::Instance<'_>,
    ) {
        let inputs = self
            .inputs
            .iter()
            .map(|t| instance.open(g, t, true))
            .collect();
        let result = instance.open(g, &self.result, false);
        g.result_calls.get_or_insert_default().push(ResultCall {
            site: site.clone(),
            opened: Some(root),
            signature: self.signature.clone(),
            inputs,
            result,
            path: self.path.clone(),
            choice: None,
        });
    }
}

// §6.3. A strict initializer has a single dictionary, even if its type
// becomes known only at a later use. Reuse the expression constraints
// in a disposable copy. Never publish future calls, rows or effects.
impl Graph {
    // Only the solved ports of this copy can be consulted. The caller
    // discards all events and plans introduced by subsequent statements.
    pub(in super::super) fn preview_uses<'s>(
        &mut self,
        d: &Driver<'_>,
        uses: ConstructionUses<'_>,
        subsequent: impl Iterator<Item = (usize, &'s Node)>,
    ) -> Option<bool> {
        self.result_calls = None;
        let bindings = uses.bindings;
        let mut params = bindings.clone();
        let locals = HashMap::new();
        let mut schedule = Schedule::default();
        let mut dots = uses.dots.to_vec();
        let mut outer = Source {
            marker: None,
            d,
            position: None,
            params: bindings,
            locals: &locals,
            g: self,
            dots: &mut dots,
            in_arm: false,
            owner: 0,
            schedule: &mut schedule,
        };
        if let Some(i) = outer.g.inferred_cell.take() {
            let (head, value) = outer.g.list_constructions[i].clone();
            let mut now = outer.g.row();
            outer.reference_binding(&mut params, &head, value, &mut now)?;
        }
        for (pos, node) in subsequent {
            let mut src = outer.scoped(&params);
            src.position = Some(pos);
            let now = src.g.row();
            match node.kind() {
                K::BindingStatement if !super::super::super::super::modules::function(node) => {
                    let Some(pat) = node.first_child().and_then(|h| h.first_child()) else {
                        continue;
                    };
                    let Some(body) = node.last_child().and_then(|b| b.first_child()) else {
                        continue;
                    };
                    if let Some(port) = src.initializer(Some(&pat), &body, now) {
                        let mut bound = LexicalPorts::new();
                        if let Some(head) = pat.first_child()
                            && head.kind() == K::IdentifierPattern
                            && tokens(&head)
                                .next()
                                .is_some_and(|t| t.kind() == K::SigilIdentifier)
                        {
                            let mut action = now;
                            src.reference_binding(&mut bound, &head, port, &mut action)?;
                        } else {
                            src.declaration_ports(&pat, port, now, &mut bound);
                        }
                        for (k, &v) in bound.iter() {
                            params.insert(k, v);
                        }
                    }
                }
                K::BindingStatement => {
                    if let Ok(group) = bindings::Group::preview(d, pos, node) {
                        let mut extended = params.clone();
                        if src.local_functions(&mut extended, &group).is_some() {
                            params = extended;
                        }
                    }
                }
                K::OperatorChain | K::ForStatement | K::PostfixIfExpression => {
                    src.expr(node, now);
                }
                _ => (),
            }
        }
        self.result_calls = None;
        handler::solve_body(d, &locals, self, dots, &mut schedule)
    }

    pub(super) fn finish_result_initializer(
        &mut self,
        d: &Driver<'_>,
        position: Option<usize>,
        root: &Node,
        bindings: &LexicalPorts,
    ) -> Check<()> {
        let Some(calls) = self.result_calls.as_deref() else {
            return Ok(());
        };
        let Some(value) = self.initializer else {
            return Ok(());
        };
        if calls.iter().all(|c| c.choice.is_some()) {
            return Ok(());
        }
        if self.is_arrow(value)
            && (d.initializer_is_value(&Env::at(position), root)
                || d.application_mode(&Env::at(position), root)
                    == crate::inference::Instantiation::Fresh
                || calls.iter().all(|r| {
                    r.opened == Some(value)
                        || r.path.is_empty()
                            && r.inputs
                                .first()
                                .is_some_and(|&x| self.arrow_input(value) == Some(x))
                }))
        {
            return Ok(());
        }
        let mut preview = self.clone();
        if let Some((link, i)) = d.link.zip(position) {
            link.without_test_reads(|| {
                preview.preview_uses(
                    d,
                    ConstructionUses {
                        position: i,
                        bindings,
                        dots: &[],
                    },
                    link.subsequent(i),
                )
            });
        }
        for call in self
            .result_calls
            .as_deref_mut()
            .unwrap()
            .iter_mut()
            .filter(|r| r.choice.is_none())
        {
            call.choice = call
                .select(d, &preview)
                .map_err(|e| d.locate(&call.site, e))?;
            if call.choice.is_none() {
                return Err(d.locate(
                    &call.site,
                    error(
                        &call.site,
                        Cause::UnresolvedResult(call.signature.name.clone()),
                    ),
                ));
            }
        }
        Ok(())
    }
}

impl Source<'_, '_> {
    fn bare_member(
        &self,
        env: &LexicalPorts,
        call: &bindings::values::Application,
    ) -> Option<&Arc<Signature>> {
        if call.head.kind() != K::IdentifierExpression {
            return None;
        }
        let name = identifier(&call.head).ok()?;
        Some(match call.arguments.as_slice() {
            [path]
                if path.kind() == K::PathTail
                    && self
                        .d
                        .module_path(self.position, &name, &call.head)
                        .is_none() =>
            {
                self.d.attached.results.member(
                    &name,
                    &identifier(path).ok()?,
                    &call.head,
                    &self.d.attached.bands,
                )?
            }
            [] if !env.contains_key(&name)
                && self
                    .d
                    .global_at(self.position, &name, &call.head)
                    .ok()?
                    .is_none() =>
            {
                self.d
                    .attached
                    .results
                    .imported(self.d, self.position, &name, &call.head)
                    .ok()??
            }
            _ => return None,
        })
    }

    pub(super) fn member_value(&self, env: &LexicalPorts, site: &Node) -> bool {
        !self.d.attached.results.is_empty()
            && site.kind() == K::OperatorChain
            && bindings::values::Application::read(site)
                .is_some_and(|call| self.bare_member(env, &call).is_some())
    }

    pub(super) fn member_template(
        &mut self,
        call: &bindings::values::Application,
    ) -> Option<Rc<stored::Local>> {
        let sig = self.bare_member(self.params, call)?.clone();
        let mut g = Graph::with_casts(self.d, &call.head);
        let mut src = Source {
            marker: None,
            d: self.d,
            position: self.position,
            params: self.params,
            locals: self.locals,
            g: &mut g,
            dots: self.dots,
            in_arm: self.in_arm,
            owner: self.owner,
            schedule: self.schedule,
        };
        let root = src.result_member(&sig, &call.head)?;
        g.initializer = Some(root);
        if !g.solve()? {
            return None;
        }
        let scheme = g.generalize(root)?;
        let prefix = crate::inference::ValuePrefix::new(sig.inputs.iter().map(|_| true));
        self.g.take_plans(self.d, g);
        Some(Rc::new(stored::Local {
            scheme: Arc::new(scheme),
            arguments: Vec::new(),
            prefix,
            applied: 0,
            // Taking a member supplies a function. Its final application can
            // still have effects or fail to return, just like a named lambda.
            lambda_value: !sig.inputs.is_empty(),
        }))
    }
}
