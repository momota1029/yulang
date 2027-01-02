//! §5.2–5.5, Fresh.Effect.ScriptRows.Clauses. One subtraction on the action
//! per catch. Guards, bodies and bare resumptions bypass this edge.
use super::super::super::super::branch::decision::pattern::{self, Atom, Pattern};
use super::*;
mod companion_chain;
mod fields;
mod receivers;
mod roles;
mod supplied;
mod tagged;
mod tuple_projection;

enum Values {
    Catch,
    Case,
    Tag { fallback: bool, present: bool },
}

pub(in super::super) struct ListCase {
    site: Node,
    coverage: patterns::Prepared,
    open: Vec<(Id, Field, u32)>,
}

struct ArmResult {
    exit: Option<Key>,
    covered: bool,
}

#[derive(Clone, Copy)]
pub(super) enum Site {
    Inline,
    Named,
    Function,
}

#[derive(Clone)]
pub(in super::super::super) struct Arm {
    pub pattern: Option<Node>,
    pub guard: Option<Node>,
    pub body: Node,
}
#[derive(Clone)]
pub(in super::super::super) struct Clause {
    pub family: Option<Arc<Family>>,
    pub key: (u64, u64),
    pub arm: Arm,
    pub k: String,
    pub payload: Payload,
    pub reply: Payload,
}
#[derive(Clone)]
pub(in super::super::super) struct Queue {
    pub function: String,
    pub state: String,
    pub reply: Payload,
}
#[derive(Clone)]
pub(in super::super::super) struct Handler {
    pub origin: Option<Rc<effects::Template>>,
    pub queue: Option<Queue>,
    pub position: Option<usize>,
    pub input: Option<Payload>,
    pub values: Vec<Arm>,
    pub operations: Vec<Clause>,
}

// Act methods have no standalone Definition in the ordinary SCC.
// Within one application, explicit calls to the same declaration
// re-enter its ports. Separate applications get fresh ports.
pub(in super::super) struct Reentry {
    pub origin: Rc<effects::Template>,
    pub action: Id,
    pub value: Id,
    pub result: Id,
    pub latent: Id,
}

#[derive(Clone)]
pub(super) struct Dot {
    pub node: Node,
    pub key: Field,
    // Brackets supply an argument. Keep its computation separate
    // until we know whether a field or the strict role receives it.
    pub index: Option<(Id, Option<Id>)>,
    pub in_arm: bool,
    pub owner: usize,
    pub site: (usize, u32),
    pub action: Id,
    pub value: Id,
    pub now: Id,
    pub result: Id,
}

fn method_input(g: &mut Graph, method: graph::Arrow, arg: &effects::MethodArgument) -> Option<Id> {
    let demand = products::method_argument(g, arg, false)?;
    // Returning a selected method preserves its own capture
    // boundary. Forwarding an outer parameter must not acquire it.
    if let Some(grant) = arg.grant() {
        let cb = g.callable(method.input);
        g.grants.insert(cb.latent, grant.clone());
    }
    g.flow(method.input, demand);
    Some(demand)
}

pub(super) fn method_rows(
    g: &mut Graph,
    contract: &attached::Contract,
    latent: Id,
) -> Vec<(usize, Id)> {
    for op in &contract.fixed {
        g.emit(op.clone(), latent);
    }
    let mut rows = Vec::with_capacity(contract.slots.len());
    for &slot in &contract.slots {
        let row = g.row();
        g.dictionary_row(row);
        g.include(row, latent);
        rows.push((slot, row));
    }
    rows
}

// DirectArrow.consume_iff. Selection fixes the first actual argument,
// even if the result is a function that will escape. Instantiate the
// domain, result and row separately at each use. Preserve the value
// boundary for casts, open recursion and non-projectable schemes.
impl Scheme {
    fn receiver_target(&self, g: &mut Graph) -> CallTarget {
        self.instantiate_target(g, None, usize::from(!g.has_casts()))
    }
}

impl Graph {
    fn apply_method(&mut self, method: CallTarget, value: Id, result: Id, now: Id) {
        let output = self.apply_argument(method, value, None, now, None);
        self.select_method(result, output);
        self.flow(output, result);
    }

    fn reference_method(&mut self, receiver: Id, name: &str) -> Option<(MethodPlan, Id)> {
        Some(match name {
            "get" => (MethodPlan::ReadReference, self.reference_get(receiver)),
            "run" | "update" => (MethodPlan::RunReference, self.reference_update(receiver)),
            _ => return None,
        })
    }
}

impl Dot {
    fn apply_fold(&self, g: &mut Graph) {
        g.fold_method(self.value, self.result);
        // Neither the seed nor the step has a written cast target.
        // Both constrain the accumulator in the next selection wave.
        g.release_role_arguments(self.result);
        g.include(self.action, self.now);
    }

    fn apply_method(&self, g: &mut Graph, method: CallTarget) {
        g.apply_method(method, self.value, self.result, self.now);
        g.include(self.action, self.now);
    }

    // Resolve uses in the current wave: an alias can itself be
    // the receiver of another pending dot.
    fn share_field_uses(&self, g: &mut Graph) {
        if let Some(uses) = g.field_uses.remove(&self.result) {
            for site in uses.reads {
                g.flow(self.result, site);
            }
        }
    }

    pub(super) fn select_keyed(
        &self,
        g: &mut Graph,
        signature: Option<(&Arc<attached::Signature>, &attached::Contract)>,
        catalog: &attached::Catalog,
    ) -> Option<()> {
        self.select_input(g, signature, catalog, false)
    }

    pub(super) fn select_input(
        &self,
        g: &mut Graph,
        signature: Option<(&Arc<attached::Signature>, &attached::Contract)>,
        catalog: &attached::Catalog,
        collection: bool,
    ) -> Option<()> {
        let mut member = None;
        let mut projected = None;
        let (key, item, latent) = if let Some((role, contract)) = signature
            && role.unary.is_some()
        {
            member = attached::MemberSite::read(&self.node).map(Arc::new);
            g.include(self.action, self.now);
            // Ordinary arguments are checked at the arrow, independently
            // of receiver resolution. Only application emits the method row.
            let (result, latent) = if contract.projected_pair && self.index.is_none() {
                let first = g.callable(self.result);
                let last = g.callable(first.output);
                projected = Some([first.input, last.input]);
                (last.output, last.latent)
            } else if contract.receiver_input {
                let method = g.callable(self.result);
                g.flow(method.input, self.value);
                g.select_formal(self.result, self.value, None);
                (method.output, method.latent)
            } else if let Some(arg) = &contract.ordinary {
                let method = g.callable(self.result);
                let demand = method_input(g, method, arg)?;
                g.select_formal(self.result, demand, None);
                (method.output, method.latent)
            } else {
                (self.result, self.now)
            };
            // A concrete result belongs to the method signature even
            // while the receiver dictionary is still open. Its demand
            // has no associated value to constrain or share.
            let item = if contract.receiver_result {
                g.flow(self.value, result);
                g.port()
            } else if let Some(value) = contract.value {
                g.supply(result, Bound::scalar(value));
                g.port()
            } else {
                result
            };
            (self.value, item, latent)
        } else if let Some((key, row)) = self.index {
            if let Some(row) = row {
                g.include(row, self.now);
            }
            (key, self.result, self.now)
        } else {
            let method = g.callable(self.result);
            g.include(self.action, self.now);
            (method.input, method.output, method.latent)
        };
        // §6.5. A role key supplies evidence for selecting the
        // associated result. It has no written expectation of its own.
        // Connect its arguments before probing a dot on that result,
        // even in a module with conversions. select_formal above has
        // already handled any declared ordinary argument.
        g.release_role_arguments(self.result);
        // A dot captures the receiver. Brackets also supply the key,
        // so they run the same contract in the current computation.
        let rows =
            signature.map_or_else(Vec::new, |(_, contract)| method_rows(g, contract, latent));
        let declaration = signature.map(|(role, _)| role.clone());
        let wrapper = signature.and_then(|(_, c)| c.wrapper.as_ref());
        let consumed = wrapper.filter(|cmd| cmd.arity > 1).map(|_| g.port());
        let key = if let Some(cmd) = wrapper {
            let inner = g.port();
            let demand = g.wrapped_key(catalog, cmd, inner, consumed, false)?;
            g.flow(key, demand);
            inner
        } else {
            key
        };
        // A command key must occur in a bare field. All list fields
        // therefore constrain the same associated answer invariantly.
        let consumed = consumed
            .zip(wrapper)
            .into_iter()
            .map(|(value, cmd)| {
                if catalog.layouts[&cmd.name].has_list_slots() {
                    (g.list(value, true), true)
                } else {
                    (value, false)
                }
            })
            .chain(projected.into_iter().flatten().map(|id| (id, false)))
            .collect();
        // Inherited dictionaries are premises, never calls. Each has
        // its own associated output and introduces no immediate row.
        if let Some(role) = &declaration
            && role.unary.is_some()
        {
            for parent in catalog.inherited(&role.name) {
                let output = g.port();
                g.elements.push((
                    self.value,
                    Some(Selector {
                        collection: false,
                        explicit: true,
                        consumed: Box::default(),
                        member: None,
                        port: self.value,
                        rows: Vec::new(),
                        declaration: Some(parent.clone()),
                    }),
                    output,
                ));
            }
        }
        if declaration.is_some()
            && !collection
            && wrapper.is_none()
            && self.node.kind() == K::FieldTail
        {
            // A keyed method selects on its argument. Retain the same
            // occurrence when its demand is reopened by another call.
            if member.is_none() {
                member = attached::MemberSite::read(&self.node).map(Arc::new);
            }
            g.direct_input((self.value, key, item), &self.node);
        }
        if declaration.is_none() && self.node.kind() == K::IndexTail {
            member = attached::MemberSite::read(&self.node).map(Arc::new);
            g.representation_site(self.value, &self.node);
            g.direct_input((self.value, key, item), &self.node);
        }
        g.keyed_sites.push(self.node.clone());
        g.elements.push((
            self.value,
            Some(Selector {
                collection,
                explicit: false,
                consumed,
                member,
                port: key,
                declaration,
                rows,
            }),
            item,
        ));
        #[cfg(test)]
        if let Some((receiver, Some(selector), output)) = g.elements.last() {
            attached::output_replay::grounded::demand(
                &self.node,
                (*receiver, selector.port, *output),
            );
        }
        Some(())
    }
}

enum SymbolBinding {
    Unit(String),
    Other { name: String, tag: String },
}

struct LiteralUnitCase {
    argument: Option<Node>,
    bindings: Vec<Option<SymbolBinding>>,
    foreign_units: std::collections::HashSet<String>,
}

impl<'lib> Source<'_, 'lib> {
    // This probe is deliberately graph-free: a rejected shape must not leave
    // any constraints behind before ordinary case elaboration begins.
    fn literal_unit_symbol_case(&self, subject: &Node, arms: &[Arm]) -> Option<LiteralUnitCase> {
        let mut literal = subject.clone();
        let (label, argument) = loop {
            match literal.kind() {
                K::SymbolExpression => break (identifier(&literal).ok()?, None),
                K::OperatorChain => {
                    let mut parts = literal.children();
                    let head = parts.next()?;
                    if head.kind() == K::SymbolExpression
                        && let Some(tail) = parts.next()
                    {
                        if parts.next().is_some()
                            || !matches!(tail.kind(), K::MlArgument | K::CallTail)
                        {
                            return None;
                        }
                        let arg = if tail.kind() == K::CallTail && tail.first_child().is_none() {
                            None
                        } else {
                            let arg = single(&tail).ok()?;
                            if !control::unit_result(arg.clone()) {
                                return None;
                            }
                            Some(arg)
                        };
                        break (identifier(&head).ok()?, arg);
                    }
                }
                K::ParenthesizedExpression if !syntax::comma(&literal) => {}
                _ => return None,
            }
            literal = single(&literal).ok()?;
        };
        let mut covered = false;
        let mut bindings = Vec::with_capacity(arms.len());
        let mut foreign_units = std::collections::HashSet::new();
        for arm in arms {
            let pat = pattern::ungroup(arm.pattern.as_ref()?);
            let mut fields = pat.children();
            let atom = fields.next()?;
            let tag = identifier(&atom).ok()?;
            let matches = match atom.kind() {
                K::SymbolPattern => tag == label,
                K::IdentifierPattern if tag == "_" => true,
                _ => return None,
            };
            let mut binding = None;
            if let Some(tail) = fields.next() {
                if atom.kind() != K::SymbolPattern
                    || !matches!(
                        tail.kind(),
                        K::PatternMlApplicationTail | K::PatternCallTail
                    )
                {
                    return None;
                }
                let child = one(&tail, K::Pattern).ok()?;
                if unit_value_pattern(&child) {
                    if !matches {
                        foreign_units.insert(tag);
                    }
                } else {
                    let name = self
                        .d
                        .binding_name(&one(&child, K::IdentifierPattern).ok()?)
                        .ok()?;
                    if name != "_" {
                        binding = Some(if matches {
                            SymbolBinding::Unit(name)
                        } else {
                            SymbolBinding::Other { name, tag }
                        });
                    }
                }
            } else if !matches {
                // A bare tag pattern has the same payload as `:tag ()`.
                foreign_units.insert(tag);
            }
            if fields.next().is_some() {
                return None;
            }
            covered |= matches && arm.guard.is_none();
            bindings.push(binding);
        }
        covered.then_some(LiteralUnitCase {
            argument,
            bindings,
            foreign_units,
        })
    }

    pub(super) fn case(&mut self, n: &Node, now: Id) -> Option<Id> {
        use super::super::super::super::branch::decision::Case;
        let case = Case::read(n).ok()?;
        if case.label.is_some()
            && let Some(arm) = labels::unit_arm(&case, self.d.types_at(n), &self.d.lib.exports)
        {
            let mut locals = self.params.clone();
            locals.insert(arm.label, self.g.literal(Bound::default()));
            if let Some(name) = arm.binding {
                locals.insert(name, self.g.literal(Bound::UNIT));
            }
            return self.scoped(&locals).expr(&arm.body, now);
        }
        if case.label.is_some() {
            return None;
        }
        // Like source-tagged patterns, nominal payload choices must be
        // validated before coverage can discard an unselected arm.
        for pat in case
            .block
            .children()
            .filter(|a| a.kind() == K::CaseArm)
            .filter_map(|arm| arm.first_child())
        {
            if patterns::has_nominal_payload_choice(&pat) {
                self.d
                    .check_ordinary_choice(&pat)
                    .map_err(|issue| self.schedule.invalid = Some(self.d.locate(&pat, issue)))
                    .ok()?;
            }
        }
        if let Some(plan) = control::tagged_case::Case::read(self.d, &case.subject, &case.block)
            && (plan.requires_matrix() || !control::unit_result(plan.argument.clone()))
        {
            if plan.nested() {
                // Check the original binding paths, not just the leaves
                // that will be fed into the ordinary value-arm checker.
                for arm in case.block.children().filter(|a| a.kind() == K::CaseArm) {
                    let pat = arm.first_child()?;
                    self.d
                        .check_ordinary_choice(&pat)
                        .map_err(|issue| self.schedule.invalid = Some(self.d.locate(&pat, issue)))
                        .ok()?;
                }
            }
            let (unit, implicit) = match plan.route {
                control::tagged_case::Route::Scalar {
                    coverage: Err(issue),
                    ..
                }
                | control::tagged_case::Route::Unit {
                    coverage: Err(issue),
                    ..
                }
                | control::tagged_case::Route::Binding {
                    coverage: Err(issue),
                } => {
                    self.schedule.invalid = Some(self.d.locate(&case.block, issue));
                    return None;
                }
                control::tagged_case::Route::Unit { implicit, .. } => (true, implicit),
                _ => (false, false),
            };
            let payload = if implicit {
                self.g.literal(Bound::UNIT)
            } else {
                self.expr(&plan.argument, now)?
            };
            if unit {
                self.g.require(payload, Bound::UNIT);
            }
            let result = self.g.port();
            let arms = plan
                .arms
                .into_iter()
                .map(|(pattern, guard, body)| Arm {
                    pattern: Some(pattern),
                    guard,
                    body,
                })
                .collect::<Vec<_>>();
            let checked = self.value_arms(
                &arms,
                payload,
                result,
                now,
                self.position,
                Some(self.params),
                if unit {
                    Values::Tag {
                        fallback: false,
                        present: true,
                    }
                } else {
                    Values::Case
                },
            )?;
            self.g.list_join_site(n, result, self.d.may_use_any);
            self.note_strict_exit(result, n, checked.exit);
            return Some(result);
        }
        if let Some([no, yes]) = control::boolean_arms(&case.block) {
            // A Boolean case scrutinizes its subject without handling it.
            let subject = self.expr(&case.subject, now)?;
            self.g.require(subject, Bound::scalar(Base::Bool));
            let mut join = None;
            let yes = self.branch(&yes, now, &mut join)?;
            let no = self.branch(&no, now, &mut join)?;
            let result = self.g.join_branch_values(yes, no);
            self.g.list_join_site(n, result, self.d.may_use_any);
            return Some(result);
        }
        if lists::pattern::uses_list(&case.block) {
            let value = self.expr(&case.subject, now)?;
            let (result, exit) = self.list_arms(value, &case.block, now)?;
            self.g
                .list_join_site(&case.block, result, self.d.may_use_any);
            self.note_strict_exit(result, n, exit);
            return Some(result);
        }
        let arms = case
            .block
            .children()
            .filter(|n| n.kind() == K::CaseArm)
            .map(|arm| {
                let (pattern, guard, body) = control::case_arm(&arm).ok()?;
                Some(Arm {
                    pattern: Some(pattern),
                    guard,
                    body,
                })
            })
            .collect::<Option<Vec<_>>>()?;
        if let Some(plan) = self.literal_unit_symbol_case(&case.subject, &arms) {
            // Evaluate an explicit argument once, even if no arm uses it.
            // Reachability certifies coverage only; it must not prune typing.
            let unit = match plan.argument {
                Some(arg) => {
                    let value = self.expr(&arg, now)?;
                    self.g.require(value, Bound::UNIT);
                    value
                }
                None => self.g.literal(Bound::UNIT),
            };
            let result = self.g.port();
            let mut join = None;
            let mut foreign = HashMap::new();
            for (arm, binding) in arms.iter().zip(plan.bindings) {
                let mut locals = self.params.clone();
                match binding {
                    Some(SymbolBinding::Unit(name)) => {
                        locals.insert(name, unit);
                    }
                    Some(SymbolBinding::Other { name, tag }) => {
                        // Guards change coverage, not the payload shared by all
                        // arms for this tag. A different tag keeps its own port.
                        let value = *foreign.entry(tag).or_insert_with_key(|tag| {
                            if plan.foreign_units.contains(tag) {
                                let value = self.g.literal(Bound::UNIT);
                                self.g.require(value, Bound::UNIT);
                                value
                            } else {
                                self.g.port()
                            }
                        });
                        locals.insert(name, value);
                    }
                    None => {}
                }
                let mut nested = self.arm_scope(&locals, self.position);
                if let Some(guard) = &arm.guard {
                    nested.test_expression(now, guard)?;
                }
                let value = if arms.len() > 1 {
                    nested.branch(&arm.body, now, &mut join)?
                } else {
                    nested.expr(&arm.body, now)?
                };
                self.g.flow(value, result);
            }
            return Some(result);
        }
        let value = self.expr(&case.subject, now)?;
        if arms.iter().any(|arm| {
            arm.pattern
                .as_ref()
                .and_then(|pat| pattern::ungroup(pat).first_child())
                .is_some_and(|head| head.kind() == K::SymbolPattern)
        }) {
            return self.symbol_arms(&case.block, arms, value, now);
        }
        let result = self.g.port();
        let checked = self.value_arms(
            &arms,
            value,
            result,
            now,
            self.position,
            Some(self.params),
            Values::Case,
        )?;
        self.g.list_join_site(n, result, self.d.may_use_any);
        self.note_strict_exit(result, n, checked.exit);
        Some(result)
    }

    pub(super) fn annotated_case_port(&mut self, value: Id, base: Base, ty: &Node) -> Id {
        let bound = Bound::scalar(base);
        let declared = self.g.port();
        self.g.annotate(declared, bound);
        self.g
            .demand_site(self.d, declared, bound, ty, OriginKind::TypeAnnotation);
        self.g.flow(value, declared);
        declared
    }

    // §3b.3. A single element center is shared by every length
    // alternative, including the rest bound to any spread.
    fn list_arms(&mut self, value: Id, block: &Node, now: Id) -> Option<(Id, Option<Key>)> {
        use lists::pattern::{Coverage, Plan};
        let item = self.g.port();
        let demand = self.g.pattern_list(item);
        self.g.flow(value, demand);
        let mut coverage = Coverage::default();
        let mut open = Vec::new();
        let mut result = None;
        let mut join = None;
        let mut exit = None;
        let mut final_binder = false;
        let mut arms = block
            .children()
            .filter(|n| n.kind() == K::CaseArm)
            .peekable();
        while let Some(arm) = arms.next() {
            let (pat, guard, body) = control::case_arm(&arm).ok()?;
            let plans = Plan::choices(self.d, &pat)
                .map_err(|e| self.schedule.invalid = Some(self.d.locate(&pat, e)))
                .ok()?;
            final_binder = arms.peek().is_none()
                && guard.is_none()
                && matches!(plans.as_slice(), [plan] if plan.whole_binder(self.d));
            let mut joined = None;
            for plan in plans {
                let mut frame = packets::Frame::new(
                    self.params.clone(),
                    now,
                    self.position,
                    packets::Mode::Collective,
                );
                let total = self.list_parts(&plan, value, demand, item, &mut frame)?;
                if guard.is_none() {
                    if !total && !frame.impossible {
                        open.append(&mut frame.open);
                    }
                    coverage.add(plan, total, (!frame.impossible).then_some(&frame.optional));
                }
                if let Some(previous) = &mut joined {
                    self.join_case_choices(previous, frame, &pat)?;
                } else {
                    joined = Some(frame);
                }
            }
            let frame = joined?;
            let mut scoped = self.scoped(&frame.scope);
            if let Some(guard) = guard {
                scoped.test_expression(now, &guard)?;
            }
            let (current, arm_exit) = scoped.branch_value(&body, now, &mut join, true)?;
            if result.is_none() {
                exit = arm_exit;
            } else if exit != arm_exit {
                exit = None;
            }
            result = Some(match result {
                None => current,
                Some(previous) => self.g.join_branch_values(previous, current),
            });
        }
        if !coverage.lengths.full() && !open.is_empty() {
            // Indexing and dot selection may not yet have connected
            // this list's element to its declared record shape.
            self.g.list_cases.push(Rc::new(ListCase {
                site: block.clone(),
                coverage: coverage.matrix(self.d),
                open,
            }));
        } else if !coverage.full(self.d, block) {
            self.schedule.invalid =
                Some(self.d.locate(block, error(block, Cause::NonExhaustiveCase)));
            return None;
        }
        Some((result?, if final_binder { exit } else { None }))
    }

    fn value_arms(
        &mut self,
        arms: &[Arm],
        value: Id,
        result: Id,
        now: Id,
        position: Option<usize>,
        context: Option<&LexicalPorts>,
        mode: Values,
    ) -> Option<ArmResult> {
        let typed = !matches!(mode, Values::Catch);
        let fixed_arity = self.g.products.get(&value).and_then(|fields| {
            (typed
                && !fields.is_empty()
                && (0..fields.len()).all(|i| fields.contains_key(&Field::Index(i))))
            .then_some(fields.len())
        });
        let mut tuple_completion = fixed_arity.is_some();
        let boolean_completion = typed
            && control::guarded_boolean_fallback(arms.iter().map(|arm| {
                (
                    arm.pattern
                        .as_ref()
                        .and_then(control::plain_boolean_pattern),
                    arm.guard.is_some(),
                )
            }));
        let fixed_record = self
            .g
            .products
            .get(&value)
            .filter(|fields| {
                typed
                    && !fields.is_empty()
                    && self.g.closed_product(value)
                    && !self.g.opened_products.contains_key(&value)
                    && fields.keys().all(|key| matches!(key, Field::Name(_)))
            })
            .map(|fields| {
                fields
                    .keys()
                    .cloned()
                    .collect::<std::collections::BTreeSet<_>>()
            });
        let mut record_completion = fixed_record.is_some();
        let mut covered = false;
        let mut final_binder = false;
        let mut exit = None;
        let mut patterns = Vec::new();
        let mut structured = false;
        let mut candidates = super::super::super::patterns::Candidates::value_arms(typed);
        let mut open = Vec::new();
        let mut join = None;
        for (i, arm) in arms.iter().enumerate() {
            let node = arm.pattern.as_ref()?;
            let mut env = context.cloned().unwrap_or_default();
            let tuple_alias = tuple_with_alias(node);
            let record_alias = typed.then(|| self.d.annotated_record_alias(node)).flatten();
            if node.kind() == K::SymbolPattern
                || (matches!(mode, Values::Tag { .. }) && unit_value_pattern(node))
            {
                // An omitted payload and () make the same unit test.
                // Once an earlier unguarded row has consumed every
                // value of a known tag, there is no payload left to
                // constrain. Still check this guard and body below.
                if !covered || !matches!(mode, Values::Tag { present: true, .. }) {
                    self.g.require(value, Bound::UNIT);
                }
                covered |= arm.guard.is_none();
            } else if let Some(choices) = typed
                .then(|| self.d.scalar_tuple_choices(node))
                .flatten()
                .filter(|choices| {
                    self.g.products.get(&value).is_none_or(|fields| {
                        fields.len() == choices[0].0.children().count()
                            && fields.keys().all(|field| matches!(field, Field::Index(_)))
                    })
                })
            {
                structured = true;
                tuple_completion = false;
                record_completion = false;
                let mut joined = None;
                let mut total = false;
                for (tuple, aliases) in choices {
                    let mut frame =
                        packets::Frame::new(env.clone(), now, position, packets::Mode::Collective);
                    total |= self.tuple_case_part(&tuple, aliases, node, value, &mut frame)?;
                    if let Some(previous) = &mut joined {
                        self.join_case_choices(previous, frame, node)?;
                    } else {
                        joined = Some(frame);
                    }
                }
                covered |= total && arm.guard.is_none();
                if !covered {
                    candidates.add(node, Vec::new(), arm.guard.is_some());
                }
                // Only the selected alternative supplies bindings, but the
                // same source guard and body must typecheck for all of them.
                env = joined?.scope;
            } else if tuple_alias.is_some()
                || record_alias.is_some()
                || structured_pattern(node)
                || typed && unit_value_pattern(node)
                // In an ordinary case the outer group around a nominal
                // constructor is not a separate pattern or binder.
                || if typed && node.first_child().is_some_and(|n| n.kind() == K::ParenthesizedPattern) {
                    self.constructor_pattern(&pattern::ungroup(node))?.is_some()
                } else {
                    self.constructor_pattern(node)?.is_some()
                }
            {
                structured = true;
                // Only the already known positional tuple and plain scalar
                // tests use this completion path.
                tuple_completion &= one(&pattern::ungroup(node), K::ParenthesizedPattern)
                    .is_ok_and(|head| {
                        syntax::comma(&head)
                            && Some(head.children().count()) == fixed_arity
                            && head.children().all(|child| {
                                Pattern::read(self.d.types_at(&child), &child).is_ok()
                                    || self
                                        .d
                                        .tuple_case_annotation(&child)
                                        .is_ok_and(|p| p.is_some())
                            })
                    });
                record_completion = record_completion
                    && record_alias
                        .as_ref()
                        .map(|(head, _)| head.clone())
                        .or_else(|| one(&pattern::ungroup(node), K::RecordPattern).ok())
                        .and_then(|head| {
                            let mut keys = std::collections::BTreeSet::new();
                            for field in head.children() {
                                if field.kind() != K::RecordPatternField {
                                    return None;
                                }
                                let child = one(&field, K::Pattern).ok()?;
                                if self.d.record_case_annotation(&child).ok()?.is_none() {
                                    let child = pattern::ungroup(&child);
                                    if child.children().count() != 1 {
                                        return None;
                                    }
                                    Pattern::read(self.d.types_at(&child), &child).ok()?;
                                }
                                if !keys.insert(Field::Name(identifier(&field).ok()?)) {
                                    return None;
                                }
                            }
                            Some(keys)
                        })
                        .as_ref()
                        .is_some_and(|keys| Some(keys) == fixed_record.as_ref());
                let mode = if arms.len() == 1 && arm.guard.is_none() {
                    packets::Mode::Sole
                } else {
                    packets::Mode::Collective
                };
                let mut frame = packets::Frame::new(env, now, position, mode);
                let total = if let Some((tuple, aliases)) = tuple_alias {
                    self.tuple_case_part(&tuple, aliases, node, value, &mut frame)?
                } else if let Some((record, aliases)) = record_alias {
                    self.record_case_part(&record, aliases, node, value, &mut frame)?
                } else if typed {
                    self.case_part(node, value, &mut frame)?
                } else {
                    self.payload_part(node, value, &mut frame)?
                };
                if frame.impossible {
                    if frame.check_missed_record {
                        // §3.7: all guards and bodies contribute static rows,
                        // including a row whose required field is absent.
                        // It supplies neither a runtime result nor coverage.
                        let mut nested = self.arm_scope(&frame.scope, position);
                        if let Some(guard) = &arm.guard {
                            nested.test_expression(now, guard)?;
                        }
                        nested.branch(&arm.body, now, &mut join)?;
                    }
                    tuple_completion = false;
                    record_completion = false;
                    continue;
                }
                covered |= total && arm.guard.is_none();
                if !covered {
                    candidates.add(node, frame.optional, arm.guard.is_some());
                    open.extend(frame.open);
                }
                env = frame.scope;
            } else {
                let annotation = if typed {
                    pattern::case_annotation(self.d.types_at(node), node)
                        .map_err(|err| self.schedule.invalid = Some(self.d.locate(node, err)))
                        .ok()?
                } else {
                    None
                };
                let (pat, bound) = match annotation {
                    Some((pat, base, ty)) => (pat, self.annotated_case_port(value, base, &ty)),
                    None => (Pattern::read(&self.d.types, node).ok()?, value),
                };
                let total = self.constrain_pattern(&pat, value);
                covered |= total && arm.guard.is_none();
                // A final unguarded binder gives the caller an
                // actual fallback, not an unreachable unmatched edge.
                final_binder = i + 1 == arms.len()
                    && total
                    && matches!(pat.choices.as_slice(), [Atom::Bind(_)])
                    && arm.guard.is_none();
                if i + 1 == arms.len() {
                    record_completion &= one(&pattern::ungroup(node), K::IdentifierPattern).is_ok();
                }
                for name in &pat.binders {
                    env.insert(&name, bound);
                }
                patterns.push((pat, arm.guard.is_some()));
            }
            let mut nested = self.arm_scope(&env, position);
            if let Some(guard) = &arm.guard {
                nested.test_expression(now, guard)?;
            }
            let collect_exit = typed && (!structured || tuple_completion || record_completion);
            let (v, arm_exit) = if arms.len() > 1 {
                nested.branch_value(&arm.body, now, &mut join, collect_exit)?
            } else if collect_exit {
                nested.completed_expression(&arm.body, now)?
            } else {
                (nested.expr(&arm.body, now)?, None)
            };
            if i == 0 {
                exit = arm_exit;
            } else if exit != arm_exit {
                exit = None;
            }
            self.g.flow(v, result);
        }
        if typed && arms.len() > 1 {
            self.g.note_branch_join(result);
        }
        if !covered {
            let first = arms.first()?.pattern.as_ref()?;
            let coverage = if structured {
                candidates
                    .prepare(self.d, arms.len())
                    .and_then(|(required, proof)| {
                        if proof.pending() && !open.is_empty() && matches!(mode, Values::Case) {
                            self.g.list_cases.push(Rc::new(ListCase {
                                site: first.clone(),
                                coverage: proof,
                                open: open.clone(),
                            }));
                        } else {
                            proof.check(first, &Default::default())?;
                        }
                        Ok(required)
                    })
            } else {
                pattern::cover(first, patterns.iter().map(|(p, g)| (p, *g)))
                    .map(|()| Default::default())
            };
            if matches!(mode, Values::Tag { fallback: true, .. }) {
                // Coverage of this column may not assume a field is
                // present when a later arm also accepts its absence.
                let covered = match coverage {
                    Ok(required) => required.is_empty(),
                    Err(error) if error.cause == Cause::NonExhaustiveCase => false,
                    Err(error) => {
                        self.schedule.invalid = Some(self.d.locate(first, error));
                        return None;
                    }
                };
                return Some(ArmResult {
                    exit: None,
                    covered,
                });
            }
            let required = coverage
                .map_err(|err| {
                    self.schedule.invalid = Some(self.d.locate(first, err));
                })
                .ok()?;
            for (id, key, site) in open {
                if required.contains(&site) {
                    self.g.optional.get_mut(&id)?.remove(&key);
                }
            }
        }
        Some(ArmResult {
            covered: true,
            exit: if typed
                && (!structured || tuple_completion || record_completion)
                && (final_binder || boolean_completion)
            {
                exit
            } else {
                None
            },
        })
    }

    fn direct_catch_permission(&self, target: &Node) -> Option<&Permission> {
        let chain = crate::effect::nominal::syntax::expressions::strip(target).ok()?;
        let name = one(&chain, K::IdentifierExpression).ok()?;
        let input = self.params.get(plain_identifier(&name)?)?;
        if !self.g.written_computation_inputs.contains(input) {
            return None;
        }
        let row = self.g.computations.get(input)?;
        Some(&self.g.grants.get(row)?.permission)
    }

    pub(super) fn catch(&mut self, n: &Node, now: Id) -> Option<Id> {
        let [target, block] =
            super::super::super::super::children(n, [K::CatchScrutinee, K::CatchBlock]).ok()?;
        let target = one(&target, K::OperatorChain).ok()?;
        // A direct computation parameter is unlike a callback invocation.
        // Its written permission restricts even arms that never get used.
        let catalog = &self.d.effects.catalog;
        let checked = match self.direct_catch_permission(&target) {
            Some(permission) => catalog.inline_handler_with_permission(&block, permission),
            None => catalog.inline_handler(&block),
        };
        let h = match checked {
            Ok(h) => h?,
            Err(e) if matches!(e.cause, Cause::Unsupported(_)) => return None,
            Err(e) => {
                self.schedule.invalid = Some(self.d.locate(&block, e));
                return None;
            }
        };
        let action = self.g.row();
        let value = self.expr(&target, action)?;
        self.handle(h, action, value, now, Site::Inline)
    }

    pub(super) fn handle(
        &mut self,
        mut h: Handler,
        action: Id,
        value: Id,
        now: Id,
        site: Site,
    ) -> Option<Id> {
        let result = self.g.port();
        let Some(origin) = h.origin.take() else {
            self.clauses(h, action, value, now, result, site)?;
            return Some(result);
        };
        // The explicit library method and implicit conditions use
        // the same ordered resumptions. Match the declaration itself.
        if matches!(site, Site::Named)
            && let Some(family) = &self.d.junction
            && family.owns(&origin)
        {
            self.g.require(value, Bound::scalar(Base::Bool));
            self.g.close_condition(action, family, now);
            self.g.supply(result, Bound::scalar(Base::Bool));
            return Some(result);
        }
        let latent = if matches!(site, Site::Function) {
            now
        } else {
            self.g.row()
        };
        let frame = Reentry {
            origin,
            action,
            value,
            result,
            latent,
        };
        let previous = self.schedule.reentry.replace(frame);
        // A named handler reuses its clause syntax with fresh ports at
        // every application. Its empty results must be aligned at each
        // join, never specialized by the first caller of this declaration.
        let columns = self.g.column_sites.len();
        let centers = self.g.reference_centers.len();
        let plans = self.g.column_plans.len();
        let solved = self.clauses(h, action, value, latent, result, site);
        self.g.column_sites.truncate(columns);
        self.g.reference_centers.truncate(centers);
        self.g.column_plans.truncate(plans);
        self.schedule.reentry = previous;
        solved?;
        self.g.include(latent, now);
        Some(result)
    }

    fn clauses(
        &mut self,
        h: Handler,
        action: Id,
        value: Id,
        now: Id,
        result: Id,
        site: Site,
    ) -> Option<()> {
        if let Some(b) = h.input {
            self.require_payload(value, b)?;
        }
        let inline = matches!(site, Site::Inline);
        // A named handler closes over its declaration's module.
        // Only an inline catch uses the surrounding lexical names.
        let position = if inline { self.position } else { h.position };
        let value = if matches!(site, Site::Function) {
            self.g.forced_value(value)
        } else {
            value
        };
        // The local handler and all saved shots share their action,
        // answer and result ports. Only the action crosses the catch.
        // Evaluating the state argument belongs to the arm itself.
        let queued = h.queue.is_some();
        let scope;
        let context = if let Some(q) = h.queue {
            let reply = self.payload_port(q.reply, false)?;
            let shot = self.g.arrow(reply, value, action);
            let state = self.g.list(shot, true);
            let tail = self.g.arrow(state, result, now);
            let input = self.g.port();
            self.g.computations.insert(input, action);
            self.g.flow(input, value);
            let stage = self.g.row();
            let function = self.g.arrow(input, tail, stage);
            scope = LexicalPorts::from([(q.state, state), (q.function, function)]);
            Some(&scope)
        } else if inline {
            Some(self.params)
        } else {
            None
        };
        if h.values.is_empty() {
            self.g.flow(value, result);
        } else {
            self.value_arms(
                &h.values,
                value,
                result,
                now,
                position,
                context,
                Values::Catch,
            )?;
        }
        let mut handled = Vec::new();
        let mut paths = Vec::new();
        // §5.1a. Arms of one catch observe a single row per parent
        // parameter, even when the operation names are different.
        let mut parameters = HashMap::new();
        for clause in h.operations {
            let payload_port = clause.payload.position().map(|i| (i, self.g.port()));
            let reply_port = clause.reply.position().map(|i| (i, self.g.port()));
            // Each arm opens its own scope. Only two positions in a
            // unary signature can mention an operation-local variable.
            let mut local = [None; 2];
            let mut callbacks = products::Callbacks::arm(result, now);
            // A failed pattern can have evaluated a record default.
            // Keep this work with the guard, apart from the body.
            let attempt =
                (clause.arm.guard.is_some() || clause.arm.pattern.is_some()).then(|| self.g.row());
            let mut frame = packets::Frame::new(
                context.cloned().unwrap_or_default(),
                attempt.unwrap_or(now),
                position,
                packets::Mode::Operation,
            );
            let total = if let Some(node) = &clause.arm.pattern {
                let value = match clause.payload {
                    Payload::Parameter(_) => payload_port?.1,
                    Payload::Local(i) => *local[i].get_or_insert_with(|| self.g.rigid(result)),
                    Payload::Packet(op) => callbacks.open(self.d, self.g, op)?,
                    payload => self.payload_port(payload, true)?,
                };
                // A monomorphic scalar payload has a declared source
                // type independent of any actual send. Bind the annotated
                // view while keeping the original packet and reply ports.
                let annotated = if clause.family.is_none()
                    && let Payload::Scalar(bound) = clause.payload
                    && let Some(base) = bound.scalars.sole_atom()
                    && bound == Bound::scalar(base)
                {
                    self.d
                        .operation_scalar_annotation(node, base)
                        .map_err(|err| self.schedule.invalid = Some(self.d.locate(node, err)))
                        .ok()?
                } else {
                    None
                };
                let total = if let Some((name, base, ty)) = annotated {
                    let declared = self.annotated_case_port(value, base, &ty);
                    self.bind_payload(&mut frame, name, declared, node)?;
                    true
                } else {
                    self.payload_part(node, value, &mut frame)?
                };
                if frame.impossible {
                    continue;
                }
                if frame.bound(&clause.k) {
                    self.schedule.invalid =
                        Some(self.d.locate(node, error(node, Cause::Duplicate(clause.k))));
                    return None;
                }
                total
            } else {
                true
            };
            if let Some(family) = clause.family {
                for (slot, row) in &mut callbacks.latent {
                    let shared = *parameters.entry((clause.key.0, *slot)).or_insert(*row);
                    self.g.include(shared, *row);
                    *row = shared;
                }
                self.g.exchange(
                    action,
                    Exchange {
                        family,
                        key: clause.key,
                        action: Some(action),
                        consumed: false,
                        callbacks: std::mem::take(&mut callbacks.latent).into(),
                        payload: payload_port,
                        reply: reply_port,
                    },
                );
            } else if payload_port.is_some() || reply_port.is_some() {
                return None;
            }
            let mut env = frame.scope;
            let total = total && clause.arm.guard.is_none();
            if total {
                handled.push(clause.key);
            }
            // k returns the raw result. Reapplying the handler here
            // would incorrectly erase a second request of the same key.
            let reply = if clause.k != "_" {
                let reply = match clause.reply {
                    Payload::Parameter(_) => reply_port?.1,
                    Payload::Local(i) => {
                        let ty = *local[i].get_or_insert_with(|| self.g.rigid(result));
                        // The upper bound on k's input does not make
                        // that input another producer of the payload.
                        let demand = self.g.port();
                        self.g.flow(demand, ty);
                        demand
                    }
                    payload => self.payload_port(payload, false)?,
                };
                Some(reply)
            } else {
                None
            };
            // Both views of k share their argument and return types.
            // Distinct use sites let dispatch sum a failed test with
            // the next alternative, even across a recursive call.
            let bind = |g: &mut Graph, env: &mut LexicalPorts| {
                reply.map(|reply| {
                    g.settle(reply);
                    let raw = if payload_port.is_some() || reply_port.is_some() {
                        g.suffix(action, Resume::Arm(clause.key))
                    } else {
                        let raw = g.row();
                        g.include(action, raw);
                        raw
                    };
                    env.insert(&clause.k, g.arrow(reply, value, raw));
                    raw
                })
            };
            let test_k = if let Some(guard) = &clause.arm.guard {
                let test_k = bind(self.g, &mut env);
                self.arm_scope(&env, position)
                    .test_expression(attempt.unwrap_or(now), guard)?;
                test_k
            } else {
                None
            };
            let body_k = bind(self.g, &mut env);
            let body = self.g.row();
            paths.push(graph::ClausePath {
                key: clause.key,
                attempt,
                body,
                test_k,
                body_k,
                total,
            });
            let out = self
                .arm_scope(&env, position)
                .expr(&clause.arm.body, body)?;
            callbacks.close(self.g, out);
            for id in local.into_iter().flatten() {
                self.g.close_rigid(id, out);
            }
            self.g.flow(out, result);
        }
        let residual = self.g.residual(action, handled, now);
        self.g.shots(action, residual, now, queued, paths);
        Some(())
    }

    pub(super) fn constrain_pattern(&mut self, pat: &Pattern, value: Id) -> bool {
        let mut total = false;
        for atom in &pat.choices {
            match atom {
                Atom::Bind(_) => total = true,
                Atom::Int { .. } => self.g.require(value, Bound::scalar(Base::Int)),
                Atom::Bit(_) => self.g.require(value, Bound::scalar(Base::Bool)),
            }
        }
        total
    }

    fn arm_scope<'a>(
        &'a mut self,
        params: &'a LexicalPorts,
        position: Option<usize>,
    ) -> Source<'a, 'lib> {
        let mut nested = self.scoped(params);
        nested.position = position;
        nested.in_arm = true;
        nested
    }
}

pub(super) fn operator(
    d: &Driver<'_>,
    g: &mut Graph,
    left: Id,
    right: Id,
    op: Infix,
    (origin, site): (&Node, u32),
    order: Option<graph::Comparison>,
) -> Option<Id> {
    if let Some(order) = order {
        Some(g.comparison(left, right, order))
    } else if op == Infix::Eq && d.attached.arithmetic("eq", origin).is_none() {
        Some(g.comparison(left, right, graph::Comparison::Equality))
    } else {
        g.arithmetic(left, right, op, site)
    }
}

fn ordinary_infix(d: &Driver<'_>, g: &mut Graph) -> Option<bool> {
    let changed = !g.pending_infix.is_empty();
    for call in std::mem::take(&mut g.pending_infix) {
        let output = operator(
            d,
            g,
            call.left,
            call.right,
            call.op,
            (&call.node, call.site),
            matches!(call.op, Infix::Less | Infix::Greater).then(|| {
                let methods = d
                    .methods
                    .named(call.op.method().unwrap())
                    .filter(|(owner, f)| {
                        d.shapes.contains_key(*owner) && f.visible_at(&call.node, &d.attached.bands)
                    })
                    .map(|(owner, _)| owner.clone())
                    .collect();
                graph::Comparison::Order {
                    site: Some(call.node.clone()),
                    methods: Some(methods),
                }
            }),
        )?;
        g.flow(output, call.result);
    }
    Some(changed)
}

// Select only after the receiver's value and row have settled. Every
// selection in a wave sees the same graph and none can justify itself.
pub(super) fn resolve(
    d: &Driver<'_>,
    locals: &HashMap<*const Definition, Id>,
    g: &mut Graph,
    dots: Vec<Dot>,
    schedule: &mut Schedule,
) -> Option<bool> {
    let valid = solve_body(d, locals, g, dots, schedule)?;
    if valid {
        check_defaults(d, g, schedule)?;
    }
    Some(valid)
}

// Conflicting lower bounds refute an otherwise unresolved selector.
// Keep the written dot site even for an unused function.
fn reject_joined_position(
    d: &Driver<'_>,
    g: &Graph,
    solved: &Graph,
    dots: &[Dot],
    schedule: &mut Schedule,
) -> bool {
    let mut budget = TREE_LIMIT;
    for dot in dots {
        let Field::Index(index) = dot.key else {
            continue;
        };
        if g.field_writes.contains(&dot.result) {
            continue;
        }
        let Some(conflict) = solved.joined_position_conflict(dot.value, index, &mut budget) else {
            continue;
        };
        let mut issue = mismatch(&dot.node);
        issue.shape = Some(Box::new(ShapeMismatch {
            actual: match conflict {
                graph::PositionConflict::ShortTuple(width) => format!(
                    "tuple with {width} positional field{}",
                    if width == 1 { "" } else { "s" }
                ),
                graph::PositionConflict::NonTuple => "value without positional fields".into(),
                graph::PositionConflict::MixedArity { shorter, longer } => {
                    format!("tuples with {shorter} and {longer} positional fields")
                }
            },
            required: if matches!(conflict, graph::PositionConflict::MixedArity { .. }) {
                format!("a single tuple arity for field .{index}")
            } else {
                format!("tuple field .{index}")
            },
            related: None,
        }));
        schedule
            .invalid
            .get_or_insert_with(|| d.locate(&dot.node, issue));
        return true;
    }
    false
}

pub(super) fn missing_display(d: &Driver<'_>, g: &Graph, id: Id) -> bool {
    // Display may remain a residual on an open function. It has no
    // fallback on closures or on user structs without their own method.
    g.is_arrow(id)
        || g.declared_owner(id)
            .is_some_and(|owner| d.attached.display_for(owner).is_none())
}

fn finish_graph(g: &mut Graph, positions: &[graph::Position<Id>]) -> Option<bool> {
    for (field, uses) in std::mem::take(&mut g.field_uses) {
        for target in uses.reads {
            g.flow(field, target);
        }
    }
    for slot in positions {
        g.position_input(slot.result);
    }
    g.release_methods();
    g.solve()
}

pub(super) fn solve_body(
    d: &Driver<'_>,
    locals: &HashMap<*const Definition, Id>,
    g: &mut Graph,
    dots: Vec<Dot>,
    schedule: &mut Schedule,
) -> Option<bool> {
    collected_body(
        d,
        locals,
        g,
        dots,
        schedule,
        &mut recollect::Trial::Preserve,
    )
}

pub(super) fn collected_body(
    d: &Driver<'_>,
    locals: &HashMap<*const Definition, Id>,
    g: &mut Graph,
    dots: Vec<Dot>,
    schedule: &mut Schedule,
    trial: &mut recollect::Trial,
) -> Option<bool> {
    solve_in(Body::Shared(d), locals, g, dots, schedule, trial)
}

// Only a run expression owns the driver. An open function component
// instead adds the selected edge to its enclosing schedule.
enum Body<'a, 'link> {
    Shared(&'a Driver<'link>),
    Entry(&'a mut Driver<'link>),
}

impl<'link> Body<'_, 'link> {
    fn driver(&self) -> &Driver<'link> {
        match self {
            Body::Shared(d) => d,
            Body::Entry(d) => d,
        }
    }
}

pub(super) fn resolve_entry(
    d: &mut Driver<'_>,
    locals: &HashMap<*const Definition, Id>,
    g: &mut Graph,
    dots: Vec<Dot>,
    schedule: &mut Schedule,
) -> Option<bool> {
    let valid = solve_in(
        Body::Entry(d),
        locals,
        g,
        dots,
        schedule,
        &mut recollect::Trial::Preserve,
    )?;
    if valid {
        check_defaults(d, g, schedule)?;
    }
    Some(valid)
}

fn solve_in(
    mut body: Body<'_, '_>,
    locals: &HashMap<*const Definition, Id>,
    g: &mut Graph,
    mut dots: Vec<Dot>,
    schedule: &mut Schedule,
    trial: &mut recollect::Trial,
) -> Option<bool> {
    g.plan_constructions(body.driver(), None);
    let mut positions = Vec::new();
    let mut reads = Vec::new();
    let mut chain = companion_chain::Attempt::default();
    let mut supplied = supplied::Attempt::new(matches!(trial, recollect::Trial::Replaying));
    // Each shortcut commits a graph that has already passed the final solve.
    let mut finished = false;
    // No selection of the previous wave could add a member any more.
    let mut settled = false;
    while !dots.is_empty()
        || !g.pending_infix.is_empty()
        || !positions.is_empty()
        || !g.positions.is_empty()
        || !reads.is_empty()
        || !g.pending_reads.is_empty()
    {
        let d = body.driver();
        reads.append(&mut g.pending_reads);
        positions.append(&mut g.positions);
        // A name with no possible competing method already determines a
        // projection. Feed this demand into the same solve as the patterns.
        dots.retain(|dot| {
            // A write must see the solved receiver, including a nominal
            // owner whose field is missing or private.
            if g.field_writes.contains(&dot.result) {
                return true;
            }
            // A known list cannot have a competing structural index
            // field. Include its element before a sibling product can
            // impose a shape on the read's result at a join.
            if dot.index.is_some() {
                if (g.products.is_empty() || g.list_center(dot.value).is_some())
                    && d.attached
                        .explicit_index(&dot.node)
                        .is_none_or(|(_, c)| c.wrapper.is_none())
                {
                    return dot
                        .select_keyed(g, d.attached.explicit_index(&dot.node), &d.attached)
                        .is_none();
                }
                return true;
            }
            if let Some(name) = structural_field(d, g, dot)
                && !receivers::possible(d, &dot.node, name)
            {
                demand_field(d, g, dot, name, schedule);
                return false;
            }
            true
        });
        if dots.is_empty() && positions.is_empty() && reads.is_empty() {
            if g.pending_infix.is_empty() {
                break;
            }
            if g.trivial_infix_probe() {
                #[cfg(test)]
                roles::tests::INFIX.update(|n| n + g.pending_infix.len());
                ordinary_infix(d, g)?;
                break;
            }
        }
        if reads.is_empty()
            && positions.is_empty()
            && g.pending_infix.is_empty()
            && !dots
                .iter()
                .any(|dot| matches!(&dot.key, Field::Name(name) if receivers::possible(d, &dot.node, name)))
            && let Some(signature) = roles::uniform(d, g, &dots, schedule)
        {
            for dot in &dots {
                dot.select_keyed(g, Some(signature), &d.attached)?;
            }
            break;
        }
        let cut = graph::ReceiverCut::default();
        if reads.is_empty()
            && positions.is_empty()
            && g.pending_infix.is_empty()
            && let Some(fields) = fields::wave(d, g, &dots, schedule, &cut)
        {
            for (dot, field) in dots.iter().zip(fields) {
                field.connect(d, g, dot)?;
            }
            break;
        }
        if positions.is_empty() && g.pending_infix.is_empty() {
            // Resolve only a whole wave. An earlier projection in a
            // mixed wave can change what a later one sees.
            let plan = match (dots.is_empty(), reads.is_empty()) {
                (true, false) => supplied.reads(d, g, &reads, &cut),
                (false, true) => {
                    let plan = supplied.finish(d, g, &dots, schedule, &cut, trial);
                    if matches!(trial, recollect::Trial::Failed) {
                        return None;
                    }
                    plan.or_else(|| fields::through_inputs(d, g, &dots, schedule))
                }
                _ => None,
            };
            if plan.is_some() {
                finished = true;
                break;
            }
            if reads.is_empty()
                && let Some(progress) = chain.start(d, g, &dots, schedule, locals)
            {
                if matches!(progress, companion_chain::Progress::Solved) {
                    finished = true;
                    break;
                }
                // The method signature itself can open deferred reads.
                dots.clear();
                continue;
            }
        }
        // From here on a retry would have to reproduce earlier choices.
        *trial = recollect::Trial::Preserve;
        #[cfg(test)]
        roles::tests::probe(&dots);
        let mut solved = g.decision_probe();
        let mut formats = false;
        for dot in &dots {
            if let Field::Name(name) = &dot.key {
                formats |= Formatting::method(name).is_some();
            }
            if matches!(dot.key, Field::Index(_)) {
                solved.tuple_reads.push(dot.value);
                solved.position_input(dot.result);
            }
        }
        for slot in &positions {
            solved.tuple_reads.push(slot.input);
            solved.position_input(slot.result);
        }
        match cut.solve(&mut solved, g) {
            Some(true) => {
                // Even a matching initializer gives no field or companion
                // on any (CompanionInputs.any_iff). Do not defer these
                // selections to specialization of the concrete value.
                if let Some(dot) = dots
                    .iter()
                    .find(|dot| matches!(dot.key, Field::Name(_)) && solved.is_top(dot.value))
                {
                    schedule
                        .invalid
                        .get_or_insert_with(|| d.locate(&dot.node, mismatch(&dot.node)));
                    return Some(false);
                }
                if reject_joined_position(d, g, &solved, &dots, schedule) {
                    return None;
                }
                if solved.conflicting_position(&positions) {
                    return Some(false);
                }
            }
            Some(false) => {
                g.product_error = solved.product_error;
                g.reference_operator_error = solved.reference_operator_error;
                g.failed_bound = solved.failed_bound;
                g.undeclared = solved.undeclared;
                g.selection_error = solved.selection_error;
                g.order_error = solved.order_error;
                return Some(false);
            }
            None => {
                if receivers::select_supplied_lists(d, g, &mut dots, schedule) {
                    settled = false;
                    continue;
                }
                // Numeric reads can make incompatible alternatives meet as
                // structural equations before any dot is selected. Only
                // on this unresolved path, try one independent probe
                // without imposing the pending positions. Inspect
                // only supplied alternatives to refute a demand.
                if (!positions.is_empty()
                    || dots.iter().any(|dot| {
                        matches!(dot.key, Field::Index(_)) && !g.field_writes.contains(&dot.result)
                    }))
                    && (g.mixed_supplied_tuple_widths() || g.has_tuple_alternative())
                {
                    let mut alternatives = g.decision_probe();
                    for dot in &dots {
                        if matches!(dot.key, Field::Index(_)) {
                            alternatives.position_input(dot.result);
                        }
                    }
                    for slot in &positions {
                        alternatives.position_input(slot.result);
                    }
                    if alternatives.solve() == Some(true) {
                        if reject_joined_position(d, g, &alternatives, &dots, schedule) {
                            return None;
                        }
                        if alternatives.conflicting_position(&positions) {
                            return Some(false);
                        }
                    }
                }
                return None;
            }
        }
        if dots.len() > 1
            && reads.is_empty()
            && positions.is_empty()
            && g.pending_infix.is_empty()
            && tuple_projection::finish(g, &solved, &dots, schedule).is_some()
        {
            finished = true;
            break;
        }
        let mut facts = solved.receiver_facts();
        let wave = receivers::Wave::new(
            d,
            g,
            &solved,
            &dots,
            g.pending_infix
                .iter()
                .map(|call| call.result)
                .chain(positions.iter().map(|slot| slot.result)),
        );
        let mut waiting = false;
        let mut pending = Vec::new();
        let mut arithmetic = Vec::new();
        let mut folds = Vec::new();
        let mut selected = Vec::new();
        let mut projected = false;
        let count = positions.len();
        if !g.resolve_positions(&mut facts, &mut positions, |g, slot, owner| {
            // Only a public layout is visible independently of which
            // client opened the scheme. Never project type arguments.
            if !d.bundled.public_layout(owner) {
                return None;
            }
            let Some(shape) = d.shapes.get(owner) else {
                return Some(false);
            };
            let Some((_, ty)) = shape.positional_field(slot.index) else {
                return Some(false);
            };
            if shape.quantified(ty) {
                return None;
            }
            let layout = d.attached.layouts.get(owner)?;
            let field = data_fields::project(d, g, slot.input, owner, layout, ty, None)?;
            g.flow(field, slot.result);
            Some(true)
        })? {
            return Some(false);
        }
        projected |= positions.len() < count;
        if !reads.is_empty() {
            let count = reads.len();
            if !fields::resolve(d, g, &mut facts, &mut reads)? {
                return Some(false);
            }
            projected |= reads.len() < count;
        }
        let mut infix = Vec::new();
        let mut methods = Vec::new();
        for call in std::mem::take(&mut g.pending_infix) {
            if let Some(owner) = solved.declared_owner(call.left)
                && let Some(method) = d.methods.get(owner, call.op.method()?)
                && method.visible_at(&call.node, &d.attached.bands)
            {
                g.enter_module(&call.node);
                if schedule.sleeping(d, method) {
                    infix.push((method.clone(), call));
                    projected = true;
                    continue;
                }
                let method = schedule.receiver_target(g, locals, call.owner, method)?;
                let fun = g.apply_argument(method, call.left, None, call.now, None);
                let output = g.call(fun, call.right, None, call.now);
                g.flow(output, call.result);
                projected = true;
            } else {
                g.pending_infix.push(call);
            }
        }
        // An unresolved collection operation can still bind the element
        // of its callback or index. Other dots and infix operations can
        // instead be consumers of the string produced by .show.
        let wait_for_element = !settled
            && formats
            && dots.len() > 1
            && dots.iter().any(|dot| {
                dot.index.is_some()
                    || matches!(&dot.key, Field::Name(name)
                        if d.attached.fold_method(name, &dot.node)
                            || d.fold_default(name, &dot.node).is_some())
            });
        let mut companions = smallvec::SmallVec::<[(Id, &Scheme); 2]>::new();
        for mut dot in dots {
            g.enter_module(&dot.node);
            if let Some((method, h)) = schedule.frozen.get(&dot.site) {
                g.methods
                    .push((dot.node.clone(), MethodPlan::Effect(*method)));
                selected.push((dot, h.clone()));
                continue;
            }
            if let Some(wave) = &wave {
                match wave.select(d, g, &solved, &dot, settled) {
                    receivers::Choice::Keep => {
                        if dot.index.is_none()
                            && !g.field_writes.contains(&dot.result)
                            && let Some(name) = structural_field(d, g, &dot)
                        {
                            demand_field(d, g, &dot, name, schedule);
                            projected = true;
                            continue;
                        }
                    }
                    receivers::Choice::Wait => {
                        waiting = true;
                        pending.push(dot);
                        continue;
                    }
                    receivers::Choice::One(name) => {
                        let (demand, supply) = receivers::boundary(d, g, &name)?;
                        let checked = g.expected(dot.value, demand);
                        g.flow(checked, demand);
                        g.receiver_sites.push((dot.node.clone(), name.into()));
                        dot.value = supply;
                        pending.push(dot);
                        projected = true;
                        continue;
                    }
                    receivers::Choice::Ambiguous(types) => {
                        schedule.invalid = Some(receivers::ambiguous(d, &dot, &types));
                        return None;
                    }
                }
            }
            if let Some(items) = solved.products.get(&dot.value)
                && items.contains_key(&dot.key)
            {
                if let Some((index, row)) = dot.index {
                    let field = g.port();
                    g.require_field(dot.value, "index".into(), field);
                    let value = g.call(field, index, row, dot.now);
                    g.flow(value, dot.result);
                    projected = true;
                    continue;
                }
                if matches!(&dot.key, Field::Name(_)) {
                    g.note_strict_binding_field(dot.value, &dot.key, &dot.node);
                }
                g.note_result_field_view(dot.value, &dot.key, dot.result);
                // Both named and positional fields of an anonymous
                // product share one value. Connect any local alias now,
                // before selecting a member on that alias in the next wave.
                dot.share_field_uses(g);
                match dot.key {
                    Field::Name(name) => g.field_demand(
                        dot.value,
                        name,
                        dot.result,
                        (!g.field_writes.contains(&dot.result))
                            .then(|| d.bundled.field_scope(&dot.node)),
                    ),
                    Field::Index(i) => {
                        let slot = graph::Position {
                            input: dot.value,
                            index: i,
                            result: dot.result,
                        };
                        if !g.project_position(slot, items.len()) {
                            return Some(false);
                        }
                    }
                }
                g.include(dot.action, dot.now);
                projected = true;
                continue;
            }
            let Field::Name(name) = &dot.key else {
                let Field::Index(index) = dot.key else {
                    unreachable!()
                };
                if let Some(owner) = solved.declared_owner(dot.value) {
                    let Some(shape) = d.shapes.get(owner) else {
                        schedule.invalid = Some(d.locate(&dot.node, mismatch(&dot.node)));
                        return Some(false);
                    };
                    let Some((_, ty)) = shape
                        .positional_field(index)
                        .filter(|_| d.bundled.visible(owner, &dot.node))
                    else {
                        let mut issue = mismatch(&dot.node);
                        issue.shape = Some(Box::new(ShapeMismatch {
                            actual: owner.into(),
                            required: format!("tuple field .{index}"),
                            related: None,
                        }));
                        schedule.invalid = Some(d.locate(&dot.node, issue));
                        return Some(false);
                    };
                    let layout = d.attached.layouts.get(owner)?;
                    // Constructor arguments are stored by declaration slot,
                    // not among the nominal's own type-argument ports.
                    let field = data_fields::project(d, g, dot.value, owner, layout, ty, None)?;
                    if shape.quantified(ty) {
                        if let Some(uses) = g.field_uses.remove(&dot.result) {
                            for target in uses.reads {
                                let opened =
                                    data_fields::project(d, g, dot.value, owner, layout, ty, None)?;
                                g.flow(opened, target);
                            }
                        }
                    } else {
                        dot.share_field_uses(g);
                    }
                    g.flow(field, dot.result);
                    g.include(dot.action, dot.now);
                    projected = true;
                    continue;
                }
                if facts.record_kind(dot.value).is_some() {
                    return Some(false);
                }
                pending.push(dot);
                continue;
            };
            let write = g.field_writes.contains(&dot.result);
            if !write
                && solved.is_reference(dot.value)
                && let Some((plan, method)) = g.reference_method(dot.value, name)
            {
                // Even an uncalled body must lower as a reference
                // operation, not a record projection. Publish only the
                // selection of a solved graph, as for effect methods.
                if d.cps.is_some() {
                    g.methods.push((dot.node.clone(), plan));
                }
                g.flow(method, dot.result);
                g.include(dot.action, dot.now);
                projected = true;
                continue;
            }
            if let Some(field) = fields::Declared::read(d, &solved, &dot, name) {
                field.connect(d, g, &dot, write)?;
                projected = true;
                continue;
            }
            // A closed private representation cannot turn into an open
            // record demand in an unused function. A method with this
            // spelling remains eligible under the ordinary dot rules.
            if let Some(owner) = solved.declared_owner(dot.value)
                && !d.bundled.visible(owner, &dot.node)
                && d.shapes
                    .get(owner)
                    .is_some_and(|shape| shape.types.contains_key(name))
                && !value_method(d, name, &dot.node)
                && !d.effects.catalog.has_method(name)
            {
                schedule.invalid = Some(d.locate(&dot.node, mismatch(&dot.node)));
                return Some(false);
            }
            // Assignment selects storage, never a method. Wait for
            // enclosing projections before demanding a structural field.
            if write {
                if solved.declared_owner(dot.value).is_some() {
                    schedule.invalid = Some(d.locate(&dot.node, mismatch(&dot.node)));
                    return Some(false);
                }
                pending.push(dot);
                continue;
            }
            if dot.index.is_some() {
                dot.select_keyed(g, d.attached.explicit_index(&dot.node), &d.attached)?;
                projected = true;
                continue;
            }
            if let Some(owner) = solved.declared_owner(dot.value)
                && let Some(method) = d.methods.get(owner, name)
                && method.visible_at(&dot.node, &d.attached.bands)
                && (d.bundled.defining_scope(owner, &dot.node)
                    || schedule.candidate(method).is_some())
            {
                if schedule.sleeping(d, method) {
                    methods.push((method.clone(), dot, false));
                    projected = true;
                    continue;
                }
                let method = schedule.receiver_target(g, locals, dot.owner, method)?;
                dot.apply_method(g, method);
                projected = true;
                continue;
            }
            if let Some(all) = d.interfaces.as_ref()
                && let Some(scheme) = facts
                    .companion(dot.value, all)
                    .and_then(|ts| ts.methods.get(name))
            {
                let scheme = scheme.as_deref()?;
                companions.push((dot.result, scheme));
                let method = scheme.receiver_target(g);
                dot.apply_method(g, method);
                projected = true;
                continue;
            }
            // Standard constructor debug is the same pure observation as
            // %? interpolation. Ordinary fields and user methods keep priority.
            if name == "debug"
                && d.lib.standard_entry
                && solved.constructor_value(dot.value)
                && !d.attached.has(name, &dot.node)
            {
                g.supply(dot.result, Bound::scalar(Base::Str));
                g.include(dot.action, dot.now);
                projected = true;
                continue;
            }
            if name == "throw"
                && let Some(owner) = solved.error_owner(dot.value)
            {
                for op in d.effects.catalog.throws(owner)? {
                    g.emit(op, dot.now);
                }
                g.include(dot.action, dot.now);
                g.supply(dot.result, Bound::NEVER);
                projected = true;
                continue;
            }
            // Statistics and Fold both supply sum. A preceding map can
            // reveal the element in a later wave. A list of lists takes
            // the Fold path, while the existing numeric default (including
            // an unconstrained empty sample) keeps its compensated sum.
            let mut numeric_list = false;
            if name == "sum"
                && let Some(path) = d.fold_default(name, &dot.node)
                && d.open_method(name, &dot.node).is_some()
                && solved.declared_owner(dot.value).is_none()
            {
                let item = solved.list_center(dot.value);
                if item.and_then(|i| solved.list_center(i)).is_some() {
                    folds.push((dot, Some(path)));
                    continue;
                }
                if !settled && item.is_none_or(|i| facts.empty_receiver(i)) {
                    pending.push(dot);
                    waiting = true;
                    continue;
                }
                // A moving_window.sum method cannot apply to a known list.
                numeric_list = item.is_some();
            }
            // A field wins above. A nominal override still needs its
            // own receiver before we can use the default method.
            if (numeric_list
                || !d.methods.named(name).any(|(owner, f)| {
                    !owner.is_empty()
                        && !matches!(owner.as_str(), "str" | "float" | "list" | "result" | "opt")
                        && (!d.bundled.has_structure(owner)
                            || solved.declared_owner(dot.value) == Some(owner))
                        && f.visible_at(&dot.node, &d.attached.bands)
                }))
                && !d.attached.has(name, &dot.node)
            {
                if matches!(name.as_str(), "show" | "say")
                    && !d.effects.catalog.has_method_at(name, &dot.node)
                    && solved.empty_receiver(dot.action)
                    && let Some(owner) = g.closed_structure(dot.value).or_else(|| {
                        written_structure_receiver(g, &dot).filter(|owner| {
                            name == "show"
                                || (!d.effects.catalog.has_method_at("show", &dot.node)
                                    && d.shapes.get(*owner).is_some_and(|shape| {
                                        !shape
                                            .ordered
                                            .iter()
                                            .any(|(key, _)| key == "show" || key == "say")
                                    }))
                        })
                    })
                    && d.shapes.contains_key(owner)
                    && d.attached.display_for(owner).is_none()
                    && d.bundled.defining_scope(owner, &dot.node)
                    && (name == "show"
                        || (d.methods.get("", name).is_some_and(|f| {
                            d.bundled.in_console(&f.body) && schedule.published(f).is_some()
                        }) && solved.declared_field(dot.value, "show").is_none()
                            && d.methods.get(owner, "show").is_none()
                            && !d.attached.has("show", &dot.node)))
                {
                    // There is no standard Display of a named record.
                    // The .say default delegates to .show; do not decide
                    // any cases where another .show could be selected.
                    schedule.invalid.get_or_insert_with(|| {
                        d.locate(&dot.node, Diagnostic::missing_display(&dot.node, owner))
                    });
                    return None;
                }
                if let Some(role) = formatting_role(d, name) {
                    if wait_for_element
                        && solved.declared_owner(dot.value).is_none()
                        && facts.bound(dot.value) == Bound::default()
                    {
                        pending.push(dot);
                        waiting = true;
                        continue;
                    }
                    g.display_sites.push(dot.node);
                    g.displays.push((dot.value, role));
                    g.supply(dot.result, Bound::scalar(Base::Str));
                    g.include(dot.action, dot.now);
                    projected = true;
                    continue;
                }
                if let Some(f) = d.open_method(name, &dot.node) {
                    if schedule.sleeping(d, f) {
                        methods.push((f.clone(), dot, true));
                        projected = true;
                        continue;
                    }
                    if let Some(scheme) = schedule.published(f) {
                        let method = scheme.receiver_target(g);
                        dot.apply_method(g, method);
                        g.display_sites.push(dot.node);
                        projected = true;
                        continue;
                    }
                }
            }
            let default = d.fold_default(name, &dot.node);
            // A string needle excludes the predicate-taking Fold method.
            // An open receiver can still specialize to str or a record
            // with its own find field when the caller supplies the value.
            if default == Some("std::data::list::find")
                && facts.empty_receiver(dot.value)
                && solved
                    .arrow_input(dot.result)
                    .is_some_and(|input| facts.bound(input) == Bound::scalar(Base::Str))
            {
                demand_field(d, g, &dot, name, schedule);
                projected = true;
                continue;
            }
            if default.is_some() || d.attached.fold_method(name, &dot.node) {
                // A previous projection in this wave can still reveal a
                // nominal override. Only select the role once it settles.
                folds.push((dot, default));
                continue;
            }
            if (d.attached.index_method(name, &dot.node) || d.attached.has(name, &dot.node))
                && (!ordinary_method(d, name, &dot.node)
                    // A method of some other nominal type cannot be a
                    // candidate for this statically known scalar.
                    || (d.attached.scalar_methods.enabled()
                        && facts.bound(dot.value).scalars.sole_atom().is_some_and(|b| {
                            let role = d.attached.signature(name, &dot.node).map_or(attached::INDEX, |(r, _)| r.id);
                            d.attached.scalar_methods.has_receiver(b, role)
                        })))
            {
                let signature = if d.attached.index_method(name, &dot.node) {
                    None
                } else {
                    let Some(role) = d.attached.signature(name, &dot.node) else {
                        schedule.invalid = Some(
                            d.locate(&dot.node, error(&dot.node, Cause::Ambiguous(name.clone()))),
                        );
                        return None;
                    };
                    Some(role)
                };
                dot.select_keyed(g, signature, &d.attached)?;
                projected = true;
                continue;
            }
            if let Some(op) = d.attached.arithmetic(name, &dot.node) {
                arithmetic.push((dot, op));
                continue;
            }
            if dot.in_arm || value_method(d, name, &dot.node) || !facts.effect_receiver(dot.value) {
                pending.push(dot);
                continue;
            }
            let parents = solved.known(dot.action, &d.effects.catalog);
            if let Some((method, h)) =
                d.effects
                    .catalog
                    .inferred_method(name, parents.into_iter(), &dot.node)
            {
                if solved.possible_field(dot.value, &dot.key) {
                    schedule.invalid =
                        Some(d.locate(&dot.node, error(&dot.node, Cause::Ambiguous(name.clone()))));
                    return None;
                }
                g.methods
                    .push((dot.node.clone(), MethodPlan::Effect(method)));
                schedule.frozen.insert(dot.site, (method, h.clone()));
                selected.push((dot, h));
            } else {
                pending.push(dot);
            }
        }
        if projected || !selected.is_empty() {
            pending.extend(arithmetic.into_iter().map(|(dot, _)| dot));
            pending.extend(folds.into_iter().map(|(dot, _)| dot));
        } else {
            for (dot, default) in folds {
                if let Some(default) = default {
                    let scheme = if let Some(value) = d.bundled.imported(default) {
                        schedule.published(value.row_definition()?)?
                    } else {
                        let (module, name) = default.rsplit_once("::")?;
                        d.interfaces.as_ref()?.get(module)?.functions.get(name)?
                    };
                    let callee = scheme.receiver_target(g);
                    let output = g.apply_argument(callee, dot.value, None, dot.now, None);
                    g.flow(output, dot.result);
                    g.include(dot.action, dot.now);
                } else {
                    dot.apply_fold(g);
                }
                projected = true;
            }
            // Unrelated nominal methods must not hide a visible role.
            // The type of a receiver that another of them computes is not
            // known before that one has an output.
            let mut later = Vec::new();
            if g.has_casts() && arithmetic.len() > 1 {
                let results = g.reached(arithmetic.iter().map(|(dot, _)| dot.result));
                later = arithmetic
                    .extract_if(.., |(dot, _)| solved.has_open_source(dot.value, &results))
                    .collect();
                if arithmetic.is_empty() {
                    arithmetic = std::mem::take(&mut later);
                }
            }
            waiting |= !later.is_empty();
            pending.extend(later.into_iter().map(|(dot, _)| dot));
            let calls = if arithmetic.is_empty() {
                Default::default()
            } else {
                g.reference_operator_calls(&solved)
            };
            for (dot, op) in arithmetic {
                let method = g.callable(dot.result);
                if g.select_operand(dot.result, dot.value, &solved) {
                    g.operand_sites.push(dot.node.clone());
                }
                let output = g.arithmetic_member(
                    dot.value,
                    method.input,
                    op.infix(),
                    dot.site.1,
                    &dot.node,
                    &solved,
                    &calls,
                )?;
                g.flow(output, method.output);
                g.include(dot.action, dot.now);
                projected = true;
            }
            // No other selection can expose another receiver. Generate
            // the same requirements as for the unambiguous operator.
            if !(waiting && projected) {
                projected |= ordinary_infix(d, g)?;
            }
        }
        if !projected && selected.is_empty() && waiting {
            settled = true;
            dots = pending;
            continue;
        }
        settled = false;
        if !projected && selected.is_empty() && !reads.is_empty() {
            for (source, row) in reads.drain(..) {
                g.record_read_result(source, row, source);
                g.flow(source, row);
            }
            projected = true;
        }
        if !projected && selected.is_empty() {
            // A plain value has no receiver computation to supply a
            // competing effect method. An open callback is different:
            // lack of a visible parent is not a proof of an empty row.
            let waiting: std::collections::HashSet<_> = pending.iter().map(|d| d.now).collect();
            pending.retain(|dot| {
                if let Field::Name(name) = &dot.key
                    && g.field_writes.contains(&dot.result)
                {
                    g.require_field(dot.value, name.clone(), dot.result);
                    projected = true;
                    return false;
                }
                if let Field::Name(name) = &dot.key
                    && !value_method(d, name, &dot.node)
                    && !waiting.contains(&dot.action)
                    // A previous field contributes its row as a predecessor,
                    // even when pure. When no effect method of this name
                    // exists, that edge cannot compete with a record field.
                    && (solved.empty_receiver(dot.action) || !d.effects.catalog.has_method_at(name, &dot.node))
                    // A same-named field on another visible declaration
                    // must not hide a missing projection on an opaque one.
                    // A private representation cannot supply a field here.
                    && (facts.record_kind(dot.value) != Some(false)
                        || solved.declared_owner(dot.value).is_some_and(|owner|
                            !d.bundled.visible(owner, &dot.node)
                            && d.shapes.get(owner).is_some_and(|s| s.ordered.iter().any(|(key,_)|key==name))))
                {
                    g.field_demand(dot.value, name.clone(), dot.result,
                        dot.index.is_none().then(||d.bundled.field_scope(&dot.node)));
                    g.include(dot.action, dot.now);
                    projected = true;
                    return false;
                }
                true
            });
            if !projected {
                // Dispatch has exhausted its candidates. Diagnose a missing
                // member only for a closed scalar and a pure receiver.
                let scalar = solved.fixed_scalar_reader(
                    pending
                        .iter()
                        .map(|dot| dot.result)
                        .chain(positions.iter().map(|p| p.result)),
                );
                for dot in &pending {
                    if let Field::Name(name) = &dot.key
                        && dot.index.is_none()
                        && !waiting.contains(&dot.action)
                        && solved.empty_receiver(dot.action)
                        && !d.effects.catalog.has_method_at(name, &dot.node)
                        && !value_method(d, name, &dot.node)
                        && !solved.possible_field(dot.value, &dot.key)
                        && let Some(base) = scalar(dot.value)
                    {
                        schedule.invalid.get_or_insert_with(|| {
                            d.locate(
                                &dot.node,
                                missing_projection(&dot.node, name, Some(base.name())),
                            )
                        });
                        return None;
                    }
                }
                drop(scalar);
                for dot in pending {
                    let Field::Index(index) = dot.key else {
                        return None;
                    };
                    if !facts.unknown_tuple(dot.value) || g.field_writes.contains(&dot.result) {
                        return None;
                    }
                    dot.share_field_uses(g);
                    g.include(dot.action, dot.now);
                    positions.push(graph::Position {
                        input: dot.value,
                        index,
                        result: dot.result,
                    });
                }
                break;
            }
        }
        if methods.is_empty()
            && infix.is_empty()
            && !companions.is_empty()
            && !pending.is_empty()
            && selected.is_empty()
            && !waiting
            && reads.is_empty()
            && positions.is_empty()
            && chain
                .finish(d, g, &companions, &pending, schedule)
                .is_some()
        {
            finished = true;
            break;
        }
        for (dot, h) in selected {
            let mut source = Source {
                marker: None,
                d,
                position: h.position,
                params: &LexicalPorts::new(),
                locals,
                g,
                dots: &mut pending,
                in_arm: true,
                owner: dot.owner,
                schedule,
            };
            let out = source.handle(h, dot.action, dot.value, dot.now, Site::Named)?;
            g.flow(out, dot.result);
        }
        // Keep every selection in this wave on the same solved graph.
        // After selection all requested declarations can be checked as
        // one group, including cycles through a peer in the same wave.
        drop(companions);
        if !infix.is_empty() || !methods.is_empty() {
            let Body::Entry(entry) = &mut body else {
                for (method, call) in infix {
                    schedule.defer(call.owner, Rc::as_ptr(&method));
                }
                for (method, dot, _) in methods {
                    schedule.defer(dot.owner, Rc::as_ptr(&method));
                }
                return None;
            };
            let group = infix
                .iter()
                .map(|(f, _)| f)
                .chain(methods.iter().map(|(f, _, _)| f))
                .filter_map(|f| entry.sleeping.remove(&Rc::as_ptr(f)))
                .collect();
            if let Err(e) = entry.solve_requested(group) {
                schedule.invalid = Some(e);
                return None;
            }
            for (method, call) in infix {
                g.enter_module(&call.node);
                let method = schedule.receiver_target(g, locals, call.owner, &method)?;
                let fun = g.apply_argument(method, call.left, None, call.now, None);
                let output = g.call(fun, call.right, None, call.now);
                g.flow(output, call.result);
            }
            for (method, dot, display) in methods {
                g.enter_module(&dot.node);
                let method = schedule.receiver_target(g, locals, dot.owner, &method)?;
                dot.apply_method(g, method);
                if display {
                    g.display_sites.push(dot.node);
                }
            }
        }
        dots = pending;
    }
    let d = body.driver();
    if (!finished && !finish_graph(g, &positions)?)
        || g.explicit_display
            .iter()
            .any(|&id| missing_display(d, g, id))
    {
        return Some(false);
    }
    if !g.list_cases.is_empty() {
        let inputs = g.record_inputs();
        for case in std::mem::take(&mut g.list_cases) {
            let required = g.required_list_fields(&inputs, &case.open);
            if let Err(e) = case.coverage.check(&case.site, &required) {
                schedule.invalid = Some(d.locate(&case.site, e));
                return None;
            }
        }
    }
    g.positions = positions;
    if let Err(e) = g.check_applications(d).and_then(|_| g.result_choices(d)) {
        schedule.invalid.get_or_insert(e);
        return None;
    }
    if let Some(selections) = g.selections.take() {
        members::observe(d, g, &selections);
    }
    Some(true)
}

// No possible competing method determines this projection already.
fn structural_field<'a>(d: &Driver<'_>, g: &Graph, dot: &'a Dot) -> Option<&'a String> {
    let Field::Name(name) = &dot.key else {
        return None;
    };
    (!(d.lib.standard_entry && matches!(name.as_str(), "get" | "run" | "update"))
        && !value_method(d, name, &dot.node)
        && !d
            .interfaces
            .as_ref()
            .is_some_and(|all| all.has_method(name))
        && (!d.attached.projected_fields.contains(name)
            || missing_fixed_field(d, g, dot, name).is_some())
        && !d.local_library_field(name, &dot.node)
        && !d.effects.catalog.has_method_at(name, &dot.node))
    .then_some(name)
}

// An identically named field on another declaration is not a candidate for
// this formal. A cast can still select that other receiver in the usual wave.
fn missing_fixed_field<'a>(d: &Driver<'_>, g: &'a Graph, dot: &Dot, name: &str) -> Option<&'a str> {
    let captured = g.captured_structure_inputs.contains(&dot.value);
    if !captured {
        g.written_structure_inputs.get(&dot.value)?;
    }
    let owner = g.declared_owner(dot.value)?;
    let shape = d.shapes.get(owner)?;
    if shape.types.contains_key(name) {
        return None;
    }
    // §4.4: a selector inside a structural projection has the same
    // receiver as the outer projection tail. The selector itself has
    // no preceding receiver sibling. Only a decoded selector site (not
    // a nested call argument) can use this provenance.
    let projection = if dot.node.kind() == K::IdentifierExpression {
        dot.node
            .ancestors()
            .find(syntax::structural_projection)
            .filter(|tail| {
                syntax::projection_entries(tail)
                    .is_ok_and(|entries| entries.iter().any(|entry| entry.site == dot.node))
            })
    } else {
        None
    };
    let tail = projection.as_ref().unwrap_or(&dot.node);
    if captured {
        // The original written layout reached this exact port by
        // lexical capture, not by probing a competing receiver.
        return (shape.named_struct && plain_structure_receiver(tail)).then_some(owner);
    }
    let declaration = plain_written_structure_receiver(g, dot, tail)?;
    // Inline lambdas share this graph, adding fresh ports for their
    // own parameters. Their captures retain the original formal port.
    // A separate named declaration still needs a lifted-input witness.
    let binding = dot.node.ancestors().find(|node| {
        node.kind() == K::BindingStatement && super::super::super::super::modules::function(node)
    })?;
    if &binding != declaration {
        return None;
    }
    Some(owner)
}

fn demand_field(d: &Driver<'_>, g: &mut Graph, dot: &Dot, name: &str, schedule: &mut Schedule) {
    // Method selection has ruled out a competing interpretation. Do not
    // synthesize an open record field on a written formal or lifted input
    // whose resolved declaration already fixes all its fields.
    if let Some(owner) = missing_fixed_field(d, g, dot, name) {
        schedule.invalid.get_or_insert_with(|| {
            d.locate(&dot.node, missing_projection(&dot.node, name, Some(owner)))
        });
        return;
    }
    // §4.6. The canonical reference has only the run field. Its
    // built-in methods are resolved before this ordinary field demand.
    // A reference annotation installs its nominal identity on the
    // original graph port, so it cannot supply an arbitrary open field.
    // The caller has ruled out competing role, companion and effect
    // methods (including cast candidates); do not diagnose those here.
    if g.is_reference(dot.value) && !matches!(name, "run" | "get" | "update") {
        schedule
            .invalid
            .get_or_insert_with(|| d.locate(&dot.node, missing_projection(&dot.node, name, None)));
        return;
    }
    // A scalar cannot provide a record field. Retain the missing
    // member and its source span before solving the projection.
    let bound = g.receiver_bound(dot.value);
    if bound.scalars != Union::NEVER {
        schedule.invalid.get_or_insert_with(|| {
            let scalar = bound
                .scalars
                .sole_atom()
                .filter(|&b| bound == Bound::scalar(b));
            d.locate(
                &dot.node,
                missing_projection(&dot.node, name, scalar.map(Base::name)),
            )
        });
    }
    g.note_strict_binding_field(dot.value, &dot.key, &dot.node);
    g.note_result_field_view(dot.value, &dot.key, dot.result);
    g.field_demand(
        dot.value,
        name.into(),
        dot.result,
        Some(d.bundled.field_scope(&dot.node)),
    );
    g.include(dot.action, dot.now);
}

pub(super) fn check_defaults(d: &Driver<'_>, g: &Graph, schedule: &mut Schedule) -> Option<()> {
    if let Some(field) = g.invalid_binding_default() {
        schedule.invalid = Some(d.locate(field, mismatch(field)));
        return None;
    }
    Some(())
}

fn structured_pattern(node: &Node) -> bool {
    let node = pattern::ungroup(node);
    packets::string_pattern(&node)
        || single(&node).ok().is_some_and(|head| {
            head.kind() == K::RecordPattern
                || head.kind() == K::ParenthesizedPattern && syntax::comma(&head)
        })
}

// Ordinary value arms can require the singleton Unit type without adding a
// discriminator. Catch value arms and constructor payloads keep their own routing.
fn unit_value_pattern(node: &Node) -> bool {
    one(&pattern::ungroup(node), K::ParenthesizedPattern)
        .is_ok_and(|head| head.first_child().is_none() && !syntax::comma(&head))
}

fn tuple_with_alias(node: &Node) -> Option<(Node, Vec<String>)> {
    let node = pattern::ungroup(node);
    if node.first_child()?.kind() != K::ParenthesizedPattern
        || !node
            .children()
            .skip(1)
            .any(|part| part.kind() == K::PatternAliasTail)
    {
        return None;
    }
    let [(head, aliases)] = pattern::alternatives(&node).ok()?.try_into().ok()?;
    (head.kind() == K::ParenthesizedPattern && syntax::comma(&head)).then_some((head, aliases))
}

// A plain name (possibly grouped) must still use the exact written input
// port. Names with the same spelling or computed/cast receivers do not
// establish that identity.
fn plain_written_structure_receiver<'a>(g: &'a Graph, dot: &Dot, tail: &Node) -> Option<&'a Node> {
    let declaration = &g.written_structure_inputs.get(&dot.value)?.declaration;
    plain_structure_receiver(tail).then_some(declaration)
}

fn plain_structure_receiver(tail: &Node) -> bool {
    let mut receiver = match tail.prev_sibling() {
        Some(receiver) if receiver.prev_sibling().is_none() => receiver,
        _ => return false,
    };
    loop {
        match receiver.kind() {
            K::IdentifierExpression => return true,
            K::ParenthesizedExpression if !syntax::comma(&receiver) => {}
            K::OperatorChain => {}
            _ => return false,
        }
        let Ok(inner) = single(&receiver) else {
            return false;
        };
        receiver = inner;
    }
}

// The Display default has a narrower contract: only the direct formal
// at the head of its own expression body.
fn written_structure_receiver<'a>(g: &'a Graph, dot: &Dot) -> Option<&'a str> {
    if !g.written_structure_inputs.get(&dot.value)?.direct_display {
        return None;
    }
    let declaration = plain_written_structure_receiver(g, dot, &dot.node)?;
    let body = dot.node.parent()?.parent()?;
    if body.kind() != K::BindingBody || body.parent().as_ref() != Some(declaration) {
        return None;
    }
    g.declared_owner(dot.value)
}

fn formatting_role(d: &Driver<'_>, name: &str) -> Option<Formatting> {
    Formatting::method(name).filter(|role| role.available(d.lib))
}

fn value_method(d: &Driver<'_>, name: &str, site: &Node) -> bool {
    name == "throw"
        || formatting_role(d, name).is_some()
        || d.fold_default(name, site).is_some()
        || d.attached.fold_method(name, site)
        || d.attached.index_method(name, site)
        || d.attached.arithmetic(name, site).is_some()
        || d.attached.has(name, site)
        || ordinary_method(d, name, site)
}

// Specializing a call may load executable library bodies. These are
// already represented by the cached library interface. Their presence
// must not change the constraints on an unrelated abstract receiver.
fn ordinary_method(d: &Driver<'_>, name: &str, site: &Node) -> bool {
    d.methods.named(name).any(|(owner, f)| {
        !matches!(owner.as_str(), "str" | "float" | "list" | "result" | "opt")
            && (d.interfaces.is_none() || text::opaque(owner).is_none())
            && d.method_visible(owner, f, site)
    })
}
