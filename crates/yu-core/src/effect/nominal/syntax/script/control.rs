use super::super::operators::Infix;
use super::*;
pub(super) mod tagged_case;

// Only recognise a payload whose final value is syntactically Unit.
// In particular a later, unreachable Unit pattern cannot narrow a non-Unit input.
pub(super) fn unit_result(mut node: Node) -> bool {
    loop {
        match node.kind() {
            K::ParenthesizedExpression if super::super::acts::empty_call(&node).is_ok() => {
                return true;
            }
            K::OperatorChain | K::Statement => {}
            K::ParenthesizedExpression if !product::comma(&node) => {}
            K::BracedStatementBlockExpression if !product::record_literal(&node) => {
                let Some(last) = node.children().filter(|s| s.kind() == K::Statement).last() else {
                    return false;
                };
                node = last;
                continue;
            }
            _ => return false,
        }
        let Ok(inner) = single(&node) else {
            return false;
        };
        node = inner;
    }
}

// Keep the assignment token's own offset: the RHS can contain other
// operators with independent numeric and nominal dispatch decisions.
pub(super) fn compound(tail: &Node) -> Option<(Infix, u32)> {
    let op = match tail.first_token()?.text() {
        "+=" => Infix::Add,
        "-=" => Infix::Sub,
        "*=" => Infix::Mul,
        "/=" => Infix::Div,
        _ => return None,
    };
    Some((op, tail.text_range().start().into()))
}

// §3c.6. An intermediate index selects a list element. The final
// index also admits a string range, with a distinct write contract.
pub(super) fn assignment_path(tails: &[Node]) -> Option<(&[Node], Option<&Node>)> {
    let (path, index) = match tails.split_last() {
        Some((index, path)) if index.kind() == K::IndexTail => (path, Some(index)),
        _ => (tails, None),
    };
    path.iter()
        .all(|t| matches!(t.kind(), K::FieldTail | K::IndexTail))
        .then_some((path, index))
}

// Keep the first arm inline. Only an elsif chain needs a buffer.
type Arms<T> = std::iter::Chain<std::iter::Once<T>, std::vec::IntoIter<T>>;

pub(super) fn case_arm(arm: &Node) -> Check<(Node, Option<Node>, Node)> {
    let mut parts = arm.children().peekable();
    let pattern = parts
        .next_if(|n| n.kind() == K::Pattern)
        .ok_or_else(|| unsupported(arm))?;
    let guard = parts
        .next_if(|n| n.kind() == K::CaseGuard)
        .as_ref()
        .map(single)
        .transpose()?;
    let body = parts.next().ok_or_else(|| unsupported(arm))?;
    if parts.next().is_some() {
        return Err(unsupported(arm));
    }
    Ok((pattern, guard, body))
}

/// §3.6. Prefix and postfix use the same evaluation order. Only
/// the absence of the final else introduces an option.
pub(super) fn branches<T>(
    n: &Node,
    mut arm: impl FnMut(Node, Node) -> Check<T>,
) -> Check<(Arms<T>, Option<Node>)> {
    let mut parts = n.children();
    let mut rest = Vec::new();
    let (first, fallback) = if n.kind() == K::PostfixIfExpression {
        let (Some(body), Some(test), None) = (parts.next(), parts.next(), parts.next()) else {
            return Err(unsupported(n));
        };
        (arm(single(&test)?, body)?, None)
    } else {
        let mut visit = |a: Node| {
            let mut children = a.children();
            let (Some(test), Some(body), None) =
                (children.next(), children.next(), children.next())
            else {
                return Err(unsupported(&a));
            };
            arm(single(&test)?, body)
        };
        let first = visit(
            parts
                .next()
                .filter(|a| a.kind() == K::IfArm)
                .ok_or_else(|| unsupported(n))?,
        )?;
        let mut fallback = None;
        for a in parts {
            match a.kind() {
                K::IfArm if fallback.is_none() => rest.push(visit(a)?),
                K::ElseArm if fallback.is_none() => fallback = Some(single(&a)?),
                _ => return Err(unsupported(&a)),
            }
        }
        (first, fallback)
    };
    Ok((std::iter::once(first).chain(rest), fallback))
}

impl Prelude {
    // Use the declaration exported by the prelude even under a
    // shadowing local binding of just or nil.
    pub(super) fn option_tags(&self) -> Option<[crate::effect::nominal::Key; 2]> {
        let owner = self.exports.owner("opt")?;
        let just = self.exports.constructor(owner, "just")?;
        let nil = self.exports.constructor(owner, "nil")?;
        (self.exports.layout(owner).0 == 1 && self.exports.unary(just) && !self.exports.unary(nil))
            .then_some([just, nil])
    }
}

// An if without elsif has a fixed set of sites. Its conditions, values
// and jump targets must still be compiled in each caller's environment.
#[derive(Clone)]
pub(super) struct SingleArm {
    condition: Node,
    body: Node,
    fallback: Option<Node>,
}

impl Driver<'_> {
    fn conditional_arms<T>(
        &mut self,
        n: &Node,
        mut arm: impl FnMut(&mut Self, &Node, &Node) -> Check<T>,
    ) -> Check<(Arms<T>, Option<Node>)> {
        if self.depth == 0 || n.text_range().is_empty() {
            return branches(n, |test, body| arm(self, &test, &body));
        }
        if let Some((site, saved)) = self.single_arms.get_key_value(n)
            // Equal green nodes at the same offset can have different roots.
            && site.ancestors().last() == n.ancestors().last()
        {
            let SingleArm {
                condition,
                body,
                fallback,
            } = saved.clone();
            let result = arm(self, &condition, &body)?;
            return Ok((std::iter::once(result).chain(Vec::new()), fallback));
        }
        // Preserve the order of diagnostics even on malformed later arms.
        // Store only after the original traversal has succeeded.
        let mut pair = None;
        let (pending, fallback) = branches(n, |condition, body| {
            let result = arm(self, &condition, &body)?;
            pair = Some((condition, body));
            Ok(result)
        })?;
        if pending.size_hint().1 == Some(1)
            && let Some((condition, body)) = pair
        {
            // Keep the original key and its sites together on a root collision.
            self.single_arms
                .entry(n.clone())
                .or_insert_with(|| SingleArm {
                    condition,
                    body,
                    fallback: fallback.clone(),
                });
        }
        Ok((pending, fallback))
    }

    pub(super) fn conditional(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        // Keep a flat sequence even for a long elsif chain. A taken
        // arm skips all the remaining tests and their merge code.
        // Borrow the caller's names for a plain arm. Blocks, closures
        // and with clauses already copy the scope in expr.
        let (pending, fallback) = self.conditional_arms(n, |d, condition, body| {
            let bit = d.condition_expr(env, condition)?;
            d.begin_choice(bit, n, |d| d.expr(env, body))
        })?;
        let (just, value) = match fallback {
            Some(other) => (None, self.expr(env, &other)?),
            None => {
                let [just, nil] = self.lib.option_tags().ok_or_else(|| unsupported(n))?;
                (Some(just), Data::Symbol(Tag::Enum(nil), None))
            }
        };
        self.join_conditional(n, pending, just, value)
    }

    fn join_conditional(
        &mut self,
        n: &Node,
        pending: Arms<(usize, usize, Data)>,
        just: Option<crate::effect::nominal::Key>,
        mut value: Data,
    ) -> Check<Data> {
        // Join a flat reference chain once. Repeated binary closure joins
        // would copy the alternatives of every suffix of the chain.
        if just.is_none()
            && pending.size_hint().0 > 1
            && value.is_reference()
            && pending.clone().all(|(_, _, arm)| arm.is_reference())
            && (value.reference_run().is_some()
                || pending
                    .clone()
                    .any(|(_, _, arm)| arm.reference_run().is_some()))
        {
            // No dispatch packet is needed when every branch returns the
            // same reference. The arm bodies have already been emitted.
            if let Data::Record(_, fields) = &value
                && pending.clone().all(
                    |(_, _, arm)| matches!(arm, Data::Record(_, other) if Rc::ptr_eq(fields, &other)),
                )
            {
                for (_, skip, _) in pending {
                    self.patch(skip);
                }
                return Ok(value);
            }
            return self.merge_reference_arms(value, pending, n);
        }
        for (test, skip, yes) in pending.rev() {
            self.patch(skip);
            let yes = match just {
                Some(key) => Tag::Enum(key).build(yes),
                None => yes,
            };
            // Both arms are already available scalars. With no steps
            // between the test, skip and join, both control paths go
            // straight to the same lazy selection. Keep the test slot
            // and its evaluation. No earlier edge can enter either arm.
            if test + 1 == skip
                && self.steps.len() == skip + 1
                && matches!(yes, Data::Scalar(..) | Data::Inferred(..))
                && matches!(value, Data::Scalar(..) | Data::Inferred(..))
                && let Step::Unless { test: slot, target } = self.steps[test]
                && target == skip + 1
                && matches!(self.steps[skip], Step::Jump(end) if end == target)
            {
                self.steps.truncate(test);
                value = self.select_scalar(slot, yes, value, n)?;
            } else {
                value = self.merge(test, yes, value, n)?;
            }
        }
        Ok(value)
    }

    fn begin_choice(
        &mut self,
        bit: Data,
        n: &Node,
        arm: impl FnOnce(&mut Self) -> Check<Data>,
    ) -> Check<(usize, usize, Data)> {
        let test = self.unless(bit, n)?;
        let yes = arm(self)?;
        if let Data::Tuple(fields) = &yes {
            self.recursive_product(n, fields)?;
        }
        let skip = self.steps.len();
        self.steps.push(Step::Jump(usize::MAX));
        self.patch(test);
        Ok((test, skip, yes))
    }

    pub(super) fn case(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        use super::super::branch::decision::{Case, Dispatch, Import};
        let case = Case::read(n)?;
        if case.label.is_none() {
            for pat in case
                .block
                .children()
                .filter(|a| a.kind() == K::CaseArm)
                .filter_map(|a| a.first_child())
            {
                if pat.descendants().any(|n| {
                    n.kind() == K::SymbolPattern
                        && patterns::choice_pattern_of(&n).as_ref() == Some(&pat)
                }) || patterns::has_nominal_payload_choice(&pat)
                {
                    self.check_ordinary_choice(&pat)?;
                }
            }
        }
        if case.label.is_some()
            && let Some(arm) = labels::unit_arm(&case, self.types_at(n), &self.lib.exports)
        {
            let mut local = env.clone();
            local.insert(
                arm.label,
                Data::Label(labels::Label::Retry(self.steps.len())),
            );
            if let Some(name) = arm.binding {
                local.insert(name, Data::unit());
            }
            return self.scoped_expr(local, &arm.body);
        }
        let mut subject = self.expr(env, &case.subject)?;
        if case.label.is_none()
            && let Data::Choice(slot) = subject
            && let Some(v) = self.stored_variant(slot, &case.subject)?
        {
            subject = v;
        }
        if case.label.is_none()
            && let Some(plan) = tagged_case::Case::read(self, &case.subject, &case.block)
            && plan.needs_lowering(&subject)
        {
            return plan.lower(self, env, subject, &case.block);
        }
        if case.label.is_none() && lists::pattern::uses_list(&case.block) {
            let subject = self.list_input(subject);
            return self.caller_case(env, subject, &case.block, false);
        }
        let subject = self.scalar_input(subject, &case.subject);
        let mut typed = false;
        if case.label.is_none() {
            for arm in case.block.children().filter(|n| n.kind() == K::CaseArm) {
                if let Some(pat) = arm.first_child() {
                    typed |= super::super::branch::decision::pattern::case_annotation(
                        self.types_at(&pat),
                        &pat,
                    )?
                    .is_some();
                }
            }
        }
        if typed
            && !matches!(
                subject,
                Data::Scalar(..) | Data::Inferred(..) | Data::Never(_)
            )
        {
            return Err(mismatch(&case.subject));
        }
        // §3b.1. A binding or wildcard can be the only pattern, so
        // there need not be a list or record pattern to select this path.
        // Require a known representation. A heterogeneous Choice still
        // needs a use that checks each of its alternatives separately.
        if case.label.is_none()
            && (subject.is_sequence()
                || subject.callable()
                || matches!(
                    subject,
                    Data::Tuple(_) | Data::Record(..) | Data::Range(_) | Data::ListView(_)
                ))
        {
            return self.caller_case(env, subject, &case.block, false);
        }
        // An ordinary Boolean case does not install a junction handler.
        // Branch in the caller so that lexical exits retain their target.
        if case.label.is_none()
            && let Some([no, yes]) = boolean_arms(&case.block)
        {
            let (test, skip, yes) = self.begin_choice(subject, n, |d| d.expr(env, &yes))?;
            let no = self.expr(env, &no)?;
            self.patch(skip);
            return self.merge(test, yes, no, n);
        }
        // A known Boolean can use caller-frame pattern matching without
        // converting the catch-all into the other Boolean literal. In
        // particular, preserve the lexical binding of the evaluated subject.
        if case.label.is_none()
            && self.has_routed_tail()
            && let Data::Scalar(Base::Bool, expr) = &subject
            && let Some((_, binding)) = boolean_binding_arm(&case.block, self.types_at(&case.block))
            && boolean_binding_arm(&case.block, &self.lib.exports)
                .is_some_and(|(_, other)| other == binding)
        {
            let subject = match expr {
                Expr::Read(_) | Expr::Literal(_) => subject,
                _ => self.store(Base::Bool, expr.clone()),
            };
            return self.caller_case(env, subject, &case.block, false);
        }
        if matches!(
            subject,
            Data::Scalar(..) | Data::Inferred(..) | Data::Never(_)
        ) {
            let defs = self.lib.script_case(
                &case,
                if typed {
                    self.types_at(&case.block)
                } else {
                    &self.types
                },
                self.library.next_symbol(),
                &|id, site| {
                    let value = match env.get(id) {
                        Some(value) => value,
                        // The scalar helper cannot name a record
                        // constructor. Keep the coverage result and
                        // let the caller resolve and build this arm.
                        None if self.local_constructor(env.position, id, site)?.is_some() => {
                            return Err(unsupported(site));
                        }
                        None => match self.lookup_global(env, id, site)? {
                            Some(value) => value,
                            None if self.shapes.contains_key(id) => return Err(unsupported(site)),
                            None => return Ok(None),
                        },
                    };
                    let import = match value {
                        Data::Scalar(_, Expr::Literal(v)) => Import::Literal(v.clone()),
                        Data::Scalar(_, Expr::Read(i)) | Data::Inferred(Expr::Read(i), _) => {
                            Import::Capture(i - 1)
                        }
                        Data::Function(f) => Import::Function(
                            self.library
                                .symbol(id, &f.body)
                                .ok_or_else(|| unsupported(site))?,
                        ),
                        _ => return Err(unsupported(site)),
                    };
                    Ok(Some(import))
                },
                &|site| {
                    self.bare_return(env.position, site, |name| {
                        env.get(name).is_some()
                            || env.marker.as_ref().is_some_and(|(n, _)| n == site)
                    })
                    .is_some()
                },
            )?;
            let defs = match defs {
                Dispatch::Lifted(defs) => defs,
                Dispatch::Caller { covered } => {
                    let subject = if typed {
                        // A caller-frame case can make several typed views.
                        // Save the result rather than evaluating the input
                        // again for each ascription or binder read.
                        match subject {
                            Data::Scalar(base, e)
                                if !matches!(e, Expr::Read(_) | Expr::Literal(_)) =>
                            {
                                self.store(base, e)
                            }
                            Data::Inferred(e, bound)
                                if !matches!(e, Expr::Read(_) | Expr::Literal(_)) =>
                            {
                                Data::Inferred(self.push(e, Event::Private), bound)
                            }
                            other => other,
                        }
                    } else {
                        subject
                    };
                    return self.caller_case(env, subject, &case.block, covered);
                }
            };
            if let Some(c) = &mut self.cps {
                for (_, block) in &defs {
                    c.close_entry(block);
                }
            }
            let address = self.library.add_case(defs)?;
            return match subject {
                Data::Scalar(_, arg) | Data::Inferred(arg, _) => {
                    Ok(self.inferred(Expr::Call(address, Box::new(arg))))
                }
                // The scrutinee already left this path. Still check the arms.
                Data::Never(_) => Ok(subject),
                _ => Err(mismatch(&case.subject)),
            };
        }
        if case.label.is_some() {
            return Err(unsupported(n));
        }
        if let Data::Variant(slot, origin) = subject {
            return self.dispatch_variant(slot, origin, n, |d, v| {
                d.symbol_case(env, v, &case.block, &case.subject)
            });
        }
        self.symbol_case(env, subject, &case.block, &case.subject)
    }

    fn symbol_case(&mut self, env: &Env, subject: Data, arms: &Node, site: &Node) -> Check<Data> {
        use super::super::branch::decision::pattern::Atom;
        let Data::Symbol(label, payload) = subject else {
            return Err(mismatch(site));
        };
        let Tag::Symbol(label) = label else {
            return self.nominal_case(env, label, payload, arms, site);
        };
        // A structural tag without a payload denotes a tagged Unit. Keep
        // the constructor representation intact until this elimination site.
        let explicit = payload.is_some();
        let payload = payload.unwrap_or_else(|| Rc::new(Data::unit()));
        let test_payload = !matches!(&*payload, Data::Tuple(xs) if xs.is_empty())
            && patterns::tested_payload(arms);
        let mut projected = Vec::new();
        let mut guarded = Vec::new();
        let mut residual = None;
        let mut rows = arms
            .children()
            .filter(|a| a.kind() == K::CaseArm)
            .peekable();
        while let Some(arm) = rows.next() {
            let (pat, guard, body) = case_arm(&arm)?;
            let pat = super::super::branch::decision::pattern::ungroup(&pat);
            let mut fields = pat.children();
            let tag = fields.next().ok_or_else(|| unsupported(&pat))?;
            let arg = if tag.kind() == K::IdentifierPattern {
                let Atom::Bind(name) = Atom::read(self.types_at(&tag), &tag)? else {
                    return Err(mismatch(&pat));
                };
                if !name.is_empty() {
                    if rows.peek().is_some() || guard.is_some() {
                        return Err(unsupported(&pat));
                    }
                    let original = Data::Symbol(
                        Tag::Symbol(label.clone()),
                        explicit.then(|| payload.clone()),
                    );
                    residual = Some((name, original));
                }
                None
            } else if tag.kind() != K::SymbolPattern {
                return Err(unsupported(&pat));
            } else if identifier(&tag)? != label {
                continue;
            } else {
                let arg = fields
                    .next()
                    .map(|field| {
                        if !matches!(
                            field.kind(),
                            K::PatternMlApplicationTail | K::PatternCallTail
                        ) {
                            return Err(unsupported(&field));
                        }
                        one(&field, K::Pattern)
                    })
                    .transpose()?;
                if arg.is_none() && !matches!(&*payload, Data::Tuple(items) if items.is_empty()) {
                    return Err(error(&pat, Cause::Arity));
                }
                arg
            };
            if fields.next().is_some() {
                return Err(unsupported(&arm));
            }
            if test_payload {
                // A tag alone cannot commit an arm with a refutable
                // argument. A final binder receives the unprojected value.
                projected.push((arg.unwrap_or(pat), guard, body));
            } else if let Some(test) = guard {
                guarded.push((arg, test, body));
            } else {
                return self.tag_arms(env, Some(payload), guarded, (arg, body), residual, site);
            }
        }
        if !projected.is_empty() {
            self.projected_rows(
                env,
                Rc::unwrap_or_clone(payload),
                arms,
                false,
                projected.into_iter().map(Ok),
                residual,
                patterns::ProjectedLeaf::Ordinary,
            )
        } else if guarded.is_empty() {
            // No arm admits this tag in the inferred symbol type.
            Err(mismatch(site))
        } else {
            Err(error(site, Cause::NonExhaustiveCase))
        }
    }

    // The tag is already known on this path. Test only matching arms,
    // binding the payload separately before each guard.
    pub(super) fn tag_arms(
        &mut self,
        env: &Env,
        payload: Option<Rc<Data>>,
        guarded: Vec<(Option<Node>, Node, Node)>,
        fallback: (Option<Node>, Node),
        residual: Option<(String, Data)>,
        site: &Node,
    ) -> Check<Data> {
        let bind = |d: &mut Self, arg: Option<Node>, payload: Option<Rc<Data>>| -> Check<Env> {
            let mut local = env.clone();
            if let Some(pat) = arg {
                let value = payload.ok_or_else(|| error(&pat, Cause::Arity))?;
                d.bind(&mut local, &pat, Rc::unwrap_or_clone(value), &pat)?;
            }
            Ok(local)
        };
        let mut pending = Vec::with_capacity(guarded.len());
        for (arg, test, body) in guarded {
            let mut local = bind(self, arg, payload.clone())?;
            let bit = self.condition_expr(&mut local, &test)?;
            pending.push(self.begin_choice(bit, &test, |d| d.scoped_expr(local, &body))?);
        }
        let mut local = bind(self, fallback.0, payload)?;
        if let Some((name, value)) = residual {
            local.insert(name, value);
        }
        let mut value = self.scoped_expr(local, &fallback.1)?;
        for (test, skip, yes) in pending.into_iter().rev() {
            self.patch(skip);
            value = self.merge(test, yes, value, site)?;
        }
        Ok(value)
    }

    pub(super) fn assign(&mut self, env: &mut Env, site: &Node, nodes: &[Node]) -> Check<Data> {
        let [id, between @ .., tail] = nodes else {
            return Err(unsupported(site));
        };
        let name = references::key(id).ok_or_else(|| unsupported(id))?;
        let target = self.lookup(env, &name, id)?;
        if let Some(c) = &mut self.cps
            && !matches!(target, Data::Cell(_))
        {
            c.custom_write(tail);
        }
        use references::Access;
        let (steps, index_site) = assignment_path(between).ok_or_else(|| unsupported(site))?;
        let mut path = Vec::with_capacity(steps.len());
        for step in steps {
            path.push(if step.kind() == K::IndexTail {
                let key = single(&one(step, K::IndexItem)?)?;
                let value = self.expr(env, &key)?;
                if matches!(value, Data::Never(_)) {
                    return Ok(value);
                }
                let key = self.scalar_input(value, step).int(step)?;
                // A later index or the RHS can mutate the index source.
                Access::Index(Expr::Read(self.slot(key) + 1))
            } else {
                Access::Field(identifier(step)?)
            });
        }
        let op = compound(tail);
        let index = if let Some(i) = index_site {
            let key = single(&one(i, K::IndexItem)?)?;
            let value = self.expr(env, &key)?;
            Some(if op.is_some() && !matches!(value, Data::Range(_)) {
                self.snapshot(&value, i)?
            } else {
                value
            })
        } else {
            None
        };
        // Resolve the location once. The write below still sees the live
        // reference, including changes the RHS made to sibling locations.
        let left = if let Some(op) = op {
            let mut old = self.read_reference(env, &target, id)?;
            if matches!(old, Data::Never(_)) {
                return Ok(old);
            }
            old = self.read_path(old, &path, site)?;
            if let (Some(key), Some(i)) = (&index, index_site) {
                old = if let Data::Range(range) = key {
                    self.slice_string(old, (**range).clone(), site)?
                } else {
                    self.index_value(env, old, key.clone(), i, i)?
                };
            }
            Some((op, old))
        } else {
            None
        };
        let rhs = self.expr(env, &single(tail)?)?;
        if matches!(target, Data::Never(_)) {
            return Ok(target);
        }
        if matches!(rhs, Data::Never(_)) {
            return Ok(rhs);
        }
        let new = match left {
            Some(((op, pos), old)) => self.infix_value(env, (old, rhs), op, tail, pos)?,
            None => rhs,
        };
        if matches!(new, Data::Never(_)) {
            return Ok(new);
        }
        use references::Change;
        let change = if let Some(Data::Range(range)) = index {
            let mut range = Rc::unwrap_or_clone(range);
            // Capture the arguments once. Each invocation of run supplies
            // its own current string, including for user-defined references.
            let insert = self.scalar_input(new, site).require(Base::Str, site)?;
            // Half-open endpoints include an arithmetic adjustment. Keep
            // relocatable registers if the callback crosses a resumption.
            range.start = Expr::Read(self.slot(range.start) + 1);
            range.end = range.end.map(|e| Expr::Read(self.slot(e) + 1));
            Change::Splice(range, insert)
        } else if let Some(key) = index {
            let key = self.scalar_input(key, site).int(site)?;
            if let Data::Cell(slot) = &target
                && path.iter().all(|step| matches!(step, Access::Field(_)))
            {
                self.update(slot, Some((&path, key)), new, site)?;
                return Ok(Data::unit());
            }
            Change::Item(key, new)
        } else if !path.is_empty() {
            let value = new;
            // Use the solved site first, then a previously declared cell.
            // Patch still reads the current value after this RHS evaluation.
            let base = self
                .decisions
                .representations
                .get(tail)
                .copied()
                .or_else(|| self.written_field_center(&target, steps));
            if let Some(capture) = &mut self.cps {
                capture.assignment(tail, base);
            }
            let value = if let Some(base @ (Base::Rat | Base::Float)) = base {
                self.reference_value(value, base, site)?
            } else {
                value
            };
            Change::Replace(value)
        } else if let Data::Cell(slot) = target {
            self.update(&slot, None, new, site)?;
            return Ok(Data::unit());
        } else {
            Change::Replace(new)
        };
        let view = match &target {
            Data::Cell(slot) => slot.column_view(),
            _ => lists::Completion::Literal,
        };
        let patch = Data::Patch(Rc::new(references::Patch { path, change, view }));
        self.supply(env, Data::ReferenceRun(Rc::new(target)), patch, site)
    }
}

// Recognize an unguarded Boolean literal and a final ordinary name.
// Resolve the name in the supplied scope: a visible constructor is not
// a binding, even when it has the same syntactic form.
pub(super) fn boolean_binding_arm(
    block: &Node,
    types: &super::super::declarations::Scope,
) -> Option<(Node, String)> {
    use super::super::branch::decision::pattern::Atom;
    let mut arms = block.children().filter(|n| n.kind() != K::CaseArmSeparator);
    let (first, None, _) = case_arm(&arms.next()?).ok()? else {
        return None;
    };
    let last = arms.next()?;
    let (pattern, None, _) = case_arm(&last).ok()? else {
        return None;
    };
    if arms.next().is_some() {
        return None;
    }
    let head = one(&first, K::IdentifierPattern).ok()?;
    if !matches!(Atom::read(types, &head).ok()?, Atom::Bit(_)) {
        return None;
    }
    let head = one(&pattern, K::IdentifierPattern).ok()?;
    let Atom::Bind(binding) = Atom::read(types, &head).ok()? else {
        return None;
    };
    (!binding.is_empty()).then_some((last, binding))
}

// A guarded arm can match at runtime but cannot contribute to coverage.
pub(super) fn plain_boolean_pattern(pat: &Node) -> Option<bool> {
    match identifier(&one(pat, K::IdentifierPattern).ok()?)
        .ok()?
        .as_str()
    {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    }
}

pub(super) fn guarded_boolean_fallback(
    patterns: impl IntoIterator<Item = (Option<bool>, bool)>,
) -> bool {
    let mut patterns = patterns.into_iter().peekable();
    let mut guarded = false;
    let mut seen = [false; 2];
    while let Some((bit, has_guard)) = patterns.next() {
        let Some(bit) = bit else { return false };
        if patterns.peek().is_none() {
            return guarded && !has_guard && seen[usize::from(!bit)] && !seen[usize::from(bit)];
        }
        guarded |= has_guard;
        if !has_guard {
            seen[usize::from(bit)] = true;
        }
    }
    false
}

pub(super) fn boolean_arms(block: &Node) -> Option<[Node; 2]> {
    let arms = boolean_arm_bodies(block)?;
    arms.iter()
        .all(|body| body.kind() == K::OperatorChain)
        .then_some(arms)
}

// Recognize the patterns independently of how a body is written. The
// expression fast path above keeps its existing lowering contract.
pub(super) fn boolean_arm_bodies(block: &Node) -> Option<[Node; 2]> {
    let mut bits = [None, None];
    for arm in block.children().filter(|n| n.kind() != K::CaseArmSeparator) {
        let (pat, None, body) = case_arm(&arm).ok()? else {
            return None;
        };
        if !matches!(body.kind(), K::OperatorChain | K::IndentedStatementBlock) {
            return None;
        }
        let bit = match identifier(&one(&pat, K::IdentifierPattern).ok()?)
            .ok()?
            .as_str()
        {
            "true" => 1,
            "false" => 0,
            // After one literal, a final wildcard matches only the
            // other Boolean value. A leading wildcard must keep its
            // usual first-match behavior in general case lowering.
            "_" => match [bits[0].is_some(), bits[1].is_some()] {
                [true, false] => 1,
                [false, true] => 0,
                _ => return None,
            },
            _ => return None,
        };
        if bits[bit].replace(body).is_some() {
            return None;
        }
    }
    let [no, yes] = bits;
    Some([no?, yes?])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_leaves_share_the_lazy_test_and_keep_the_surrounding_effects() {
        let lib = Prelude::standard().unwrap();
        let mut leaves = lib.compile_script(
            "my select_bit(b: bool, x: int, y: int) = if b: x else: y\n(select_bit true 3 9, select_bit false 4 8)".into()
        ).unwrap();
        assert!(
            !leaves
                .steps
                .iter()
                .any(|step| matches!(step, Step::Unless { .. } | Step::Jump(_)))
        );
        leaves.words = None;
        assert_eq!(leaves.run(&mut vec![], 32).unwrap(), ["(3, 8)"]);

        let mut effects = lib
            .compile_script(
                r#"my found(x: int) =
    say x
    x > 0
my run_choice(x: int) =
    if found x:
        say 10
        if x > 1: 2 else: 3
    else:
        say 20
        if x < 0: 4 else: 5
(run_choice 1, run_choice 0)"#
                    .into(),
            )
            .unwrap();
        assert!(
            effects
                .steps
                .iter()
                .any(|step| matches!(step, Step::Unless { .. }))
        );
        effects.words = None;
        let mut out = vec![];
        assert_eq!(effects.run(&mut out, 32).unwrap(), ["(3, 5)"]);
        assert_eq!(out, b"1\n10\n0\n20\n");
    }

    #[test]
    fn repeated_conditionals_keep_their_own_root_and_revisit_the_arm() {
        let lib = Prelude::standard().unwrap();
        let mut driver = lib.driver().unwrap();
        driver.depth = 1;
        let original = lib.surface("if true { 3 } else { 5 }".into()).unwrap().root;
        let conditional = original
            .descendants()
            .find(|n| n.kind() == K::IfExpression)
            .unwrap();
        // Deliberately share a green subtree at the same offset in two roots.
        let wrap = || {
            Node::new_root(rowan::GreenNode::new(
                K::Root.into(),
                [conditional.green().into_owned().into()],
            ))
        };
        let left = wrap();
        let right = wrap();
        assert_ne!(left, right);
        assert_eq!(left.first_child(), right.first_child());
        let mut visits = 0;
        for root in [&left, &left, &right, &left] {
            let n = root.first_child().unwrap();
            let (arms, fallback) = driver
                .conditional_arms(&n, |_, test, body| {
                    visits += 1;
                    assert_eq!(test.ancestors().last().as_ref(), Some(root));
                    assert_eq!(body.ancestors().last().as_ref(), Some(root));
                    Ok(visits)
                })
                .unwrap();
            assert!(arms.eq([visits]));
            assert_eq!(fallback.unwrap().ancestors().last().as_ref(), Some(root));
        }
        assert_eq!(visits, 4);
        assert_eq!(driver.single_arms.len(), 1);
    }
}
