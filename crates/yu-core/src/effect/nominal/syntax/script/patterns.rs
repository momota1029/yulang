//! Case arms that need the caller's lexical frame. A failing test
//! skips the guard, and a failing guard skips the entire body.
use super::*;

use super::super::branch::decision::pattern::{Atom, Pattern, alternatives};
use std::collections::BTreeMap;
mod coverage;
pub(super) use coverage::Candidates;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Missing {
    // An open path is mandatory exactly when every arm reads it
    // without a default. Explicit declarations take precedence.
    Inferred,
    Possible,
    Certain,
}

pub(super) type Optional = Vec<(u32, Missing)>;

pub(super) struct Match {
    pub test: Data,
    pub bindings: BTreeMap<String, Data>,
    pub total: bool,
    pub optional: Optional,
    // A missing key has no value to bind on this producer. A literal
    // test that happens to be false still participates in coverage.
    missing: bool,
}

fn bit(b: bool) -> Data {
    Data::literal(Value::Bit(b))
}

impl Match {
    pub(super) fn impossible(&self) -> bool {
        self.missing
    }

    fn bind(&mut self, id: String, value: Data, site: &Node) -> Check<()> {
        if self.bindings.insert(id.clone(), value).is_some() {
            return Err(error(site, Cause::Duplicate(id)));
        }
        Ok(())
    }
}

impl Driver<'_> {
    // A constructor inside a product uses the same declaration identity
    // as a top-level nominal pattern, including imported short names.
    pub(super) fn nested_constructor(
        &self,
        pat: &Node,
    ) -> Check<Option<(crate::effect::nominal::Key, Option<Node>)>> {
        let mut parts = pat.children().peekable();
        let Some(head) = parts.next_if(|n| n.kind() == K::IdentifierPattern) else {
            return Ok(None);
        };
        let path = parts.next_if(|n| n.kind() == K::PatternPathTail);
        let payload =
            parts.next_if(|n| matches!(n.kind(), K::PatternMlApplicationTail | K::PatternCallTail));
        if parts.next().is_some() || (payload.is_none() && path.is_none()) {
            return Ok(None);
        }
        let types = self.types_at(&head);
        let Some(key) = types.resolve(&head, path.as_ref())? else {
            return Err(error(&head, Cause::Unknown(identifier(&head)?)));
        };
        if types.unary(key) != payload.is_some() {
            return Err(error(pat, Cause::Arity));
        }
        Ok(Some((
            key,
            payload.map(|p| one(&p, K::Pattern)).transpose()?,
        )))
    }

    pub(super) fn caller_case(
        &mut self,
        env: &Env,
        subject: Data,
        block: &Node,
        mut covered: bool,
    ) -> Check<Data> {
        // Unpack a dynamic tuple field only when its tag is inspected.
        // Keep the existing variant origin and the arm's lexical frame.
        if let Data::Tuple(xs) = &subject {
            for arm in block.children().filter(|n| n.kind() == K::CaseArm) {
                let Some(tuple) = arm
                    .first_child()
                    .and_then(|p| p.first_child())
                    .filter(|p| p.kind() == K::ParenthesizedPattern)
                else {
                    continue;
                };
                for (i, (item, part)) in xs.iter().zip(tuple.children()).enumerate() {
                    if let Data::Variant(slot, origin) = item
                        && self.nested_constructor(&part)?.is_some()
                    {
                        return self.dispatch_variant(*slot, origin.clone(), &part, |d, v| {
                            let mut fields = xs.to_vec();
                            fields[i] = v;
                            d.caller_case(env, Data::Tuple(fields.into()), block, covered)
                        });
                    }
                }
            }
        }
        let mut rows = Vec::new();
        let mut candidates = Candidates::default();
        for arm in block.children().filter(|n| n.kind() == K::CaseArm) {
            let (pat, guard, body) = control::case_arm(&arm)?;
            let mut local = env.clone();
            let found = self.match_pattern(env, &subject, &pat)?;
            if found.impossible() {
                continue;
            }
            if !covered && (!found.total || guard.is_some()) {
                candidates.add(&pat, found.optional, guard.is_some());
            }
            let Match {
                mut test,
                bindings,
                total,
                ..
            } = found;
            for (id, value) in bindings {
                local.insert(id, value);
            }
            covered |= total && guard.is_none();
            if let Some(condition) = guard {
                let matched = self.unless(test, &pat)?;
                let gate = self.condition_expr(&mut local, &condition)?;
                self.patch(matched);
                test = self.merge(matched, gate, Data::literal(Value::Bit(false)), &condition)?;
            }
            let branch = self.unless(test, &pat)?;
            let value = self.expr(&mut local, &body)?;
            let skip = self.steps.len();
            self.steps.push(Step::Jump(usize::MAX));
            self.patch(branch);
            rows.push((branch, skip, value));
        }
        if !covered {
            if !matches!(subject, Data::Record(..) | Data::Tuple(_)) {
                return Err(error(block, Cause::NonExhaustiveCase));
            }
            candidates.check(self, block)?;
        }
        let mut result = Data::Never(None);
        for (test, skip, value) in rows.into_iter().rev() {
            self.patch(skip);
            result = self.merge(test, value, result, block)?;
        }
        Ok(result)
    }

    // Fresh.PatternChoice.commits. The success edge skips all remaining
    // tests. Only the chosen path can supply the values read by the guard.
    pub(super) fn match_pattern(&mut self, env: &Env, subject: &Data, pat: &Node) -> Check<Match> {
        if let Ok(group) = one(pat, K::ParenthesizedPattern)
            && !product::comma(&group)
            && let Ok(inner) = one(&group, K::Pattern)
        {
            return self.match_pattern(env, subject, &inner);
        }
        if let Data::Range(r) = subject
            && self.nested_constructor(pat)?.is_some()
        {
            return self.match_pattern(env, &self.range_value(r, pat)?, pat);
        }
        if let Data::Symbol(Tag::Enum(actual), value) = subject
            && let Some((key, pattern)) = self.nested_constructor(pat)?
        {
            if key.owner != actual.owner {
                return Err(error(pat, Cause::WrongEnum));
            }
            if key == *actual
                && let (Some(arg), Some(payload)) = (pattern, value)
            {
                return self.match_pattern(env, payload, &arg);
            }
            return Ok(Match {
                test: bit(key == *actual),
                bindings: BTreeMap::new(),
                total: key == *actual,
                optional: vec![],
                missing: key != *actual,
            });
        }
        let mut pending = Vec::new();
        let mut choices = alternatives(pat)?.into_iter().peekable();
        let mut result = loop {
            let (head, aliases) = choices.next().ok_or_else(|| unsupported(pat))?;
            let mut found = self.match_head(env, subject, &head)?;
            if found.impossible() && choices.peek().is_some() {
                continue;
            }
            for name in aliases {
                found.bind(name, subject.clone(), &head)?;
            }
            if choices.peek().is_none() {
                break found;
            }
            let test = self.unless(found.test, &head)?;
            let skip = self.steps.len();
            self.steps.push(Step::Jump(usize::MAX));
            self.patch(test);
            pending.push((test, skip, found.bindings, found.total, found.optional));
        };
        let disjunction = !pending.is_empty();
        for (test, skip, bindings, total, optional) in pending.into_iter().rev() {
            self.patch(skip);
            if result.impossible() {
                let Step::Unless { test: slot, .. } = self.steps[test] else {
                    unreachable!()
                };
                result = Match {
                    test: Data::Scalar(Base::Bool, Expr::Read(slot + 1)),
                    bindings,
                    total,
                    optional,
                    missing: false,
                };
                continue;
            }
            if !bindings.keys().eq(result.bindings.keys()) {
                return Err(error(pat, Cause::AlternativeBindings));
            }
            for ((_, left), right) in bindings.into_iter().zip(result.bindings.values_mut()) {
                *right = self.merge(test, left, right.clone(), pat)?;
            }
            result.test = self.merge(test, bit(true), result.test, pat)?;
            result.total |= total;
            result.optional.extend(optional);
        }
        // Keep the tests for binding and control flow. Coverage of
        // this single arm also controls forwarding at the handler.
        if disjunction
            && !result.total
            && !result.impossible()
            && let Ok(p) = Pattern::read(&self.lib.exports, pat)
        {
            result.total = p.covers_alternatives(pat);
        }
        Ok(result)
    }

    // ScriptFieldMatch.run. Each failed test skips the remaining
    // fields, including any effectful defaults. Read the saved tests
    // in the same order, so uninitialized later slots are never forced.
    fn match_product(&mut self, env: &Env, subject: &Data, head: &Node) -> Check<Match> {
        let mut result = Match {
            test: bit(true),
            bindings: BTreeMap::new(),
            total: true,
            optional: Vec::new(),
            missing: false,
        };
        let mut local = env.clone();
        let mut gates = Vec::new();
        let tuple = match (head.kind(), subject) {
            (K::ParenthesizedPattern, Data::Tuple(xs)) => {
                if xs.len() != head.children().count() {
                    return Err(error(head, Cause::Arity));
                }
                Some(xs)
            }
            (K::RecordPattern, Data::Record(None, _)) => None,
            _ => return Err(mismatch(head)),
        };
        for (i, field) in head.children().enumerate() {
            let part = if let Some(xs) = tuple {
                self.match_pattern(&local, &xs[i], &field)?
            } else if field.kind() == K::RecordPatternSpreadItem {
                self.match_pattern(&local, subject, &one(&field, K::Pattern)?)?
            } else {
                if field.kind() != K::RecordPatternField {
                    return Err(unsupported(&field));
                }
                let Data::Record(_, fields) = subject else {
                    unreachable!()
                };
                let name = identifier(&field)?;
                let mut parts = field.children().peekable();
                let child = parts.next_if(|n| n.kind() == K::Pattern);
                let rhs = parts.next_if(|n| n.kind() == K::OperatorChain);
                if parts.next().is_some() {
                    return Err(unsupported(&field));
                }
                let source = fields.get(&name);
                let Some(item) = self.field_or(&mut local, source, rhs.as_ref(), &field)? else {
                    result.test = bit(false);
                    result.missing = true;
                    result.total = false;
                    break;
                };
                let site = field.text_range().start().into();
                match source {
                    None => result.optional.push((site, Missing::Certain)),
                    Some(Data::Optional(_)) => result.optional.push((site, Missing::Possible)),
                    _ => {}
                }
                let item = if let Data::Optional(pair) = item {
                    result.total = false;
                    gates.push(self.unless(pair.0.clone(), &field)?);
                    pair.1.clone()
                } else {
                    item
                };
                if let Some(child) = child {
                    self.match_pattern(&local, &item, &child)?
                } else {
                    if name != "_" {
                        local.insert(name.clone(), item.clone());
                        result.bind(name, item, &field)?;
                    }
                    continue;
                }
            };
            if part.impossible() {
                result.test = bit(false);
                result.missing = true;
                result.total = false;
                break;
            }
            for (id, value) in part.bindings {
                local.insert(id.clone(), value.clone());
                result.bind(id, value, &field)?;
            }
            result.total &= part.total;
            result.optional.extend(part.optional);
            if !matches!(part.test, Data::Scalar(_, Expr::Literal(Value::Bit(true)))) {
                gates.push(self.unless(part.test, &field)?);
            }
        }
        let mut tests = Vec::with_capacity(gates.len());
        for gate in gates {
            self.patch(gate);
            let Step::Unless { test, .. } = self.steps[gate] else {
                unreachable!()
            };
            let fail = Expr::Branch(
                Box::new(Expr::Read(test + 1)),
                Box::new(Expr::Literal(Value::Bit(false))),
                Box::new(Expr::Literal(Value::Bit(true))),
            );
            tests.push((fail, Expr::Literal(Value::Bit(false))));
        }
        if !result.impossible() && !tests.is_empty() {
            result.test = Data::Scalar(
                Base::Bool,
                Expr::Select(tests, Box::new(Expr::Literal(Value::Bit(true)))),
            );
        }
        Ok(result)
    }

    fn match_head(&mut self, env: &Env, subject: &Data, head: &Node) -> Check<Match> {
        let mut result = Match {
            test: bit(true),
            bindings: BTreeMap::new(),
            total: true,
            optional: Vec::new(),
            missing: false,
        };
        match head.kind() {
            K::ParenthesizedPattern | K::RecordPattern => {
                return self.match_product(env, subject, head);
            }
            K::RuleLiteral | K::RuleExpression | K::StringLiteral => {
                let subject = self.scalar_input(subject.clone(), head);
                let input = self.slot(subject.require(Base::Str, head)?);
                let rule = self.rule(env, head)?;
                let (test, captures) = self.recognize(input, rule);
                result.test = test;
                result.total = false;
                result.bindings.extend(captures);
            }
            _ => match Atom::read(&self.lib.exports, head)? {
                Atom::Bind(id) => {
                    if !id.is_empty() {
                        result.bind(id, subject.clone(), head)?;
                    }
                }
                atom => {
                    let ty = if matches!(atom, Atom::Bit(_)) {
                        Base::Bool
                    } else {
                        Base::Int
                    };
                    let input = self.scalar_input(subject.clone(), head).require(ty, head)?;
                    result.test = Data::Scalar(Base::Bool, atom.test(|| input.clone()));
                    result.total = false;
                }
            },
        }
        Ok(result)
    }
}

pub(super) fn nested_arms(arms: &Node) -> bool {
    arms.children()
        .filter(|n| n.kind() == K::CaseArm)
        .filter_map(|n| n.first_child())
        .any(|pat| {
            pat.children().any(|p| {
                matches!(p.kind(), K::PatternMlApplicationTail | K::PatternCallTail)
                    && p.descendants().any(|n| n.kind() == K::PatternPathTail)
            })
        })
}
