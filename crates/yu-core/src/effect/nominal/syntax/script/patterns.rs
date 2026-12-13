//! Case arms that need the caller's lexical frame. A failing test
//! skips the guard, and a failing guard skips the entire body.
use super::*;

use super::super::branch::decision::pattern::{Atom, alternatives};
use std::collections::BTreeMap;

pub(super) struct Match {
    pub test: Data,
    pub bindings: BTreeMap<String, Data>,
    pub total: bool,
}

fn bit(b: bool) -> Data {
    Data::literal(Value::Bit(b))
}

impl Match {
    fn bind(&mut self, id: String, value: Data, site: &Node) -> Check<()> {
        if self.bindings.insert(id.clone(), value).is_some() {
            return Err(error(site, Cause::Duplicate(id)));
        }
        Ok(())
    }
}

impl Driver<'_> {
    pub(super) fn caller_case(
        &mut self,
        env: &Env,
        subject: Data,
        block: &Node,
        mut covered: bool,
    ) -> Check<Data> {
        let mut rows = Vec::new();
        for arm in block.children().filter(|n| n.kind() == K::CaseArm) {
            let mut parts = arm.children().peekable();
            let pat = parts
                .next()
                .filter(|n| n.kind() == K::Pattern)
                .ok_or_else(|| unsupported(&arm))?;
            let guard = parts.next_if(|n| n.kind() == K::CaseGuard);
            let body = parts.next().ok_or_else(|| unsupported(&arm))?;
            if parts.next().is_some() {
                return Err(unsupported(&arm));
            }
            let mut local = env.clone();
            let Match {
                mut test,
                bindings,
                total,
            } = self.match_pattern(env, &subject, &pat)?;
            for (id, value) in bindings {
                local.insert(id, value);
            }
            covered |= total && guard.is_none();
            if let Some(condition) = guard {
                let matched = self.unless(test, &pat)?;
                let gate = self.expr(&mut local, &single(&condition)?)?;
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
            return Err(error(block, Cause::NonExhaustiveCase));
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
        let mut pending = Vec::new();
        let mut choices = alternatives(pat)?.into_iter().peekable();
        let mut result = loop {
            let (head, aliases) = choices.next().ok_or_else(|| unsupported(pat))?;
            let mut found = self.match_head(env, subject, &head)?;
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
            pending.push((test, skip, found.bindings, found.total));
        };
        for (test, skip, bindings, total) in pending.into_iter().rev() {
            self.patch(skip);
            if !bindings.keys().eq(result.bindings.keys()) {
                return Err(error(pat, Cause::AlternativeBindings));
            }
            for ((_, left), right) in bindings.into_iter().zip(result.bindings.values_mut()) {
                *right = self.merge(test, left, right.clone(), pat)?;
            }
            result.test = self.merge(test, bit(true), result.test, pat)?;
            result.total |= total;
        }
        Ok(result)
    }

    fn match_head(&mut self, env: &Env, subject: &Data, head: &Node) -> Check<Match> {
        let mut result = Match {
            test: bit(true),
            bindings: BTreeMap::new(),
            total: true,
        };
        match head.kind() {
            K::ParenthesizedPattern | K::RecordPattern => {
                let mut tests = Vec::new();
                let mut add = |result: &mut Match, part: Match, child: &Node| -> Check<()> {
                    for (id, value) in part.bindings {
                        result.bind(id, value, child)?;
                    }
                    result.total &= part.total;
                    let test = part.test.require(Base::Bool, child)?;
                    if !matches!(test, Expr::Literal(Value::Bit(true))) {
                        let failed = Expr::Branch(
                            Box::new(test),
                            Box::new(Expr::Literal(Value::Bit(false))),
                            Box::new(Expr::Literal(Value::Bit(true))),
                        );
                        tests.push((failed, Expr::Literal(Value::Bit(false))));
                    }
                    Ok(())
                };
                match (head.kind(), subject) {
                    (K::ParenthesizedPattern, Data::Tuple(items)) => {
                        if items.len() != head.children().count() {
                            return Err(error(head, Cause::Arity));
                        }
                        for (child, item) in head.children().zip(items.iter()) {
                            add(&mut result, self.match_pattern(env, item, &child)?, &child)?;
                        }
                    }
                    (K::RecordPattern, Data::Record(None, fields)) => {
                        for field in head.children() {
                            if field.kind() == K::RecordPatternSpreadItem {
                                let child = one(&field, K::Pattern)?;
                                add(
                                    &mut result,
                                    self.match_pattern(env, subject, &child)?,
                                    &child,
                                )?;
                                continue;
                            }
                            if field.kind() != K::RecordPatternField {
                                return Err(unsupported(&field));
                            }
                            let name = identifier(&field)?;
                            let item = fields.get(&name).ok_or_else(|| mismatch(&field))?;
                            if field.first_child().is_some() {
                                let child = one(&field, K::Pattern)?;
                                add(&mut result, self.match_pattern(env, item, &child)?, &child)?;
                            } else if name != "_" {
                                result.bind(name, item.clone(), &field)?;
                            }
                        }
                    }
                    _ => return Err(mismatch(head)),
                }
                // Keep the decision flat even for wide products.
                if !tests.is_empty() {
                    result.test = Data::Scalar(
                        Base::Bool,
                        Expr::Select(tests, Box::new(Expr::Literal(Value::Bit(true)))),
                    );
                }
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
