//! Case arms that need the caller's lexical frame. A failing test
//! skips the guard, and a failing guard skips the entire body.
use super::*;

pub(super) fn text_pattern(block: &Node) -> bool {
    block
        .children()
        .filter(|n| n.kind() == K::CaseArm)
        .filter_map(|n| n.first_child()?.first_child())
        .any(|n| {
            matches!(
                n.kind(),
                K::RuleLiteral | K::RuleExpression | K::StringLiteral
            )
        })
}

impl Driver<'_> {
    pub(super) fn text_case(&mut self, env: &Env, subject: Data, block: &Node) -> Check<Data> {
        let input = self.slot(subject.require(Base::Str, block)?);
        let mut rows = Vec::new();
        let mut covered = false;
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
            let head = single(&pat)?;
            let mut test = if head.kind() == K::IdentifierPattern {
                self.bind(
                    &mut local,
                    &pat,
                    Data::Scalar(Base::Str, Expr::Read(input + 1)),
                    &pat,
                )?;
                covered |= guard.is_none();
                Data::literal(Value::Bit(true))
            } else {
                let rule = self.rule(env, &head)?;
                self.recognize(&mut local, input, rule)
            };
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
}
