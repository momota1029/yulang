//! §3c.3. Labels known at specialization are values with an identity.
//! Scope exit invalidates the operation, never the label value itself.
use super::*;
use crate::effect::Mark;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Label {
    Return { mark: Mark, id: usize },
    Loop(Loop),
    Retry(usize),
}

// §3c.5. A labelled case with constant unit input and a single wildcard
// arm has no arguments to move on a tail call. Keep the arm in the caller
// so external effects and lexical captures survive a restart.
pub(super) fn unit_arm(case: &super::super::branch::decision::Case) -> Option<(String, Node)> {
    let name = name(case.label.as_ref()?)?;
    let unit = one(&case.subject, K::ParenthesizedExpression).ok()?;
    if unit.first_child().is_some() {
        return None;
    }
    let arm = one(&case.block, K::CaseArm).ok()?;
    let pat = arm.first_child()?;
    let body = pat.next_sibling()?;
    (body.next_sibling().is_none()
        && identifier(&one(&pat, K::IdentifierPattern).ok()?).ok()? == "_")
        .then_some((name, body))
}

pub(super) fn retry(chain: &Node, nodes: &[Node]) -> Option<String> {
    let [id, field, arg] = nodes else { return None };
    if field.kind() != K::FieldTail || id.kind() != K::IdentifierExpression {
        return None;
    }
    let label = name(id)?;
    if identifier(field).ok()? != "again" {
        return None;
    }
    match arg.kind() {
        K::MlArgument
            if one(&single(arg).ok()?, K::ParenthesizedExpression)
                .ok()?
                .first_child()
                .is_none() => {}
        K::CallTail if arg.first_child().is_none() => (),
        _ => return None,
    }
    let mut tail = chain.clone();
    while let Some(parent) = tail.parent() {
        match parent.kind() {
            K::CatchArm | K::CaseArm if parent.last_child().as_ref() == Some(&tail) => (),
            K::CatchBlock | K::CatchExpression | K::CaseBlock => (),
            K::OperatorChain if parent.children().count() == 1 => (),
            K::CaseExpression => {
                return (name(&parent.first_child()?)? == label).then_some(label);
            }
            _ => break,
        }
        tail = parent;
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Loop {
    pub stop: usize,
    pub advance: usize,
    pub restart: usize,
}

pub(super) use super::super::label_name as name;

pub(super) fn receiver(rest: &[Node]) -> Check<(Option<String>, Node, usize)> {
    let first = single(&rest[0])?;
    if let [_, tail, ..] = rest
        && tail.kind() == K::ColonApplicationTail
        && let Ok(id) = one(&first, K::IdentifierExpression)
        && let Some(l) = name(&id)
    {
        return Ok((Some(l), single(tail)?, 2));
    }
    if let Ok(lambda) = one(&first, K::LambdaExpression)
        && let Some(pat) = lambda.first_child().filter(|n| n.kind() == K::Pattern)
    {
        let pat = if let Ok(group) = one(&pat, K::ParenthesizedPattern) {
            one(&group, K::Pattern)?
        } else {
            pat
        };
        if let Some(id) = name(&one(&pat, K::IdentifierPattern)?) {
            let body = lambda
                .last_child()
                .filter(|n| n.kind() != K::Pattern)
                .ok_or_else(|| unsupported(&lambda))?;
            return Ok((Some(id), body, 1));
        }
    }
    Ok((None, first, 1))
}

impl Driver<'_> {
    pub(super) fn return_to(
        &mut self,
        id: usize,
        mark: &Mark,
        v: Data,
        site: &Node,
    ) -> Check<Data> {
        if self.labels[id].closed {
            return Err(error(site, Cause::Unhandled(mark.clone())));
        }
        self.leave(Some(id), v, site)
    }

    pub(super) fn transfer(&mut self, targets: Loop, op: &str, site: &Node) -> Check<Data> {
        if self.labels[targets.stop].closed {
            return Err(error(site, Cause::UnhandledLabel(op.into())));
        }
        match op {
            "last" => self.leave(Some(targets.stop), Data::unit(), site),
            "next" => self.leave(Some(targets.advance), Data::unit(), site),
            "redo" => {
                self.steps.push(Step::Jump(targets.restart));
                Ok(Data::Never(None))
            }
            _ => Err(error(site, Cause::Unknown(op.into()))),
        }
    }
}
