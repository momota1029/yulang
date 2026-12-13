//! §3c.3. Labels known at specialization are values with an identity.
//! Scope exit invalidates the operation, never the label value itself.
use super::*;
use crate::effect::Mark;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Label {
    Return { mark: Mark, id: usize },
    Loop(Loop),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Loop {
    pub stop: usize,
    pub advance: usize,
    pub restart: usize,
}

pub(super) fn name(n: &Node) -> Option<String> {
    let mut ts = tokens(n);
    let t = ts.next()?;
    (ts.next().is_none() && t.text().starts_with('\'')).then(|| t.text().to_owned())
}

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
                Ok(Data::Never)
            }
            _ => Err(error(site, Cause::Unknown(op.into()))),
        }
    }
}
