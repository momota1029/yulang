//! §3c.3. Labels known at specialization are values with an identity.
//! Scope exit invalidates the operation, never the label value itself.
use super::*;
use crate::effect::Mark;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Label {
    Return { mark: Mark, id: usize },
    Loop(Loop),
    // Private to a for closure until its argument has been bound.
    Iteration(usize),
    Retry(usize),
}

// A single irrefutable Unit arm stays in its caller so that a restart
// retains captures. An identifier binds only after ordinary name resolution.
pub(super) struct UnitArm {
    pub label: String,
    pub binding: Option<String>,
    pub body: Node,
}

pub(super) fn unit_arm(
    case: &super::super::branch::decision::Case,
    types: &super::super::declarations::Scope,
    exports: &super::super::declarations::Scope,
) -> Option<UnitArm> {
    use super::super::branch::decision::pattern::Atom;
    let label = name(case.label.as_ref()?)?;
    let unit = one(&case.subject, K::ParenthesizedExpression).ok()?;
    super::super::acts::empty_call(&unit).ok()?;
    let arm = one(&case.block, K::CaseArm).ok()?;
    let pat = arm.first_child()?;
    let body = pat.next_sibling()?;
    if body.next_sibling().is_some() {
        return None;
    }
    let binding = if let Ok(head) = one(&pat, K::IdentifierPattern) {
        if identifier(&head).ok()?.as_str() == "_" {
            None
        } else {
            plain_identifier(&head)?;
            match (Atom::read(types, &head), Atom::read(exports, &head)) {
                (Ok(Atom::Bind(source)), Ok(Atom::Bind(runtime))) if source == runtime => {
                    Some(source)
                }
                _ => return None,
            }
        }
    } else {
        super::super::acts::empty_call(&one(&pat, K::ParenthesizedPattern).ok()?).ok()?;
        None
    };
    Some(UnitArm {
        label,
        binding,
        body,
    })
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

/// The delimiter supplies only the leading label. A second arrow remains
/// a value built in that lexical scope, not part of the handled computation.
pub(super) enum Receiver {
    Body(Node),
    Curried(Node),
}

impl Receiver {
    pub(super) fn site(&self) -> &Node {
        match self {
            Self::Body(n) | Self::Curried(n) => n,
        }
    }
}

pub(super) fn receiver(rest: &[Node]) -> Check<(Option<String>, Receiver, usize)> {
    let first = single(&rest[0])?;
    if let [_, tail, ..] = rest
        && tail.kind() == K::ColonApplicationTail
        && let Ok(id) = one(&first, K::IdentifierExpression)
        && let Some(l) = name(&id)
    {
        return Ok((Some(l), Receiver::Body(single(tail)?), 2));
    }
    if let Ok(lambda) = one(&first, K::LambdaExpression) {
        let mut params = lambda::parameters(&lambda);
        if let Some(lambda::Parameter::Pattern(pat)) = params.next()
            && let Some(pat) = bindings::parameter_pattern(pat)
            && let Ok(id) = one(&pat, K::IdentifierPattern)
            && let Some(label) = name(&id)
        {
            let body = if params.next().is_some() {
                lambda::validate_from(&lambda, 1)?;
                Receiver::Curried(lambda)
            } else {
                Receiver::Body(lambda.last_child().ok_or_else(|| unsupported(&lambda))?)
            };
            return Ok((Some(label), body, 1));
        }
    }
    Ok((None, Receiver::Body(first), 1))
}

impl Driver<'_> {
    /// §3c.4. The act of an exit has no name in a row.
    pub(super) fn undeclared(&self, op: &rows::Operation) -> Cause {
        let exit = |m: &Mark| (m.parent, m.op) == (op.parent, op.op);
        let exits = &self.lib.escapes.operations;
        Cause::UndeclaredEffect(match exits.iter().find(|(_, m)| exit(m)) {
            Some((name, _)) => name.clone(),
            None => op.name.to_string(),
        })
    }

    pub(super) fn return_to(
        &mut self,
        id: usize,
        mark: &Mark,
        v: Data,
        site: &Node,
    ) -> Check<Data> {
        if self.labels[id].closed {
            return Err(self.lib.escapes.unhandled(mark, site));
        }
        self.leave(Some(id), v, site)
    }

    pub(super) fn transfer(&mut self, targets: Loop, op: &str, site: &Node) -> Check<Data> {
        if self.labels[targets.stop].closed {
            return Err(error(site, Cause::UnhandledLabel(op.into())));
        }
        self.note_loop_transfer(targets.restart);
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
