//! A self call in result position can reuse the current specialization.
//! Keep the identity of the resolved definition and the active delimiters.
//! ScriptTail.parallel requires staging before rebinding any parameter.
use super::*;
use crate::effect::nominal::syntax::script::bindings::Definition;

pub(super) struct Loop {
    body: Node,
    entry: usize,
    depth: usize,
    active: Vec<usize>,
    initial: Env,
    params: Vec<(String, usize)>,
    transferable: bool,
}

impl Driver<'_> {
    pub(in super::super) fn function_body(
        &mut self,
        f: &Definition,
        local: &mut Env,
        site: &Node,
    ) -> Check<Data> {
        if !f.self_reference {
            return self.call_body(local, &f.body);
        }
        if let Some(frame) = self
            .effects
            .tails
            .iter()
            .rev()
            .find(|frame| frame.body == f.body)
        {
            if !frame.transferable
                || self.depth != frame.depth + 1
                || frame.initial.names.len() != local.names.len()
                || frame.initial.names.iter().any(|(key, x)| {
                    matches!(x,Data::Tuple(t) if t.is_empty())
                        && !matches!(local.get(key),Some(Data::Tuple(t)) if t.is_empty())
                })
                || !result_position(site, &f.body)
                || frame.active != self.effects.active
                || frame.initial.exits != local.exits
                || frame.initial.loop_label != local.loop_label
                || frame.initial.condition != local.condition
                || !self
                    .effects
                    .same_visibility(&frame.initial.visible, &local.visible)
            {
                return Err(unsupported(site));
            }
            let entry = frame.entry;
            let params = frame.params.clone();
            let mut moves = Vec::with_capacity(params.len());
            for (name, to) in params {
                let value = local.get(&name).ok_or_else(|| unsupported(site))?.clone();
                let (_, e) = value.scalar(site)?;
                let from = self.cells.len();
                self.push(e, Event::Private);
                self.weak.ties.push((to, from));
                moves.push(Step::Set { to, from });
            }
            self.steps.extend(moves);
            self.steps.push(Step::Jump(entry));
            return Ok(Data::Never(None));
        }

        let mut names: Vec<_> = local.names.keys().cloned().collect();
        names.sort_unstable();
        let mut params = Vec::new();
        let mut transferable = true;
        for name in names {
            let value = local.names.get_mut(&name).unwrap();
            match value {
                Data::Scalar(_, e) | Data::Inferred(e) => {
                    let slot = self.cells.len();
                    *value = self.inferred(e.clone());
                    params.push((name, slot));
                }
                Data::Tuple(t) if t.is_empty() => (),
                _ => transferable = false,
            }
        }
        self.effects.tails.push(Loop {
            body: f.body.clone(),
            entry: self.steps.len(),
            depth: self.depth,
            active: self.effects.active.clone(),
            initial: local.clone(),
            transferable,
            params,
        });
        let result = self.call_body(local, &f.body);
        self.effects.tails.pop();
        result
    }
}

impl Effects {
    pub(super) fn same_visibility(&self, a: &Visibility, b: &Visibility) -> bool {
        self.active.iter().all(|&id| {
            self.catalog.ops.iter().all(|op| {
                let parent = op.mark.parent;
                a.admits(id, parent) == b.admits(id, parent)
            })
        })
    }
}

// Only the final complete application, never an infix operand or a guard.
// Direct conditional arms and unlabelled symbol cases inherit tail position.
pub(super) fn result_position(site: &Node, body: &Node) -> bool {
    let Some(mut n) = site.parent() else {
        return false;
    };
    if n.kind() != K::OperatorChain
        || n.last_child().as_ref() != Some(site)
        || n.first_child()
            .is_none_or(|id| id.kind() != K::IdentifierExpression)
        || !n
            .children()
            .skip(1)
            .all(|c| matches!(c.kind(), K::MlArgument | K::CallTail))
    {
        return false;
    }
    while &n != body {
        let Some(parent) = n.parent() else {
            return false;
        };
        match parent.kind() {
            K::OperatorChain if parent.children().count() == 1 => (),
            K::Statement | K::IndentedStatementBlock | K::IfArm | K::ElseArm | K::CaseArm
                if parent.last_child().as_ref() == Some(&n) => {}
            K::IfExpression if matches!(n.kind(), K::IfArm | K::ElseArm) => (),
            K::CaseBlock if n.kind() == K::CaseArm => (),
            K::CaseExpression if n.kind() == K::CaseBlock => (),
            _ => return false,
        }
        n = parent;
    }
    true
}
