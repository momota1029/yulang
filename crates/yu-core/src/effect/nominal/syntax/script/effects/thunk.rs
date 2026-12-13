//! A recursive result can contain a thunk whose environment refers to
//! a smaller thunk of the same family. Loop through one dispatch site.
//! No call frames are removed across a handler or a pending computation.
use super::*;

pub(super) struct Call {
    root: usize,
    slot: usize,
    entry: usize,
    body: Option<Node>,
    active: Vec<usize>,
    visible: Visibility,
    depth: usize,
}

impl Driver<'_> {
    pub(in super::super) fn call_closure(
        &mut self,
        from: usize,
        env: &Env,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let root = self.effects.origin(from);
        if !self.effects.families.contains(&root) {
            return self.dispatch(from, site, |d, v| d.supply(env, v, arg.clone(), site));
        }
        if !matches!(&arg, Data::Tuple(v) if v.is_empty()) {
            return Err(unsupported(site));
        }
        if let Some(call) = self.effects.calling.iter().rev().find(|c| c.root == root) {
            let visible = call.active == self.effects.active
                && call.active.iter().all(|&id| {
                    self.effects.catalog.ops.iter().all(|op| {
                        let parent = op.mark.parent;
                        call.visible.admits(id, parent) == env.visible.admits(id, parent)
                    })
                });
            if !visible
                || self.depth != call.depth + 1
                || !call.body.as_ref().is_some_and(|body| tail(site, body))
            {
                return Err(unsupported(site));
            }
            self.steps.push(Step::Set {
                to: call.slot,
                from,
            });
            self.steps.push(Step::Jump(call.entry));
            return Ok(Data::Never(None));
        }
        let slot = self.copy_closure(from, site)?;
        self.steps.push(Step::Set { to: slot, from });
        self.effects.calling.push(Call {
            root,
            slot,
            entry: self.steps.len(),
            body: None,
            active: self.effects.active.clone(),
            visible: env.visible.clone(),
            depth: self.depth,
        });
        let result = self.dispatch(slot, site, |d, v| {
            d.effects.calling.last_mut().unwrap().body = match &v {
                Data::Partial(p) => p.thunk(),
                _ => None,
            };
            d.supply(env, v, arg.clone(), site)
        });
        self.effects.calling.pop();
        result
    }
}

// Only a complete call or one branch of a tail conditional. In
// particular, an operand, guard or argument is not a tail position.
fn tail(site: &Node, body: &Node) -> bool {
    if site.kind() != K::CallTail || site.first_child().is_some() {
        return false;
    }
    let Some(mut n) = site.parent() else {
        return false;
    };
    if n.kind() != K::OperatorChain
        || n.children().count() != 2
        || n.first_child()
            .is_none_or(|id| id.kind() != K::IdentifierExpression)
    {
        return false;
    }
    while &n != body {
        let Some(parent) = n.parent() else {
            return false;
        };
        if !matches!(
            parent.kind(),
            K::Statement
                | K::IndentedStatementBlock
                | K::IfArm
                | K::ElseArm
                | K::IfExpression
                | K::OperatorChain
        ) || (parent.kind() == K::OperatorChain && parent.children().count() != 1)
            || (parent.kind() != K::IfExpression && parent.last_child().as_ref() != Some(&n))
        {
            return false;
        }
        n = parent;
    }
    true
}
