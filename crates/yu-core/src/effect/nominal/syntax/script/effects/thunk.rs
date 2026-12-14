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
        scope: apply::CallScope<'_>,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let env = scope.body;
        let root = self.effects.origin(from);
        if self.effects.returns.contains(root) {
            return self.invoke_targets(
                from,
                env,
                &Data::Closure(from),
                site,
                Invocation::Ready(Rc::new(scope.argument.clone()), arg),
            );
        }
        if let Some(index) = self
            .effects
            .tails
            .iter()
            .rposition(|f| f.table.as_ref().is_some_and(|t| t.root == root))
        {
            return self.loop_thunk(index, from, scope, arg, site);
        }
        if !self.effects.families.contains(&root) {
            if let Some(family) = self.effects.fresh.get(&root) {
                // Compare recursive calls after their common parameter
                // boundary. Each alternative still restores its own origin.
                let mut body = Env::default();
                body.inherit(env);
                body.visible = Visibility::default();
                body.visible.expose(&env.visible, &family.grant);
                return self.call_returned(
                    from,
                    apply::CallScope {
                        body: &body,
                        ..scope
                    },
                    arg,
                    site,
                );
            }
            if self.effects.returns.linked(root) {
                return self.call_returned(from, scope, arg, site);
            }
            return self.dispatch(from, site, |d, v| d.supply_in(scope, v, arg.clone(), site));
        }
        if !matches!(&arg, Data::Tuple(v) if v.is_empty()) {
            return Err(unsupported(site));
        }
        if let Some(call) = self.effects.calling.iter().rev().find(|c| c.root == root) {
            let visible = call.active == self.effects.active
                && self.effects.same_visibility(&call.visible, &env.visible);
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
            d.supply_in(scope, v, arg.clone(), site)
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
    tail::result_position(site, body) && site.parent().is_some_and(|p| p.children().count() == 2)
}
