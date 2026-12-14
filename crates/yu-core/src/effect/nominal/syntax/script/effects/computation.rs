//! §5.4–5.5c. An explicit computation argument retains its lexical
//! bindings. Only permitted handlers at the use site can be added.
use super::super::super::branch::condition::{Group, SavedGroup};
use super::*;
use state::Action;

#[derive(Clone)]
pub(in super::super) struct Computation {
    pub(super) env: Env,
    action: Action<Rc<SavedGroup>>,
    mask: Rc<Permission>,
    ty: Option<Ty>,
}

impl Computation {
    pub(in super::super) fn record_kind(&self, d: &Driver<'_>) -> Option<bool> {
        if matches!(self.ty, Some(Ty::Scalar(_) | Ty::Unit | Ty::List(_))) {
            return Some(false);
        }
        match &self.action {
            Action::Argument(n) => d.record_argument(&self.env, n),
            Action::Pipe(group, _) => d.record_group(&self.env, group.view()),
        }
    }
}

impl Driver<'_> {
    pub(in super::super) fn defer_argument(
        &self,
        env: &Env,
        node: Node,
        ann: &Node,
    ) -> Check<Data> {
        self.suspend(env, Action::Argument(node), ann)
    }

    pub(in super::super) fn defer_pipe(
        &self,
        env: &Env,
        left: Group<'_>,
        site: &Node,
        ann: &Node,
    ) -> Check<Data> {
        self.suspend(env, Action::Pipe(Rc::new(left.save()), site.clone()), ann)
    }

    fn suspend(&self, env: &Env, action: Action<Rc<SavedGroup>>, ann: &Node) -> Check<Data> {
        let (mask, ty) = self.effects.catalog.handler_signature(ann, &self.types)?;
        // Forwarding the same variable under an identical contract in
        // the same scope is idempotent (ScriptPermission.meet_allows).
        // Keep its identity for recursive calls, without forcing it.
        if let Some(id) = action.identifier()
            && let Some(Data::Computation(c)) = env.get(&id)
            && *c.mask == mask
            && c.ty == ty
            && self.effects.same_visibility(&c.env.visible, &env.visible)
        {
            return Ok(Data::Computation(c.clone()));
        }
        Ok(Data::Computation(Rc::new(Computation {
            env: env.clone(),
            action,
            mask: Rc::new(mask),
            ty,
        })))
    }

    pub(super) fn bind_computation(&mut self, ann: &Node, arg: Data, site: &Node) -> Check<Data> {
        if matches!(arg, Data::Computation(_)) {
            Ok(arg)
        } else {
            let (_, ty) = self.effects.catalog.handler_signature(ann, &self.types)?;
            self.check_argument(arg, ty, site)
        }
    }

    pub(in super::super) fn force_argument(&mut self, env: &Env, value: Data) -> Check<Data> {
        let Data::Computation(c) = value else {
            return Ok(value);
        };
        let mut local = c.env.clone();
        local.visible.expose(&env.visible, &c.mask);
        let (value, site) = match &c.action {
            Action::Argument(n) => (self.argument_value(&mut local, n.clone())?, n),
            Action::Pipe(group, n) => (self.group(&mut local, group.view(), n)?, n),
        };
        self.check_argument(value, c.ty, site)
    }

    fn check_argument(&mut self, value: Data, ty: Option<Ty>, site: &Node) -> Check<Data> {
        match ty {
            Some(t) => Ok(self.typed_port(value, t, site)?.data(Some(t))),
            None => Ok(value),
        }
    }
}

impl Action<Rc<SavedGroup>> {
    fn identifier(&self) -> Option<String> {
        let id = match self {
            Self::Argument(n) if n.kind() == K::IdentifierExpression => n.clone(),
            Self::Argument(n) => one(&strip(n).ok()?, K::IdentifierExpression).ok()?,
            Self::Pipe(g, _) => match g.view() {
                Group::Operand([n]) if n.kind() == K::IdentifierExpression => n.clone(),
                _ => return None,
            },
        };
        identifier(&id).ok()
    }
}
