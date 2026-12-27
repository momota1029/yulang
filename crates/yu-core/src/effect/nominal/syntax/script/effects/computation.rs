//! §5.4–5.5c. An explicit computation argument retains its lexical
//! bindings. Only permitted handlers at the use site can be added.
use super::super::super::branch::condition::SavedGroup;
use super::*;
use state::Action;

#[derive(Clone)]
pub(in super::super) struct Computation {
    pub(super) env: Env,
    action: Action<Rc<SavedGroup>>,
    mask: Rc<Permission>,
    ty: Argument,
}

#[derive(Clone, PartialEq)]
enum Argument {
    Port(Option<Ty>),
    Group(Node),
}

impl Computation {
    pub(in super::super) fn record_kind(&self, d: &Driver<'_>) -> Option<bool> {
        if matches!(
            self.ty,
            Argument::Port(Some(Ty::Scalar(_) | Ty::Unit | Ty::List(_)))
        ) {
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
        left: SavedGroup,
        site: &Node,
        ann: &Node,
    ) -> Check<Data> {
        self.suspend(env, Action::Pipe(Rc::new(left), site.clone()), ann)
    }

    // Preserve open tuple components until the computation is actually
    // forced. Each force performs the same conversions as a strict input.
    fn argument_contract(&self, ann: &Node) -> Check<(Permission, Argument)> {
        let ty = one(ann, K::TypeExpression)?;
        if let Some(row) = rows::annotation(&ty)
            && self.types_at(&ty).top_annotation(&ty)
        {
            // The body sees top, but forcing still checks the written row.
            return Ok((self.effects.catalog.permission(&row)?, Argument::Port(None)));
        }
        if let Some(row) = rows::annotation(&ty)
            && let Some(group) = row.next_sibling()
            && group.kind() == K::ParenthesizedTypeGroup
            && group.first_child().is_some()
            && group.next_sibling().is_none()
            && tokens(&ty).next().is_none()
        {
            return Ok((
                self.effects.catalog.permission(&row)?,
                Argument::Group(group),
            ));
        }
        let (permission, ty) = self.effects.catalog.handler_signature(ann, &self.types)?;
        Ok((permission, Argument::Port(ty)))
    }

    fn suspend(&self, env: &Env, action: Action<Rc<SavedGroup>>, ann: &Node) -> Check<Data> {
        let (mask, ty) = self.argument_contract(ann)?;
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
            let (_, ty) = self.argument_contract(ann)?;
            self.check_argument(arg, &ty, site)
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
            Action::Pipe(group, n) => (self.group(&mut local, group.as_ref(), n)?, n),
        };
        self.check_argument(value, &c.ty, site)
    }

    fn check_argument(&mut self, value: Data, ty: &Argument, site: &Node) -> Check<Data> {
        match ty {
            Argument::Group(group) if !matches!(value, Data::Never(_)) => {
                self.expect_group(value, group, site, true)
            }
            Argument::Port(Some(t)) => Ok(self.typed_port(value, *t, site)?.data(Some(*t))),
            _ => Ok(value),
        }
    }
}

impl Action<Rc<SavedGroup>> {
    fn identifier(&self) -> Option<String> {
        let id = match self {
            Self::Argument(n) if n.kind() == K::IdentifierExpression => n.clone(),
            Self::Argument(n) => one(&strip(n).ok()?, K::IdentifierExpression).ok()?,
            Self::Pipe(g, _) => match g.as_ref() {
                SavedGroup::Operand(nodes)
                    if let [n] = nodes.as_ref()
                        && n.kind() == K::IdentifierExpression =>
                {
                    n.clone()
                }
                _ => return None,
            },
        };
        identifier(&id).ok()
    }
}
