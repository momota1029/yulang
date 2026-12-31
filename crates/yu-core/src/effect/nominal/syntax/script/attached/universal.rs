//! §6.1–4. A sole, unconditional impl on a type variable chooses the
//! same defaults for every receiver. Treat them as open methods, keeping
//! their inherited constraints on the method rather than the impl head.
use super::*;

#[derive(Default)]
pub(in super::super) struct Implementations {
    ordinary: Vec<Node>,
    defaults: Defaults,
}

#[derive(Default)]
pub(in super::super) struct Defaults {
    heads: std::collections::BTreeMap<String, Node>,
    declarations: Vec<(String, Node, Node)>,
}

#[derive(Clone)]
pub(in super::super) struct FixedReceiver {
    pub owner: usize,
    pub role: Arc<Signature>,
}

impl Implementations {
    pub(in super::super) fn push(&mut self, item: Node) -> Check<()> {
        // Leave all nonempty impls, including conditional ones, on the
        // normal signature and evidence path.
        let mut parts = item.children();
        if let Some(head) = parts.next()
            && parts.next().is_none()
            && head.kind() == K::TypeExpression
            && let Ok((ty, None)) = roles::inputs(&head)
            && bare_variable(&ty).is_ok()
        {
            let name = identifier(&head)?;
            if self.defaults.heads.insert(name.clone(), head).is_some() {
                return Err(error(&item, Cause::Ambiguous(name)));
            }
        } else {
            self.ordinary.push(item);
        }
        Ok(())
    }

    pub(in super::super) fn split(self) -> (Vec<Node>, Defaults) {
        (self.ordinary, self.defaults)
    }
}

impl Defaults {
    pub(in super::super) fn take(&mut self, node: &Node) -> Check<bool> {
        if self.heads.is_empty() {
            return Ok(false);
        }
        let [head, block] = children(node, [K::TypeExpression, K::IndentedStatementBlock])?;
        let name = identifier(&head)?;
        if !self.heads.contains_key(&name) {
            return Ok(false);
        }
        self.declarations.push((name, head, block));
        Ok(true)
    }

    pub(in super::super) fn install(mut self, driver: &mut Driver<'_>) -> Check<()> {
        for (name, head, block) in self.declarations {
            if self.heads.remove(&name).is_none() || driver.attached.roles.contains_key(&name) {
                return Err(error(&head, Cause::Duplicate(name)));
            }
            let owner = parameter(&one(&head, K::TypeApplyArgument)?)?;
            let receiver = owner.trim_start_matches('\'');
            let mut statements = acts::statements(&block).peekable();
            let mut requirements = Vec::new();
            let mut outputs = HashSet::new();
            while let Some(clause) = statements.next_if(|n| n.kind() == K::WhereClause) {
                for (fixed, goal) in conditions::goals(&clause)? {
                    requirements.push(driver.attached.fixed_receiver(
                        &owner,
                        fixed,
                        &goal,
                        &mut outputs,
                    )?);
                }
            }
            for stmt in statements {
                let binding = one(&stmt, K::BindingStatement)?;
                let (pat, body) = acts::member_binding(&binding, &[K::OurKw, K::PubKw])?;
                let first = pat.first_child().ok_or_else(|| unsupported(&pat))?;
                if body.is_none() || identifier(&first)? != receiver {
                    return Err(unsupported(&pat));
                }
                driver.method_with_parents(&binding, "", None, &requirements)?;
            }
        }
        if let Some((name, head)) = self.heads.into_iter().next() {
            return Err(error(&head, Cause::Unknown(name)));
        }
        Ok(())
    }
}

impl Catalog {
    fn fixed_receiver(
        &self,
        owner: &str,
        receiver: Option<Node>,
        goal: &Node,
        outputs: &mut HashSet<String>,
    ) -> Check<FixedReceiver> {
        let name = identifier(goal)?;
        let role = &self
            .roles
            .get(&name)
            .ok_or_else(|| error(goal, Cause::Unknown(name.clone())))?
            .signature;
        let (inputs, named) = conditions::arguments(receiver, goal)?;
        let [fixed, key] = inputs.as_slice() else {
            return Err(error(goal, Cause::Arity));
        };
        if role.unary.is_some() || bare_variable(key)? != owner {
            return Err(mismatch(goal));
        }
        let id = self.nominal_key(fixed)?.ok_or_else(|| unsupported(fixed))?;
        // A fresh name for an output row is existential. There is no
        // equality between the parent's row and the row of this method.
        let mut seen = HashSet::new();
        for arg in named {
            let label = identifier(&arg)?;
            if !role.rows.contains(&label) {
                return Err(error(&arg, Cause::Unknown(label)));
            }
            if !seen.insert(label.clone()) {
                return Err(error(&arg, Cause::Duplicate(label)));
            }
            let var = bare_variable(&one(&arg, K::TypeExpression)?)?;
            if var == owner || !outputs.insert(var) {
                return Err(unsupported(&arg));
            }
        }
        Ok(FixedReceiver {
            owner: id,
            role: role.clone(),
        })
    }

    pub(in super::super) fn check_fixed_receiver(
        &self,
        parent: &FixedReceiver,
        key: &Data,
        site: &Node,
    ) -> Check<()> {
        let role = &parent.role;
        let missing = || error(site, Cause::Unknown(role.name.clone()));
        let (owner, layout) = self.layout_by_id(parent.owner).ok_or_else(missing)?;
        if matches!(key, Data::Manuscript(_))
            && self
                .manuscript_renderer(site)
                .is_some_and(|r| r.id == role.id)
        {
            // The document supplies the body. Only the format's block
            // projection is needed here, not a registered Render impl.
            let projection = role.projection.as_ref().ok_or_else(missing)?;
            return self.type_roles.lookup(projection, owner, site).map(|_| ());
        }
        let input = self.input_key(key, None, site).map_err(|_| missing())?;
        let rule = layout
            .dictionary(role.id, input)
            .map_err(|issue| match issue {
                Selection::Ambiguous => error(site, Cause::Ambiguous(role.name.clone())),
                _ => missing(),
            })?;
        if !rule.needs.is_empty() {
            return Err(unsupported(site));
        }
        Ok(())
    }
}
