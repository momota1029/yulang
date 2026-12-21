use super::*;

impl Builder<'_> {
    // Only locally declared, monomorphic operations are admitted. Keys
    // are private to this Term. The two coordinates distinguish siblings.
    pub(super) fn declare(&mut self, n: &Node) -> Check<()> {
        let [head, block] = children(n, [K::TypeExpression, K::IndentedStatementBlock])?;
        let name = plain_identifier(&head)
            .filter(|_| head.first_child().is_none())
            .ok_or_else(|| unsupported(&head))?;
        if self.families.contains_key(name) || self.bound(name) {
            return Err(unsupported(&head));
        }
        let parent = self.families.len() as u64;
        let mut family = HashMap::new();
        for stmt in acts::statements(&block) {
            let binding = one(&stmt, K::BindingStatement)?;
            let pat = one(&one(&binding, K::BindingHeader)?, K::Pattern)?;
            let [id, ty] = children(&pat, [K::IdentifierPattern, K::PatternTypeAnnotation])?;
            let signature = one(&ty, K::TypeExpression)?;
            let mut ns = signature.children();
            let arg = ns.next().ok_or_else(|| unsupported(&signature))?;
            let arrow = if arg.kind() == K::ParenthesizedTypeGroup {
                acts::empty_call(&arg)?;
                ns.next().ok_or_else(|| unsupported(&signature))?
            } else {
                if !matches!(plain_identifier(&signature), Some("int" | "bool")) {
                    return Err(unsupported(&signature));
                }
                arg
            };
            if arrow.kind() != K::TypeArrowTail
                || ns.next().is_some()
                || !tokens(&arrow).map(|t| t.kind()).eq([K::Arrow])
            {
                return Err(unsupported(&signature));
            }
            let output = one(&arrow, K::TypeExpression)?;
            if output.first_child().is_some()
                || !matches!(plain_identifier(&output), Some("int" | "bool"))
            {
                return Err(unsupported(&output));
            }
            let slot = family.len() as u64;
            if family.insert(binder(&id)?, (parent, slot)).is_some() {
                return Err(unsupported(&id));
            }
        }
        self.families.insert(name.to_owned(), family);
        Ok(())
    }

    pub(super) fn operation(&self, head: &Node, path: &Node) -> Check<Key> {
        let owner = plain_identifier(head).ok_or_else(|| unsupported(head))?;
        if self.bound(owner) {
            return Err(unsupported(head));
        }
        let label = identifier(path)?;
        self.families
            .get(owner)
            .and_then(|f| f.get(&label))
            .copied()
            .ok_or_else(|| unsupported(path))
    }

    pub(super) fn handler(&mut self, n: &Node, depth: usize) -> Check<usize> {
        let [scrutinee, block] = children(n, [K::CatchScrutinee, K::CatchBlock])?;
        let body = self.expr(&one(&scrutinee, K::OperatorChain)?, depth)?;
        let mut operation = None;
        let mut ret = None;
        for arm in block
            .children()
            .filter(|x| x.kind() != K::CatchArmSeparator)
        {
            if arm.kind() != K::CatchArm {
                return Err(unsupported(&arm));
            }
            let parts = arm.children().collect::<Vec<_>>();
            match parts.as_slice() {
                [v, rhs] if v.kind() == K::Pattern && ret.is_none() => {
                    let name = binder(&one(v, K::IdentifierPattern)?)?;
                    self.push(&name);
                    ret = Some(self.expr(&condition::body(rhs.clone())?, depth)?);
                    self.pop(&name);
                }
                [p, k, rhs]
                    if p.kind() == K::Pattern && k.kind() == K::Pattern && operation.is_none() =>
                {
                    let ns = p.children().collect::<Vec<_>>();
                    let [head, path, arg] = ns.as_slice() else {
                        return Err(unsupported(p));
                    };
                    if head.kind() != K::IdentifierPattern
                        || path.kind() != K::PatternPathTail
                        || !matches!(arg.kind(), K::PatternCallTail | K::PatternMlApplicationTail)
                    {
                        return Err(unsupported(p));
                    }
                    let key = self.operation(head, path)?;
                    let payload = if acts::empty_call(arg).is_ok() {
                        "_".to_owned()
                    } else {
                        binder(&one(&one(arg, K::Pattern)?, K::IdentifierPattern)?)?
                    };
                    let k = binder(&one(k, K::IdentifierPattern)?)?;
                    // Flat.scan enters the arm with payload at 0 and k at 1.
                    self.push(&k);
                    self.push(&payload);
                    let arm = self.expr(&condition::body(rhs.clone())?, depth)?;
                    self.pop(&payload);
                    self.pop(&k);
                    operation = Some((key, arm));
                }
                _ => return Err(unsupported(&arm)),
            }
        }
        let (key, arm) = operation.ok_or_else(|| unsupported(&block))?;
        let ret = ret.unwrap_or_else(|| self.emit(Op::Var(0)));
        Ok(self.emit(Op::Handler(key, body, ret, arm)))
    }
}
