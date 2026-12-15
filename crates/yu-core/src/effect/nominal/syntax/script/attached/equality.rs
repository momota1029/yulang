//! §6.2–3. Derivation supplies an ordinary Eq member. Written and
//! generated implementations share the header, body and prerequisites.
use super::*;

pub(in super::super) struct EqualityBody {
    pub left: String,
    pub right: String,
    pub expr: Node,
    pub declared: Vec<usize>,
}

impl Catalog {
    pub(super) fn standard_eq(&self, name: &str) -> bool {
        name == Arithmetic::Eq.role() && self.cmp && !self.roles.contains_key(name)
    }

    pub(super) fn install_equality(
        &mut self,
        owner: &str,
        vars: &HashMap<String, usize>,
        clauses: Vec<Node>,
        block: &Node,
    ) -> Check<()> {
        let body = self.read_equality(vars, clauses, block)?;
        if self.equalities.insert(owner.to_owned(), body).is_some() {
            return Err(error(block, Cause::Ambiguous("Eq".into())));
        }
        Ok(())
    }

    pub(super) fn install_list_equality(
        &mut self,
        element: Base,
        clauses: Vec<Node>,
        block: &Node,
    ) -> Check<()> {
        let body = self.read_equality(&HashMap::new(), clauses, block)?;
        if element == Base::Int || self.list_eq.iter().any(|(b, _)| *b == element) {
            return Err(error(block, Cause::Ambiguous("Eq".into())));
        }
        self.list_eq.push((element, body));
        Ok(())
    }

    fn read_equality(
        &self,
        vars: &HashMap<String, usize>,
        clauses: Vec<Node>,
        block: &Node,
    ) -> Check<Rc<EqualityBody>> {
        let mut statements = acts::statements(block).peekable();
        let mut declared = Vec::new();
        let mut clauses = clauses;
        while let Some(c) = statements.next_if(|n| n.kind() == K::WhereClause) {
            clauses.push(c);
        }
        for clause in clauses {
            for (receiver, goal) in conditions::goals(&clause)? {
                if !self.standard_eq(&identifier(&goal)?) {
                    return Err(unsupported(&goal));
                }
                let input = match receiver {
                    Some(r) if goal.first_child().is_none() => r,
                    None => {
                        let arg = goal.first_child().ok_or_else(|| unsupported(&goal))?;
                        if goal.children().count() != 1 {
                            return Err(unsupported(&goal));
                        }
                        if arg.kind() == K::TypeCallTail {
                            let mut inputs =
                                arg.children().filter(|x| x.kind() != K::TypeCallClose);
                            let input = inputs.next().ok_or_else(|| unsupported(&arg))?;
                            if input.kind() != K::TypeExpression || inputs.next().is_some() {
                                return Err(unsupported(&arg));
                            }
                            input
                        } else {
                            one(&arg, K::TypeExpression)?
                        }
                    }
                    _ => return Err(unsupported(&goal)),
                };
                let key = bare_variable(&input)?;
                declared.push(
                    *vars
                        .get(&key)
                        .ok_or_else(|| error(&input, Cause::Unknown(key)))?,
                );
            }
        }
        let (output, methods) = roles::members(statements)?;
        let [(pat, Some(expr))] = methods.as_slice() else {
            return Err(unsupported(block));
        };
        let [lhs, label, rhs] = children(
            pat,
            [
                K::IdentifierPattern,
                K::PatternFieldTail,
                K::PatternMlApplicationTail,
            ],
        )?;
        let left = identifier(&lhs)?;
        let right = identifier(&one(&one(&rhs, K::Pattern)?, K::IdentifierPattern)?)?;
        if identifier(&label)? != "eq" || output.is_some() || left == right || left == "_" {
            return Err(mismatch(pat));
        }
        Ok(Rc::new(EqualityBody {
            left,
            right,
            expr: expr.clone(),
            declared,
        }))
    }
}

impl Driver<'_> {
    pub(in super::super) fn apply_equality(
        &mut self,
        body: &EqualityBody,
        left: Data,
        right: Data,
    ) -> Check<Data> {
        let mut local = Env::default();
        // Derived positional projections address private product columns.
        // An explicit impl continues to see its original receiver.
        let receiver = |value: Data| match value {
            Data::Record(Some(name), fields)
                if self
                    .attached
                    .layouts
                    .get(&name)
                    .is_some_and(|l| l.positional && l.equality_fields().is_some()) =>
            {
                Data::Record(None, fields)
            }
            other => other,
        };
        local.insert(body.left.clone(), receiver(left));
        local.insert(body.right.clone(), receiver(right));
        self.call_body(&mut local, &body.expr)
    }

    pub(in super::super) fn infer_equalities(&mut self) -> Check<()> {
        // Resolve heads only after every impl has been registered.
        let mut owners: Vec<_> = self
            .attached
            .layouts
            .iter()
            .filter(|(n, l)| {
                l.equality_fields().is_some() || self.attached.equalities.contains_key(*n)
            })
            .map(|(n, l)| (l.id, n.clone()))
            .collect();
        owners.sort_by_key(|entry| entry.0);
        for (_, owner) in &owners {
            let layout = &self.attached.layouts[owner];
            if let Some(fields) = layout.equality_fields() {
                let expr = if fields.is_empty() {
                    "true".into()
                } else {
                    fields
                        .iter()
                        .map(|f| format!("(lhs.{f} == rhs.{f})"))
                        .collect::<Vec<_>>()
                        .join(" and ")
                };
                let code = format!("impl Eq:\n    our lhs.eq rhs = {expr}");
                let root = self.lib.parse(code.into())?;
                let decl = one(&root, K::ImplDeclaration)?;
                let (_, clauses, block) = conditions::parts(&decl)?;
                self.attached
                    .install_equality(owner, &self.shapes[owner].vars, clauses, &block)?;
            }
            Arc::make_mut(self.attached.layouts.get_mut(owner).unwrap()).equality_needs =
                Some(Vec::new());
        }
        for (element, body) in self.attached.list_eq.clone() {
            self.list_equality_body(element, &body)?;
        }
        for (_, owner) in owners {
            let body = self.attached.equalities[&owner].clone();
            let needs = self.equality_premises(&owner, &body)?;
            Arc::make_mut(self.attached.layouts.get_mut(&owner).unwrap()).equality_needs =
                Some(needs);
        }
        Ok(())
    }
}
