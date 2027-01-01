//! Each operation gets a dense index. All arms of one shallow catch
//! share a delimiter, including the value arm.
use super::super::super::binder;
use super::*;

impl Compiler<'_> {
    pub(super) fn parent(&mut self, name: &str) -> u64 {
        // The catalogue checks short-name collisions before a
        // terminal port is issued. Grants can spell either alias.
        let name = if let Some(catalog) = self.catalog
            && let Some((_, short)) = name.rsplit_once("::")
            && let Some(id) = catalog.family(name, self.root)
            && catalog.family(short, self.root) == Some(id)
        {
            short
        } else {
            name
        };
        let next = self.families.len() as u64;
        *self.families.entry(name.to_string()).or_insert(next)
    }

    pub(super) fn declare(&mut self, n: &Node, control_module: bool) -> Check<()> {
        let [head, block] = children(n, [K::TypeExpression, K::IndentedStatementBlock])?;
        let name = plain_identifier(&head)
            .filter(|_| head.children().all(|n| n.kind() == K::TypeApplyArgument))
            .ok_or_else(|| unsupported(&head))?;
        if self.operations.contains_key(name) {
            return Err(unsupported(&head));
        }
        let parent = self.parent(name);
        let mut family = FxHashMap::default();
        for stmt in acts::statements(&block) {
            let binding = one(&stmt, K::BindingStatement)?;
            if binding.children().any(|n| n.kind() == K::BindingBody) {
                self.import_definition(Some(name), &binding, control_module)?;
                continue;
            }
            let pattern = one(&one(&binding, K::BindingHeader)?, K::Pattern)?;
            let [id, ty] = children(&pattern, [K::IdentifierPattern, K::PatternTypeAnnotation])?;
            let sig = one(&ty, K::TypeExpression)?;
            let arrow = sig
                .last_child()
                .filter(|a| a.kind() == K::TypeArrowTail)
                .ok_or_else(|| unsupported(&sig))?;
            if !tokens(&arrow).map(|t| t.kind()).eq([K::Arrow]) {
                return Err(unsupported(&sig));
            }
            if family.insert(binder(&id)?, self.p.parents.len()).is_some() {
                return Err(unsupported(&id));
            }
            self.p.parents.push(parent);
            let argument = self.argument_domain(&sig, 0)?;
            let reply = self.argument_shape(&one(&arrow, K::TypeExpression)?, 0)?;
            self.p.ports.push(Port { argument, reply });
        }
        self.operations.insert(name.to_string(), family);
        Ok(())
    }

    pub(super) fn operation(&mut self, head: &Node, path: &Node) -> Check<usize> {
        let owner = plain_identifier(head)
            .filter(|n| !self.names.contains_key(*n))
            .ok_or_else(|| unsupported(head))?;
        let label = identifier(path)?;
        if let Some((key, _)) = self.terminal(owner, &label, head)? {
            return Ok(key);
        }
        // A catch pattern may be the first mention of a bundled
        // family. Resolve it even when the action is a parameter.
        if !self.operations.contains_key(owner) && matches!(owner, "nondet" | "junction") {
            self.load_control(owner, path)?;
        }
        self.operations
            .get(owner)
            .and_then(|f| f.get(&label))
            .copied()
            .ok_or_else(|| unsupported(path))
    }

    pub(super) fn handler(&mut self, n: &Node, d: usize) -> Check<Src> {
        let [input, block] = children(n, [K::CatchScrutinee, K::CatchBlock])?;
        let table = self.p.handlers.len();
        self.p.handlers.push(Handler {
            owner: self.scopes.last().and_then(|s| s.function),
            ..Handler::default()
        });
        let dst = self.top;
        self.emit(Instr::Enter(table, dst));
        let x = self.expr(&one(&input, K::OperatorChain)?, d)?;
        self.emit(Instr::Leave(x));

        // The lookup column has only one entry per installation and
        // operation. Payload alternatives are tried in source order.
        let mut groups: Vec<(Option<usize>, Vec<Clause>)> = Vec::new();
        let mut slots = FxHashMap::default();
        for arm in block
            .children()
            .filter(|a| a.kind() != K::CatchArmSeparator)
        {
            if arm.kind() != K::CatchArm {
                return Err(unsupported(&arm));
            }
            let (key, clause) = self.clause(&arm)?;
            let slot = *slots.entry(key).or_insert_with(|| {
                groups.push((key, Vec::new()));
                groups.len() - 1
            });
            groups[slot].1.push(clause);
        }
        let mut ends = Vec::new();
        let mut normal = None;
        for (key, clauses) in groups {
            let pc = self.p.code.len();
            let mut failed = Miss::default();
            let mut keep = false;
            for clause in clauses {
                for miss in failed.sites.drain(..) {
                    self.patch(miss)
                }
                let old = self.bound.len();
                self.top = dst + 1;
                if let Some(name) = clause.k {
                    self.top += 1;
                    keep |= name != "_";
                    self.bind(&name, Src::Shot(dst + 1));
                }
                if let Some(pat) = clause.pattern {
                    self.pattern(&pat, Src::Local(dst), &mut failed, d)?;
                }
                if let Some(guard) = clause.guard {
                    let test = self.predicate(d, |c| c.expr(&guard, d + 1))?;
                    failed.sites.push(self.emit(Instr::Unless(test, 0)));
                }
                let result = self.expr(&clause.body, d)?;
                self.place(dst, result);
                self.close(old);
                ends.push(self.emit(Instr::Jump(0)));
            }
            match key {
                Some(operation) => {
                    if !failed.sites.is_empty() {
                        for miss in failed.sites {
                            self.patch(miss)
                        }
                        self.emit(Instr::Forward(dst, table, operation));
                        keep = true;
                    }
                    self.p.handlers[table].arms.push(Arm {
                        operation,
                        pc,
                        keep,
                        transfer: None,
                        shallow: None,
                    });
                }
                None => {
                    normal = Some(pc);
                    ends.extend(failed.sites);
                }
            }
        }
        self.p.handlers[table].normal = normal.unwrap_or(self.p.code.len());
        for end in ends {
            self.patch(end);
        }
        self.top = dst + 1;
        Ok(Src::Local(dst))
    }

    fn clause(&mut self, arm: &Node) -> Check<(Option<usize>, Clause)> {
        let mut parts = arm.children().collect::<Vec<_>>().into_iter();
        let pat = parts
            .next()
            .filter(|n| n.kind() == K::Pattern)
            .ok_or_else(|| unsupported(arm))?;
        let body = parts.next_back().ok_or_else(|| unsupported(arm))?;
        let mut parts = parts.peekable();
        let k = parts.next_if(|n| n.kind() == K::Pattern);
        let guard = parts
            .next_if(|n| n.kind() == K::CatchGuard)
            .map(|n| one(&n, K::OperatorChain))
            .transpose()?;
        if parts.next().is_some() {
            return Err(unsupported(arm));
        }
        let Some(k) = k else {
            return Ok((
                None,
                Clause {
                    pattern: Some(pat),
                    k: None,
                    guard,
                    body,
                },
            ));
        };
        let k = binder(&one(&k, K::IdentifierPattern)?)?;
        let ns = pat.children().collect::<Vec<_>>();
        let (key, arg) = match ns.as_slice() {
            [head, path, arg] if path.kind() == K::PatternPathTail => {
                (self.operation(head, path)?, arg)
            }
            [head, first, path @ .., arg]
                if !path.is_empty()
                    && first.kind() == K::PatternPathTail
                    && path.iter().all(|n| n.kind() == K::PatternPathTail) =>
            {
                let (owner, label) = crate::effect::nominal::syntax::script::linked::member(
                    identifier(head)?,
                    first.clone(),
                    path.iter().cloned(),
                )?;
                let (key, _) = self
                    .terminal(&owner, &identifier(&label)?, head)?
                    .ok_or_else(|| unsupported(&label))?;
                (key, arg)
            }
            [head, arg] if self.library.owner.is_some() => {
                let label = identifier(head)?;
                let key = self
                    .library
                    .owner
                    .as_ref()
                    .and_then(|o| self.operations.get(o))
                    .and_then(|ops| ops.get(&label))
                    .copied()
                    .ok_or_else(|| unsupported(&pat))?;
                (key, arg)
            }
            _ => return Err(unsupported(&pat)),
        };
        if !matches!(arg.kind(), K::PatternCallTail | K::PatternMlApplicationTail) {
            return Err(unsupported(arg));
        }
        let pattern = if acts::empty_call(arg).is_ok() {
            None
        } else {
            Some(one(arg, K::Pattern)?)
        };
        Ok((
            Some(key),
            Clause {
                pattern,
                k: Some(k),
                guard,
                body,
            },
        ))
    }
}

struct Clause {
    pattern: Option<Node>,
    k: Option<String>,
    guard: Option<Node>,
    body: Node,
}
