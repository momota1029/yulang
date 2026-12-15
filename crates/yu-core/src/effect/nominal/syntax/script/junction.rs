//! §5.9. Explicit calls use the library handler. Condition boundaries
//! specialize its ordered resumptions to the VM's choice stack.
use super::*;

#[derive(Clone)]
pub(super) struct Family {
    parent: u64,
    handler: Rc<effects::Template>,
    mixed: bool,
    operations: [usize; 3],
    pub keys: [(u64, u64); 3],
    pub offers: [(u64, u64); 2],
}

#[derive(Clone, Copy)]
pub(super) enum Action {
    Offer(bool),
    Finish,
}

pub(super) struct Boundary {
    id: usize,
    start: usize,
    offers: Vec<usize>,
}

impl Boundary {
    pub(super) fn snapshot(&self) -> Self {
        Self {
            id: self.id,
            start: self.start,
            offers: Vec::new(),
        }
    }
}

impl Family {
    pub(super) fn owns(&self, handler: &Rc<effects::Template>) -> bool {
        Rc::ptr_eq(handler, &self.handler)
    }

    // The catalog owns the signatures and nominal identities. Only
    // enable the specialized control instructions for the standard act.
    fn resolve(catalog: &effects::Catalog, decl: &Node) -> Check<Self> {
        let name = identifier(&decl.first_child().ok_or_else(|| unsupported(decl))?)?;
        let bit = rows::Bound::scalar(Base::Bool);
        let lookup = |label, arg, ret| {
            let id = catalog
                .operation(&name, label, decl)?
                .ok_or_else(|| unsupported(decl))?;
            let (op, input, output) = catalog
                .strict_operation(id, &name, decl)
                .ok_or_else(|| unsupported(decl))?;
            if input != rows::Payload::Scalar(arg) || output != rows::Payload::Scalar(ret) {
                return Err(unsupported(decl));
            }
            Ok((id, (op.parent, op.op)))
        };
        let (or, a) = lookup("or", rows::Bound::UNIT, bit)?;
        let (and, b) = lookup("and", rows::Bound::UNIT, bit)?;
        let (ret, c) = lookup("ret", bit, rows::Bound::default())?;
        let parent = a.0;
        let Some(Data::Handler(handler, None)) = catalog.method(&name, &name, decl) else {
            return Err(unsupported(decl));
        };
        if catalog.keys(parent).count() != 3 {
            return Err(unsupported(decl));
        }
        let mut keys = [a, b, c];
        keys.sort_unstable();
        Ok(Self {
            parent,
            handler,
            mixed: false,
            operations: [or, and, ret],
            keys,
            offers: [a, b],
        })
    }

    fn action(&self, op: usize) -> Option<Action> {
        let [or, and, ret] = self.operations;
        if op == ret {
            Some(Action::Finish)
        } else if op == or || op == and {
            Some(Action::Offer(op == or))
        } else {
            None
        }
    }
}

impl Driver<'_> {
    // Optimize only when no user arm mentions the actual standard
    // operation. Comments, strings and local homonyms cannot intercept it.
    pub(super) fn check_arms(&mut self, items: impl Iterator<Item = Node>) {
        for arm in items
            .flat_map(|n| n.descendants())
            .filter(|n| n.kind() == K::CatchArm)
        {
            let Some(pat) = arm.first_child() else {
                continue;
            };
            if !pat.next_sibling().is_some_and(|k| k.kind() == K::Pattern) {
                continue;
            }
            let Ok((id, _)) = self.effects.catalog.operation_pattern(&pat, None) else {
                continue;
            };
            self.effects.intercept_output |= self.effects.catalog.writer == Some(id);
            if let Some(family) = &mut self.junction {
                family.mixed |= family.operations.contains(&id);
            }
        }
    }

    pub(super) fn load_junction(&mut self) -> Check<()> {
        if self.junction.is_some() {
            return Ok(());
        }
        let module = self.lib.bundled(super::super::prelude::Module::Junction)?;
        let mut items = module.children();
        let act = items
            .next()
            .filter(|n| n.kind() == K::ActDeclaration)
            .ok_or_else(|| unsupported(&module))?;
        let catalog = &mut self.effects.catalog;
        catalog.declare(&act, &self.types, self.lib.exports.acts.len(), None)?;
        catalog.publish_imports(&module, "std::control::junction");
        catalog.link_methods(&self.types)?;
        self.junction = Some(Family::resolve(catalog, &act)?);
        self.load_functions(
            items,
            "std::control::junction",
            &self.lib.schemes().junction,
        )
    }

    // A protected request skips the inner test. It may reach an
    // enclosing test, an explicit catch, or the caller.
    pub(super) fn junction_target(&self, env: &Env, op: usize) -> Option<(usize, Action)> {
        let family = self.junction.as_ref()?;
        let action = family.action(op)?;
        let index = self
            .conditions
            .iter()
            .rposition(|b| env.visible.conditions().rev().any(|id| id == b.id))?;
        let start = self.conditions[index].start;
        (!self.effects.shadows_condition(env, start, family.parent)).then_some((index, action))
    }

    pub(super) fn junction_operation(
        &mut self,
        index: usize,
        action: Action,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        if matches!(arg, Data::Never(_)) {
            return Ok(arg);
        }
        let id = self.conditions[index].id;
        if self.labels[id].closed {
            return Err(unsupported(site));
        }
        match action {
            Action::Finish => {
                let v = self.boolean(arg, site)?;
                self.leave(Some(id), v, site)
            }
            Action::Offer(stop) => {
                if !matches!(arg, Data::Tuple(ref xs) if xs.is_empty()) {
                    return Err(mismatch(site));
                }
                let answer = self.cells.len();
                let bit = self.store(Base::Bool, Expr::Literal(Value::Bit(true)));
                self.conditions[index].offers.push(self.steps.len());
                self.steps.push(Step::Offer {
                    answer,
                    stop,
                    end: usize::MAX,
                });
                Ok(bit)
            }
        }
    }

    // The action may already have transferred control. Its fallthrough
    // slot is unreachable but the remaining source must still be checked.
    fn boolean(&mut self, value: Data, site: &Node) -> Check<Data> {
        match self.scalar_input(value, site) {
            Data::Never(_) => Ok(Data::literal(Value::Bit(false))),
            bit @ Data::Scalar(Base::Bool, _) => Ok(bit),
            x => Ok(self.store(Base::Bool, x.require(Base::Bool, site)?)),
        }
    }

    // §5.9. Resolve the complete test before compiling either
    // continuation. A pattern miss must jump past this boundary.
    pub(super) fn condition_expr(&mut self, env: &mut Env, test: &Node) -> Check<Data> {
        self.condition(env, test, |d, env| d.expr(env, test))
    }

    pub(super) fn condition(
        &mut self,
        env: &mut Env,
        site: &Node,
        run: impl FnOnce(&mut Self, &mut Env) -> Check<Data>,
    ) -> Check<Data> {
        if let Some(family) = &self.junction
            && family.mixed
        {
            let v =
                self.library_condition(env, family.parent, family.handler.clone(), site, run)?;
            return self.boolean(v, site);
        }
        let id = self.open();
        let start = self.steps.len();
        let first = self.cells.len();
        let outer = env.condition.replace(id);
        if let Some(family) = &self.junction {
            env.visible.enter_condition(id, family.parent);
        }
        self.conditions.push(Boundary {
            id,
            start,
            offers: Vec::new(),
        });
        let value = run(self, env)?;
        let boundary = self.conditions.pop().unwrap();
        if self.junction.is_some() {
            env.visible.leave_condition(id);
        }
        env.condition = outer;
        let bit = self.boolean(value, site)?;
        let result = if self.labels[id].result.is_some() {
            self.close(id, bit, site)?
        } else {
            self.labels[id].closed = true;
            bit
        };
        if boundary.offers.is_empty() {
            return Ok(result);
        }
        // Give the result a fresh slot above every possible saved prefix.
        let value = self.cells.len();
        let out = self.store(Base::Bool, result.require(Base::Bool, site)?);
        let end = self.steps.len();
        for offer in boundary.offers {
            let Step::Offer { end: target, .. } = &mut self.steps[offer] else {
                unreachable!()
            };
            *target = end;
        }
        self.steps.push(Step::Resolve {
            start,
            first,
            value,
        });
        Ok(out)
    }
}
