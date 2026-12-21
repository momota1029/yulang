//! Resolve source definitions in the same bundled trees as the front
//! end. A module gets its own lexical environment and calls the ordinary
//! lowering routines, including closure conversion and shallow catch.
use super::*;
use crate::effect::nominal::syntax::prelude::Module;
use bindings::Definition;

#[derive(Default)]
pub(super) struct Imports {
    functions: FxHashMap<String, u32>,
    builtins: FxHashMap<Builtin, u32>,
    definitions: Vec<(Option<String>, u32, Definition)>,
    pub(super) owner: Option<String>,
    pub(super) junction: Option<u32>,
    compiling: bool,
}

impl Compiler<'_> {
    pub(super) fn builtin(&mut self, op: Builtin) -> Check<Src> {
        if let Some(&id) = self.library.builtins.get(&op) {
            self.dependency(id);
            return Ok(Src::Function(id));
        }
        let params = (0..op.arity())
            .map(|_| bindings::Param::transparent())
            .collect::<Vec<_>>();
        let id = self.reserve(&params);
        self.library.builtins.insert(op, id);
        self.function_code(id, &params, None, None, 0, |c| {
            Ok(c.produce(c.top, Instr::Builtin(c.top, op)))
        })
    }

    pub(super) fn link_conditions(&mut self, root: &Node) -> Check<()> {
        // A later function can be called in an earlier condition. Resolve
        // implicit junction dependencies before emitting either body.
        if !self.lib.standard_junction || self.operations.contains_key("junction") {
            return Ok(());
        }
        if root.descendants().any(|n| {
            n.kind() == K::IdentifierExpression
                && plain_identifier(&n).is_some_and(|s| {
                    matches!(s, "all" | "any" | "junction") && !self.names.contains_key(s)
                })
        }) {
            self.load_control("junction", root)?;
            let id = self
                .library
                .functions
                .get("junction::junction")
                .copied()
                .ok_or_else(|| unsupported(root))?;
            self.library.junction = Some(id);
        }
        Ok(())
    }

    pub(super) fn predicate(
        &mut self,
        d: usize,
        condition: impl FnOnce(&mut Self) -> Check<Src>,
    ) -> Check<Src> {
        if let Some(id) = self.library.junction
            && !self.library.compiling
        {
            let dst = self.top;
            let action = self.defer(d, condition)?;
            Ok(self.call(dst, Src::Function(id), &[action]))
        } else {
            condition(self)
        }
    }

    pub(super) fn import_definition(&mut self, owner: Option<&str>, n: &Node) -> Check<()> {
        let def = Definition::read(self.facts, n)?;
        let name = match owner {
            Some(family) => format!("{family}::{}", def.name),
            None => def.name.clone(),
        };
        let id = if def.params.is_empty() {
            // An exported alias must have exactly one, statically resolved
            // path. Initializers of arbitrary modules are not library code.
            let [head, path] = children(&def.body, [K::IdentifierExpression, K::PathTail])?;
            let target = format!("{}::{}", identifier(&head)?, identifier(&path)?);
            *self
                .library
                .functions
                .get(&target)
                .ok_or_else(|| unsupported(n))?
        } else {
            let id = self.reserve(&def.params);
            self.library
                .definitions
                .push((owner.map(str::to_string), id, def));
            id
        };
        if self.library.functions.insert(name, id).is_some() {
            return Err(unsupported(n));
        }
        Ok(())
    }

    fn load_control(&mut self, name: &str, site: &Node) -> Check<()> {
        if self.operations.contains_key(name) {
            return Ok(());
        }
        let module = match name {
            "junction" if self.lib.standard_junction => Module::Junction,
            "nondet" if self.lib.standard_nondet => Module::Nondet,
            _ => return Err(unsupported(site)),
        };
        let root = self.lib.bundled(module)?;
        for item in root.children() {
            match item.kind() {
                K::ActDeclaration => self.declare(&item)?,
                K::BindingStatement => self.import_definition(None, &item)?,
                K::UseDeclaration => (),
                _ => return Err(unsupported(site)),
            }
        }
        Ok(())
    }

    pub(super) fn library_function(&mut self, name: &str, site: &Node) -> Check<Option<Src>> {
        if matches!(
            name,
            "each" | "guard" | "once" | "nondet::once" | "nondet::list"
        ) {
            self.load_control("nondet", site)?;
        }
        if let Some(&id) = self.library.functions.get(name) {
            self.dependency(id);
            return Ok(Some(Src::Function(id)));
        }
        Ok(None)
    }

    pub(super) fn library_bodies(&mut self) -> Check<()> {
        self.library.compiling = true;
        self.names.clear();
        self.bound.clear();
        self.top = 0;
        while let Some((owner, id, def)) = self.library.definitions.pop() {
            self.library.owner = owner;
            self.function(id, &def.params, &def.body, None, def.ty, 0)?;
        }
        Ok(())
    }

    pub(super) fn with_scope(&mut self, defs: &Node, d: usize) -> Check<()> {
        let block = one(defs, K::IndentedStatementBlock)?;
        for stmt in acts::statements(&block) {
            let def = Definition::read(self.facts, &one(&stmt, K::BindingStatement)?)?;
            let v = if def.params.is_empty() {
                let src = self.expr(&def.body, d + 1)?;
                self.cast(src, def.ty)
            } else {
                let id = self.reserve(&def.params);
                self.function(id, &def.params, &def.body, Some(&def.name), def.ty, d + 1)?
            };
            self.bind(&def.name, v, false);
        }
        Ok(())
    }
}
