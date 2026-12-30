//! Resolve source definitions in the same bundled trees as the front
//! end. A module gets its own lexical environment and calls the ordinary
//! lowering routines, including closure conversion and shallow catch.
use super::*;
use crate::effect::nominal::syntax::prelude::Module;
use crate::effect::nominal::syntax::script::text::BYTES;
use crate::recursive::branch::primitive::Op;
use bindings::Definition;

#[derive(Default)]
pub(super) struct Imports {
    functions: FxHashMap<String, u32>,
    pending: FxHashMap<String, (Option<String>, Definition)>,
    builtins: FxHashMap<Builtin, u32>,
    definitions: Vec<(Option<String>, u32, Definition)>,
    pub(super) owner: Option<String>,
    pub(super) junction: Option<u32>,
    pub(super) compiling: bool,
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
        self.p.functions[id as usize].entry = Entry::Primitive(op);
        self.dependency(id);
        Ok(Src::Function(id))
    }

    pub(super) fn link_conditions(&mut self, root: &Node, linked: Option<&Link>) -> Check<()> {
        // Demand.candidate_search. The linker combines this negative
        // test across every file, including uncalled definitions.
        if !self.facts.control_names {
            return Ok(());
        }
        let sites = || {
            linked
                .into_iter()
                .flat_map(Link::control_items)
                .chain(linked.is_none().then_some(root))
                .flat_map(Node::descendants)
        };
        // Explicit uses and catch patterns share the same operations
        // as a syntactic for. Ordinary for-loops need no library body.
        if self.facts.flow
            && sites().any(|n| {
                matches!(n.kind(), K::IdentifierExpression | K::IdentifierPattern)
                    && plain_identifier(&n) == Some("loop")
                    && n.next_sibling()
                        .is_some_and(|t| matches!(t.kind(), K::PathTail | K::PatternPathTail))
            })
        {
            self.load_control("loop", root)?;
            for (name, op) in [
                ("last", Control::Last),
                ("next", Control::Next),
                ("redo", Control::Redo),
            ] {
                let id = self
                    .operations
                    .get("loop")
                    .and_then(|ops| ops.get(name))
                    .ok_or_else(|| unsupported(root))?;
                self.control.insert(op, *id);
            }
        }
        // A later function can be called in an earlier condition. Resolve
        // implicit junction dependencies before emitting either body.
        if !self.lib.standard_junction || self.operations.contains_key("junction") {
            return Ok(());
        }
        if sites().any(|n| {
            n.kind() == K::IdentifierExpression
                && plain_identifier(&n).is_some_and(|s| {
                    matches!(s, "all" | "any" | "junction") && !self.names.contains_key(s)
                })
        }) {
            self.load_control("junction", root)?;
            let id = self
                .imported("junction::junction")?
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

    pub(super) fn import_definition(
        &mut self,
        owner: Option<&str>,
        n: &Node,
        control_module: bool,
    ) -> Check<()> {
        let def = Definition::read(self, n)?;
        let name = match owner {
            Some(family) => format!("{family}::{}", def.name),
            None => def.name.clone(),
        };
        if self.library.functions.contains_key(&name) || self.library.pending.contains_key(&name) {
            return Err(unsupported(n));
        }
        let owner = owner.map(str::to_string);
        if control_module {
            self.library.pending.insert(name, (owner, def));
        } else {
            self.install(name, owner, def)?;
        }
        Ok(())
    }

    // Operations are available immediately. Only a reference to a
    // bundled control function needs an entry in the code table.
    fn imported(&mut self, name: &str) -> Check<Option<u32>> {
        if let Some(&id) = self.library.functions.get(name) {
            return Ok(Some(id));
        }
        let Some((name, (owner, def))) = self.library.pending.remove_entry(name) else {
            return Ok(None);
        };
        self.install(name, owner, def).map(Some)
    }

    fn install(&mut self, name: String, owner: Option<String>, def: Definition) -> Check<u32> {
        let id = if def.params.is_empty() {
            // The alias and target share one entry. The alias is already
            // out of the pending table, so a cycle cannot recurse forever.
            let [head, path] = children(&def.body, [K::IdentifierExpression, K::PathTail])?;
            let target = format!("{}::{}", identifier(&head)?, identifier(&path)?);
            self.imported(&target)?
                .ok_or_else(|| unsupported(&def.body))?
        } else {
            let id = self.reserve(&def.params);
            self.library.definitions.push((owner, id, def));
            id
        };
        // Publish before library_bodies visits the first recursive call.
        self.library.functions.insert(name, id);
        Ok(id)
    }

    pub(super) fn load_control(&mut self, name: &str, site: &Node) -> Check<()> {
        if self.operations.contains_key(name) {
            return Ok(());
        }
        let module = match name {
            "loop" if self.facts.flow => Module::Flow,
            "junction" if self.lib.standard_junction => Module::Junction,
            "nondet" if self.lib.standard_nondet => Module::Nondet,
            _ => return Err(unsupported(site)),
        };
        let root = self.lib.bundled(module)?;
        for item in root.children() {
            match item.kind() {
                K::ActDeclaration => self.declare(&item, true)?,
                K::BindingStatement => self.import_definition(None, &item, true)?,
                K::UseDeclaration => (),
                _ => return Err(unsupported(site)),
            }
        }
        Ok(())
    }

    pub(super) fn library_function(&mut self, name: &str, site: &Node) -> Check<Option<Src>> {
        if name == "float::pi" {
            return Ok(Some(self.constant(Value::float(std::f64::consts::PI))));
        }
        if let Some(leaf) = name.strip_prefix("builtin::") {
            let op = match leaf {
                "length" => Builtin::Length,
                _ if let Some(op) = Op::column(leaf)
                    && self
                        .namespace
                        .is_some_and(|(link, _)| link.in_bundled_program(site)) =>
                {
                    Builtin::Native(op)
                }
                _ if self.library.owner.as_deref() == Some("std::text::regex")
                    && let Some(op) = Op::regular(leaf) =>
                {
                    Builtin::Native(op)
                }
                "str_line_block" if self.library.owner.as_deref() == Some("std::io::file") => {
                    Builtin::Native(Op::LineBlock)
                }
                "str_graphic_width"
                    if self.library.owner.as_deref() == Some("std::bioc::fastq") =>
                {
                    Builtin::Native(Op::GraphicWidth)
                }
                "abort" => Builtin::Abort,
                _ if let Some(op) = Op::resolve(leaf) => {
                    if op == Op::Encode && self.p.bytes.is_none() {
                        let layout = self.layout(site, BYTES)?;
                        if layout.keys.len() != 1 || layout.keys[0].as_ref() != "data" {
                            return Err(unsupported(site));
                        }
                        self.fields.insert("data".into());
                        self.p.bytes = Some(layout);
                    }
                    Builtin::Native(op)
                }
                _ => return Ok(None),
            };
            return self.builtin(op).map(Some);
        }
        if !name.contains("::") {
            if !self.library.compiling {
                if let Some(key) = self.bundled.imports.lookup(name, site)?
                    && let Some(f) = self.standard_value(key, site)?
                {
                    return Ok(Some(f));
                }
            } else if let Some(owner) = &self.library.owner
                && let Some(f) = self.standard_value(&format!("{owner}::{name}"), site)?
            {
                return Ok(Some(f));
            }
        }
        if matches!(
            name,
            "each"
                | "guard"
                | "once"
                | "nondet::once"
                | "nondet::list"
                | "nondet::branch"
                | "nondet::reject"
        ) {
            self.load_control("nondet", site)?;
        }
        if let Some(id) = self.imported(name)? {
            self.dependency(id);
            return Ok(Some(Src::Function(id)));
        }
        self.standard_value(name, site)
    }

    // Only code in checked, bundled sources may be pulled in here.
    // Enter the lexical scope of the defining module for a private helper.
    fn standard_value(&mut self, name: &str, site: &Node) -> Check<Option<Src>> {
        let Some((owner, leaf)) = name.rsplit_once("::") else {
            return Ok(None);
        };
        if !supported(owner, self.catalog.is_some()) || !self.bundled.loaded.contains_key(owner) {
            return Ok(None);
        }
        let id = if let Some(&id) = self.library.functions.get(name) {
            id
        } else if self.facts.shapes.contains_key(name) {
            let id = self.structure(site, name)?;
            self.library.functions.insert(name.to_string(), id);
            id
        } else {
            let Some(n) = self.bundled.binding_source(owner, leaf) else {
                return Ok(None);
            };
            self.import_definition(Some(owner), &n, false)?;
            *self
                .library
                .functions
                .get(name)
                .ok_or_else(|| unsupported(site))?
        };
        self.dependency(id);
        Ok(Some(Src::Function(id)))
    }

    pub(super) fn bundled_method(&mut self, body: &Node) -> Check<Option<u32>> {
        let root = body.ancestors().last().ok_or_else(|| unsupported(body))?;
        let Some(&owner) = self
            .bundled
            .loaded
            .iter()
            .find_map(|(name, source)| (*source == root).then_some(name))
        else {
            return Ok(None);
        };
        if !supported(owner, self.catalog.is_some()) {
            return Ok(None);
        }
        let item = body
            .parent()
            .and_then(|n| n.parent())
            .ok_or_else(|| unsupported(body))?;
        let def = Definition::header(self, &item, true)?;
        if &def.body != body {
            return Err(unsupported(body));
        }
        let id = self.reserve(&def.params);
        self.library.definitions.push((Some(owner.into()), id, def));
        Ok(Some(id))
    }

    pub(super) fn library_bodies(&mut self) -> Check<()> {
        self.library.compiling = true;
        self.names.clear();
        self.bound.clear();
        self.top = 0;
        let mut ordered = Vec::new();
        while let Some((owner, id, def)) = self.library.definitions.pop() {
            self.library.owner = owner;
            self.function(id, &def.params, &def.body, None, def.ty, 0)?;
            if self.library.owner.as_deref() == Some("std::data::map")
                && def.body.ancestors().last().as_ref() == self.bundled.loaded.get("std::data::map")
                && matches!(
                    (def.name.as_str(), def.params.len()),
                    ("put", 4) | ("insert", 3) | ("get" | "remove", 2)
                )
            {
                ordered.push((id, def.name));
            }
        }
        // The lookup's option labels may first appear in a dependency
        // compiled after its caller. Install only on the bundled definitions.
        for (id, name) in ordered {
            self.ordered_entry(id, &name);
        }
        Ok(())
    }

    fn ordered_entry(&mut self, id: u32, name: &str) -> Option<()> {
        let f = &mut self.p.functions[id as usize];
        if !matches!(f.entry, Entry::Code) || f.delayed != 0 || f.erased != 0 || !f.lists.is_empty()
        {
            return None;
        }
        let label = |s: &str| self.labels.get(s).copied();
        let op = match name {
            "insert" => MapOp::Insert,
            "put" => MapOp::Put,
            "remove" => MapOp::Remove,
            "get" => MapOp::Get {
                nil: label("opt::nil")?,
                just: label("opt::just")?,
            },
            _ => return None,
        };
        f.entry = Entry::Ordered(Ordered {
            empty: label("std::data::map::tree::empty_node")?,
            node: label("std::data::map::tree::node")?,
            op,
        });
        Some(())
    }

    pub(super) fn with_scope(&mut self, defs: &Node, d: usize) -> Check<()> {
        let base = self.bound.len();
        let mut exports = Vec::new();
        // Bundled code can be linked without visiting its body in
        // the checker. A singleton has exactly one possible schedule.
        let single;
        let plan = if let Some(plan) = self.facts.scopes.get(defs) {
            plan.as_slice()
        } else {
            let block = one(defs, K::IndentedStatementBlock)?;
            let mut stmts = acts::statements(&block);
            single = one(
                &stmts.next().ok_or_else(|| unsupported(defs))?,
                K::BindingStatement,
            )?;
            if stmts.next().is_some() {
                return Err(unsupported(defs));
            }
            std::slice::from_ref(&single)
        };
        for stmt in plan {
            let def = Definition::read(self, stmt)?;
            let v = if def.params.is_empty() {
                let src = self.expr(&def.body, d + 1)?;
                self.cast(src, def.ty)
            } else {
                let id = self.reserve(&def.params);
                self.function(id, &def.params, &def.body, Some(&def.name), def.ty, d + 1)?
            };
            self.bind(&def.name, v);
            let head = stmt.first_child().ok_or_else(|| unsupported(stmt))?;
            if tokens(&head).any(|t| matches!(t.kind(), K::OurKw | K::PubKw)) {
                exports.push((def.name, v));
            }
        }
        self.close(base);
        for (name, value) in exports {
            self.bind(&name, value);
        }
        Ok(())
    }
}

pub(super) fn standard_import(site: &Node, hosts: bool) -> bool {
    let Ok(tree) = one(site, K::UseTree) else {
        return false;
    };
    let Some(path) = tree.first_child().filter(|n| n.kind() == K::UsePath) else {
        return false;
    };
    let name = tokens(&path)
        .filter(|t| t.kind() == K::Identifier)
        .map(|t| t.text().to_string())
        .collect::<Vec<_>>()
        .join("::");
    // std::list exports the Index contract. All selections are checked
    // before lowering and it has no value initializers.
    name == "std::list"
        || supported(&name, hosts)
        || name
            .rsplit_once("::")
            .is_some_and(|(prefix, _)| supported(prefix, hosts))
}

fn supported(path: &str, hosts: bool) -> bool {
    (hosts && matches!(path, "std::time" | "std::io::file"))
        || matches!(
            path,
            "std::text::str"
                | "std::text::bytes"
                | "std::text::config"
                | "std::text::path"
                | "std::text::regex"
                | "std::int"
                | "std::float"
                | "std::data::list"
                | "std::data::map"
                | "std::data::set"
                | "std::data::opt"
                | "std::data::result"
                | "std::data::range"
        )
}
