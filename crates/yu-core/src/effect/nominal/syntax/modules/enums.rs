//! §2.4. A public enum has one declaration key. Its short name and its
//! constructors are lexical. Neither is a value awaiting initialization.
use super::super::{declarations, prelude::Module};
use super::*;

impl Link {
    pub fn enum_name(&self, key: &str) -> Option<&str> {
        self.enums.get(key).map(String::as_str)
    }

    pub fn declares_enums(&self) -> bool {
        !self.enums.is_empty()
    }

    // The innermost declaration or import that names an enum of this
    // program, for a written type.
    pub(super) fn names_enum(&self, owner: usize, name: &str, site: &Node) -> bool {
        self.enum_key(owner, name, site)
            .is_ok_and(|key| key.is_some_and(|key| self.enums.contains_key(&key)))
    }

    fn enum_key(
        &self,
        owner: usize,
        name: &str,
        site: &Node,
    ) -> Result<Option<String>, Diagnostic> {
        let mut scope = Some(owner);
        while let Some(i) = scope {
            let frame = &self.scopes[i];
            if let Some(&position) = frame.enums.get(name) {
                return Ok(Some(self.at(position).key()));
            }
            if self.declares_type(frame, name) {
                return Ok(None);
            }
            if let Some(key) = frame.imports.lookup(name, site)? {
                return Ok(Some(key.to_owned()));
            }
            scope = frame.parent;
        }
        Ok(None)
    }

    // A value does not hide a type of the same spelling.
    fn declares_type(&self, frame: &Scope, name: &str) -> bool {
        frame.local.get(name).is_some_and(|ids| {
            ids.iter().any(|local| {
                matches!(
                    self.items[local.position].kind(),
                    K::StructDeclaration | K::TypeDeclaration
                )
            })
        })
    }

    pub(super) fn can_open_enum(&self, site: &Node) -> bool {
        if file_import(site).is_some() || reexports::visibility(site).is_some() {
            return false;
        }
        if self.band_targets.contains_key(site) {
            return imports::Request::parse(site).is_ok_and(|request| {
                !request.names.is_empty()
                    && request
                        .end
                        .is_some_and(|n| n.kind() == K::UseGlob && n.first_child().is_none())
            });
        }
        declarations::glob(site).is_ok()
    }

    // Resolve the path of an enum that this program declares, or that one
    // of its modules exports again.
    pub(super) fn open_linked_enum(
        &mut self,
        owner: usize,
        site: &Node,
    ) -> Result<bool, Diagnostic> {
        let key = if let Some(&root) = self.band_targets.get(site) {
            let request = imports::Request::parse(site)?;
            let Some((name, modules)) = request.names.split_last() else {
                return Ok(false);
            };
            self.band_namespace(owner, root, modules, site)
                .and_then(|scope| self.export_key(scope, owner, name, site))
                .ok()
        } else {
            let path = declarations::glob(site)?;
            let start = self.import_start(owner, site);
            match path.rsplit_once("::") {
                None => self.enum_key(start, &path, site)?,
                Some((module, name)) => {
                    let module: Vec<_> = module.split("::").map(str::to_owned).collect();
                    self.namespace(start, &module, site)
                        .and_then(|scope| self.export_key(scope, owner, name, site))
                        .ok()
                }
            }
        };
        let Some(key) = key.filter(|key| self.enums.contains_key(key)) else {
            return Ok(false);
        };
        self.scopes[owner].enum_globs.push(key);
        Ok(true)
    }

    pub(super) fn open_enum(
        &mut self,
        lib: &Prelude,
        owner: usize,
        site: &Node,
    ) -> Result<bool, Diagnostic> {
        if self.open_linked_enum(owner, site)? {
            return Ok(true);
        }
        if self.band_targets.contains_key(site) {
            return Ok(false);
        }
        let path = declarations::glob(site)?;
        // Give actual modules precedence. A bare enum alias may only be
        // known after the ordinary imports have been installed.
        let first = path.split("::").next().unwrap_or(&path);
        let start = self.import_start(owner, site);
        if self.lexical_module(start, first).is_some() {
            return Ok(false);
        }
        let key = if path.contains("::") {
            path
        } else if let Some(key) = self.enum_key(start, &path, site)? {
            key
        } else {
            return Ok(false);
        };
        let Some((module, name)) = key.rsplit_once("::") else {
            return Ok(false);
        };
        let Some((path, module)) = Module::values(module) else {
            return Ok(false);
        };
        if !lib.bundled(module)?.children().any(|item| {
            item.kind() == K::EnumDeclaration
                && tokens(&item).any(|t| t.kind() == K::PubKw)
                && identifier(&item).as_deref() == Ok(name)
        }) {
            return Ok(false);
        }
        self.libraries.insert(path);
        self.scopes[owner]
            .enum_globs
            .push(format!("{path}::{name}"));
        Ok(true)
    }

    // Every spelling that denotes an enum in one module: its own names,
    // the imported ones, and the paths through the modules it can see.
    pub(in super::super) fn enum_scopes(
        &self,
        types: &declarations::Scope,
    ) -> Result<HashMap<Node, declarations::Scope>, Diagnostic> {
        let mut scopes = HashMap::new();
        // Scopes are visited parent first. Build a table only where the
        // names change. Nested statements share the same definitions.
        let mut roots: Vec<Option<&Node>> = Vec::with_capacity(self.scopes.len());
        for (id, frame) in self.scopes.iter().enumerate() {
            let parent = frame.parent.and_then(|i| roots[i]);
            roots.push(parent);
            let Some(site) = &frame.type_scope_root else {
                continue;
            };
            let base = parent.and_then(|key| scopes.get(key)).unwrap_or(types);
            let mut names = Vec::new();
            for name in frame.imports.spellings() {
                if self.declares_type(frame, name) || frame.enums.contains_key(name) {
                    continue;
                }
                match frame.imports.lookup(name, site) {
                    Ok(Some(key)) => {
                        if let Some(owner) = types.owner(key) {
                            names.push((name.to_owned(), Some(owner)));
                        }
                    }
                    Ok(None) => (),
                    Err(_) => names.push((name.to_owned(), None)),
                }
            }
            for (name, &position) in &frame.enums {
                let owner = types.owner(&self.at(position).key());
                names.push((name.clone(), Some(owner.ok_or_else(|| unsupported(site))?)));
            }
            for (name, &(child, _)) in &frame.children {
                self.enum_paths(types, id, child, name.clone(), &mut names);
            }
            // A nearer declaration hides the name of an outer enum, and a
            // nearer module hides the paths through an outer one.
            let hidden: Vec<_> = base
                .enum_names()
                .filter(|name| {
                    self.declares_type(frame, name)
                        || name
                            .split_once("::")
                            .is_some_and(|(head, _)| frame.children.contains_key(head))
                })
                .map(str::to_owned)
                .collect();
            if !names.is_empty() || !hidden.is_empty() || !frame.enum_globs.is_empty() {
                let mut local = base.enum_scope();
                for name in hidden {
                    local.hide_enum_name(&name);
                }
                for (name, owner) in names {
                    match owner {
                        Some(owner) => local.import_enum_name(&name, owner),
                        None => local.ambiguous_enum_name(name),
                    }
                }
                for key in &frame.enum_globs {
                    let owner = types
                        .owner(key)
                        .ok_or_else(|| error(site, Cause::Unknown(key.clone())))?;
                    local.open_enum(owner);
                }
                scopes.insert(site.clone(), local);
                *roots.last_mut().unwrap() = Some(site);
            } else if let Some(parent) = parent
                && !site.ancestors().any(|n| n == *parent)
            {
                // An external child has a separate syntax tree.
                scopes.insert(site.clone(), base.enum_scope());
                *roots.last_mut().unwrap() = Some(site);
            }
        }
        Ok(scopes)
    }

    fn enum_paths(
        &self,
        types: &declarations::Scope,
        reader: usize,
        scope: usize,
        path: String,
        names: &mut Vec<(String, Option<usize>)>,
    ) {
        for name in self.exported_names(scope) {
            let mut choices = self.origins(scope, name, reader);
            let first = choices.next().and_then(|o| types.owner(&o.key));
            let second = choices.next();
            if second.is_some() || first.is_some() {
                let owner = first.filter(|_| second.is_none());
                names.push((format!("{path}::{name}"), owner));
            }
        }
        for (name, &(child, exported)) in &self.scopes[scope].children {
            if exported {
                self.enum_paths(types, reader, child, format!("{path}::{name}"), names);
            }
        }
    }
}
