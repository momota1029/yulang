//! §2.4, §4.6. A transparent alias of a module. It names no value and has
//! no position in the declaration stream, so its exports have own keys.
use super::super::aliases::{self, Aliases, Binding, Frame, Target};
use super::*;
use std::collections::hash_map::Entry;

const MARK: char = '=';

/// Whether the key of an export denotes a transparent alias.
pub(super) fn is_key(key: &str) -> bool {
    key.starts_with(MARK)
}

impl Loader<'_> {
    pub(super) fn type_alias(&mut self, id: usize, node: &Node) -> Result<(), Diagnostic> {
        let name = identifier(node)?;
        let link = &mut *self.link;
        if !link.scopes[id].types.insert(name.clone()) {
            return Err(error(node, Cause::Duplicate(name)));
        }
        link.type_alias_names.insert(name.clone());
        if let Some(wide) = reexports::visibility(node) {
            let key = format!("{MARK}{}", link.exported_types.len());
            link.exported_types.push((id, name.clone()));
            link.export_type(id, name, key, wide);
        }
        Ok(())
    }
}

impl Link {
    fn exported_type(&self, key: &str) -> Option<&Target> {
        self.exported_types
            .get(key.strip_prefix(MARK)?.parse::<usize>().ok()?)
    }

    // The exports of a module share one table.
    pub(super) fn check_exported_types(&self, id: usize, root: &Node) -> Result<(), Diagnostic> {
        for (owner, name) in &self.exported_types {
            if *owner == id
                && let Some(&i) = self.scopes[id].exported.get(name)
            {
                let mut site = self.items[i].clone();
                for decl in statements(root).filter(aliases::declaration) {
                    if identifier(&decl)? == *name
                        && decl.text_range().start() > site.text_range().start()
                    {
                        site = decl;
                    }
                }
                return Err(error(&site, Cause::Duplicate(name.clone())));
            }
        }
        Ok(())
    }

    pub(super) fn collect_type_aliases(&self) -> Result<(Aliases, Vec<Node>), Diagnostic> {
        let mut frames: Vec<Frame> = Vec::with_capacity(self.scopes.len());
        for (id, scope) in self.scopes.iter().enumerate() {
            let mut frame = Frame {
                parent: scope.parent,
                ..Frame::default()
            };
            if let Some(root) = &scope.type_scope_root {
                frame.items = statements(root).collect();
                if scope.imports.has_named() {
                    for decl in frame.items.iter().filter(|n| aliases::declaration(n)) {
                        let name = identifier(decl)?;
                        if scope.imports.conflicts(&name) {
                            return Err(self.locate(decl, error(decl, Cause::Duplicate(name))));
                        }
                    }
                }
                self.imported_types(scope, root, &mut frame.names);
                for (name, &(child, _)) in &scope.children {
                    self.type_paths(id, child, name.clone(), &mut frame.names);
                }
            }
            // A nearer module hides the paths through an outer one.
            let mut outer = scope.parent;
            while let Some(i) = outer {
                for name in frames[i].names.keys() {
                    if let Some((head, _)) = name.split_once("::")
                        && scope.children.contains_key(head)
                    {
                        frame.names.entry(name.clone()).or_insert(None);
                    }
                }
                outer = frames[i].parent;
            }
            frames.push(frame);
        }
        let linked = aliases::collect_frames(&frames, true).map_err(|(i, e)| {
            match &self.scopes[i].type_scope_root {
                Some(root) => self.locate(root, e),
                None => e,
            }
        })?;
        let roots = self.scopes.iter().map(|scope| &scope.type_scope_root);
        let by_root = roots
            .zip(linked.scopes)
            .filter_map(|(root, aliases)| Some((root.clone()?, aliases)))
            .collect();
        let aliases = Aliases::scoped(by_root, linked.templates, |body, e| self.locate(body, e))?;
        Ok((aliases, linked.records))
    }

    /// Find the structures that the right-hand sides name. An alias has no
    /// position, so its module alone determines the scope.
    pub(super) fn link_alias_types(&mut self) -> Result<(), Diagnostic> {
        let has_structures = !self.structures.is_empty();
        if !has_structures && !self.scopes.iter().any(|s| s.children.contains_key("std")) {
            return Ok(());
        }
        let mut found = Vec::new();
        for (owner, scope) in self.scopes.iter().enumerate() {
            if scope.types.is_empty() {
                continue;
            }
            let shadows_std = self.lexical_module(owner, "std").is_some();
            if !has_structures && !shadows_std {
                continue;
            }
            for decl in scope.type_scope_root.iter().flat_map(statements) {
                if !aliases::declaration(&decl) {
                    continue;
                }
                for ty in decl.descendants().filter(|n| n.kind() == K::TypeExpression) {
                    // Alias declarations have no initializer position.
                    // Remember the same lexical choice as resolve_annotation
                    // before the RHS is opened from another module.
                    if shadows_std
                        && aliases::has_path(&ty)
                        && identifier(&ty).is_ok_and(|name| name == "std")
                    {
                        self.shadowed_std_types.insert(ty.clone());
                    } else if !has_structures {
                        continue;
                    }
                    let annotation = self
                        .alias_structure(owner, &ty)
                        .map_err(|e| self.locate(&ty, e))?;
                    found.extend(annotation.map(|a| (ty, a)));
                }
            }
        }
        Rc::make_mut(&mut self.annotations).extend(found);
        Ok(())
    }

    /// The structure that a type without a position names in a module.
    pub(super) fn alias_structure(
        &self,
        owner: usize,
        ty: &Node,
    ) -> Result<Option<StructureAnnotation>, Diagnostic> {
        let Ok(name) = identifier(ty) else {
            return Ok(None);
        };
        if self.type_aliases.contains_at(ty, &name) {
            return Ok(None);
        }
        let mut parts = ty.children().peekable();
        let path: Vec<_> =
            std::iter::from_fn(|| parts.next_if(|n| n.kind() == K::TypePathTail)).collect();
        let scope = PathScope {
            link: self,
            owner,
            position: None,
        };
        let key = if path.is_empty() {
            if self.names_enum(owner, &name, ty) || self.names_error(&name, ty) {
                return Ok(None);
            }
            self.nominal_key(owner, &name, ty)?.map(str::to_owned)
        } else if scope.has_module(&name) {
            Some(scope.path_origin(ty, &path)?.key)
        } else {
            None
        };
        let Some(key) = key else {
            return Ok(None);
        };
        Ok(self.type_for_key(ty, parts, &key, false)?.0)
    }

    fn nominal_key(
        &self,
        owner: usize,
        name: &str,
        site: &Node,
    ) -> Result<Option<&str>, Diagnostic> {
        let mut scope = Some(owner);
        while let Some(i) = scope {
            let frame = &self.scopes[i];
            if let Some(local) = frame.local.get(name).and_then(|ids| ids.last()) {
                return Ok(Some(&local.key));
            }
            if let Some(key) = frame.imports.lookup(name, site)?
                && !is_key(key)
            {
                return Ok(Some(key));
            }
            scope = frame.parent;
        }
        Ok(None)
    }

    fn imported_types(
        &self,
        scope: &Scope,
        root: &Node,
        names: &mut HashMap<String, Option<Binding<Target>>>,
    ) {
        for spelled in scope.imports.spellings() {
            let (name, effect) = effects::spelling(spelled);
            let target = match scope.imports.lookup(spelled, root) {
                Ok(Some(key)) => match self.exported_type(key) {
                    Some(target) => Some(Binding::Alias(target.clone())),
                    None if self.structures.contains_key(key) => Some(Binding::Nominal),
                    // Other nominal types hide an alias. A value does not.
                    None if self.enums.contains_key(key)
                        || self.effects.get(key).is_some_and(|e| e.error)
                        || key == super::super::prelude::REFERENCE_KEY =>
                    {
                        None
                    }
                    None => continue,
                },
                Ok(None) => continue,
                // A parent alias cannot erase an ambiguity here.
                Err(_) if !effect => None,
                Err(_) => continue,
            };
            // An error keeps its name apart from the other exports.
            match names.entry(name.to_owned()) {
                Entry::Vacant(entry) => {
                    entry.insert(target);
                }
                Entry::Occupied(mut entry) => *entry.get_mut() = None,
            }
        }
    }

    fn type_paths(
        &self,
        reader: usize,
        scope: usize,
        path: String,
        names: &mut HashMap<String, Option<Binding<Target>>>,
    ) {
        for name in self.exported_names(scope) {
            let mut origins = self.origins(scope, name, reader);
            let Some(first) = origins.next() else {
                continue;
            };
            let target = if let Some(alias) = self.exported_type(&first.key) {
                Binding::Alias(alias.clone())
            } else if self.structures.contains_key(&first.key) {
                Binding::Nominal
            } else {
                continue;
            };
            names.insert(
                format!("{path}::{name}"),
                origins.next().is_none().then_some(target),
            );
        }
        for (name, &(child, exported)) in &self.scopes[scope].children {
            if exported {
                self.type_paths(reader, child, format!("{path}::{name}"), names);
            }
        }
    }
}

fn statements(root: &Node) -> impl Iterator<Item = Node> {
    root.children().filter_map(|node| {
        if node.kind() == K::Statement {
            node.first_child()
        } else {
            Some(node)
        }
    })
}
