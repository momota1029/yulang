//! §2.4. A public enum has one declaration key. Its short name and its
//! constructors are lexical. Neither is a value awaiting initialization.
use super::super::{declarations, prelude::Module};
use super::*;

impl Link {
    // Give actual modules precedence. A bare enum alias may only be
    // known after the ordinary imports have been installed.
    pub(super) fn can_open_enum(&self, owner: usize, site: &Node) -> bool {
        let owner = self.import_start(owner, site);
        file_import(site).is_none()
            && reexports::visibility(site).is_none()
            && declarations::glob(site).is_ok_and(|path| {
                path.split("::")
                    .next()
                    .is_some_and(|first| self.lexical_module(owner, first).is_none())
            })
    }

    pub(super) fn open_enum(
        &mut self,
        lib: &Prelude,
        owner: usize,
        site: &Node,
    ) -> Result<bool, Diagnostic> {
        let path = declarations::glob(site)?;
        let key = if path.contains("::") {
            path
        } else {
            let mut scope = Some(self.import_start(owner, site));
            loop {
                let Some(i) = scope else { return Ok(false) };
                let frame = &self.scopes[i];
                if frame.local.contains_key(&path) {
                    return Ok(false);
                }
                if let Some(key) = frame.imports.lookup(&path, site)? {
                    break key.to_owned();
                }
                scope = frame.parent;
            }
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

    pub(in super::super) fn enum_scopes(
        &self,
        types: &declarations::Scope,
    ) -> Result<HashMap<Node, declarations::Scope>, Diagnostic> {
        let mut scopes = HashMap::new();
        // Scopes are visited parent first. Build a table only at an
        // import boundary. Nested statements share the same definitions.
        let mut roots: Vec<Option<&Node>> = Vec::with_capacity(self.scopes.len());
        for frame in &self.scopes {
            let parent = frame.parent.and_then(|i| roots[i]);
            roots.push(parent);
            let Some(site) = &frame.type_scope_root else {
                continue;
            };
            let base = parent.and_then(|key| scopes.get(key)).unwrap_or(types);
            let mut local = None;
            for name in frame.imports.spellings() {
                let Ok(Some(key)) = frame.imports.lookup(name, site) else {
                    continue;
                };
                let Some(owner) = types.owner(key) else {
                    continue;
                };
                if frame.local.contains_key(name) {
                    continue;
                }
                local
                    .get_or_insert_with(|| base.enum_scope())
                    .import_enum_name(name, owner);
            }
            for key in &frame.enum_globs {
                let owner = types
                    .owner(key)
                    .ok_or_else(|| error(site, Cause::Unknown(key.clone())))?;
                local
                    .get_or_insert_with(|| base.enum_scope())
                    .open_enum(owner);
            }
            if let Some(local) = local {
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
}
