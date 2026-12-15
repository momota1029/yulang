//! §2.4. Keys refer to declarations, including for named imports and
//! overlapping globs. Only lookup reports ambiguity between distinct keys.
use super::super::{binders, prelude::Module, script::exports};
use super::*;

#[derive(Default)]
pub(in super::super) struct Imports {
    explicit: HashMap<String, String>,
    opened: HashMap<String, Option<String>>,
}

impl Imports {
    pub(super) fn open(&mut self, lib: &Prelude, name: String, key: String) {
        let implicit = lib.exports.opens_constructor(&name);
        let candidate = self.opened.entry(name).or_insert_with(|| Some(key.clone()));
        if implicit || candidate.as_ref() != Some(&key) {
            *candidate = None;
        }
    }

    pub(super) fn bind(
        &mut self,
        site: &Node,
        alias: String,
        key: String,
    ) -> Result<(), Diagnostic> {
        if let Some(prev) = self.explicit.get(&alias) {
            if *prev != key {
                return Err(error(site, Cause::Duplicate(alias)));
            }
        } else {
            self.explicit.insert(alias, key);
        }
        Ok(())
    }

    pub(in super::super) fn lookup(
        &self,
        name: &str,
        site: &Node,
    ) -> Result<Option<&str>, Diagnostic> {
        if let Some(key) = self.explicit.get(name) {
            return Ok(Some(key));
        }
        match self.opened.get(name) {
            Some(None) => Err(error(site, Cause::Ambiguous(name.into()))),
            other => Ok(other.and_then(|k| k.as_deref())),
        }
    }

    pub(in super::super) fn has_named(&self) -> bool {
        !self.explicit.is_empty()
    }

    pub(in super::super) fn named(&self, name: &str) -> Option<&str> {
        self.explicit.get(name).map(String::as_str)
    }

    pub(in super::super) fn conflicts(&self, name: &str) -> bool {
        self.explicit.contains_key(name)
    }

    // Derive the names from the bundled Yulang module, including private
    // helpers only in its defining environment. Do not load the executable
    // bodies until the driver has installed the modules they depend on.
    pub(in super::super) fn library(
        &mut self,
        lib: &Prelude,
        node: &Node,
    ) -> Result<Option<&'static str>, Diagnostic> {
        let tree = one(node, K::UseTree)?;
        let mut parts = tree.children();
        let Some(path) = parts.next().filter(|n| n.kind() == K::UsePath) else {
            return Ok(None);
        };
        if path.first_child().is_some() {
            return Ok(None);
        }
        let mut names: Vec<_> = tokens(&path)
            .filter(|t| t.kind() == K::Identifier)
            .map(|t| t.text().to_owned())
            .collect();
        let end = parts.next();
        if parts.next().is_some() {
            return Ok(None);
        }
        let glob = end.as_ref().is_some_and(|n| n.kind() == K::UseGlob);
        let single = if glob || end.as_ref().is_some_and(|n| n.kind() == K::UseGroup) {
            None
        } else {
            names.pop()
        };
        let Some((path, module)) = Module::values(&names.join("::")) else {
            return Ok(None);
        };
        if tokens(node).any(|t| matches!(t.kind(), K::PubKw | K::OurKw)) {
            return Err(unsupported(node));
        }
        let mut keys = HashMap::new();
        let source = lib.bundled(module)?;
        for (name, _) in operation_exports(&source)? {
            keys.insert(name.clone(), format!("{path}::{name}"));
        }
        for item in source.children().filter(exports::public) {
            let pat = item
                .first_child()
                .and_then(|h| h.first_child())
                .ok_or_else(|| unsupported(&item))?;
            for name in binders::names(&pat)? {
                let key = format!("{path}::{name}");
                keys.insert(name, key);
            }
        }
        self.select(lib, node, keys, single, end)?;
        Ok(Some(path))
    }

    pub(super) fn select(
        &mut self,
        lib: &Prelude,
        node: &Node,
        mut keys: HashMap<String, String>,
        single: Option<String>,
        end: Option<Node>,
    ) -> Result<(), Diagnostic> {
        let mut named = |name: String, alias: Option<Node>| {
            let key = keys
                .get(&name)
                .cloned()
                .ok_or_else(|| error(node, Cause::Unknown(name.clone())))?;
            let alias = match alias {
                None => name,
                Some(a) if a.kind() == K::UseAlias => identifier(&a)?,
                Some(a) => return Err(unsupported(&a)),
            };
            self.bind(node, alias, key)
        };
        if let Some(name) = single {
            named(name, end)?;
        } else if let Some(group) = end {
            if group.kind() == K::UseGlob {
                for excluded in group.children() {
                    if excluded.kind() != K::UseExclusion || excluded.first_child().is_some() {
                        return Err(unsupported(&excluded));
                    }
                    keys.remove(&identifier(&excluded)?);
                }
                for (name, key) in keys {
                    self.open(lib, name, key);
                }
            } else {
                for item in group.children() {
                    let mut parts = item.children();
                    let name = parts
                        .next()
                        .filter(|n| {
                            n.kind() == K::UsePath
                                && n.first_child().is_none()
                                && tokens(n).count() == 1
                        })
                        .ok_or_else(|| unsupported(&item))?;
                    named(identifier(&name)?, parts.next())?;
                    if parts.next().is_some() {
                        return Err(unsupported(&item));
                    }
                }
            }
        }
        Ok(())
    }
}

// Keep the operation's original parent. Only public signatures of the
// re-exported act introduce operations, never its private helper bodies.
pub(in super::super) fn operation_exports(
    source: &Node,
) -> Result<Vec<(String, Node)>, Diagnostic> {
    use super::super::{acts, children, declarations};
    let mut ops = Vec::new();
    for item in source
        .children()
        .filter(|n| n.kind() == K::UseDeclaration && tokens(n).any(|t| t.kind() == K::PubKw))
    {
        let name = declarations::glob(&item)?;
        for act in source.children().filter(|n| n.kind() == K::ActDeclaration) {
            let [head, block] = children(&act, [K::TypeExpression, K::IndentedStatementBlock])?;
            if identifier(&head)? != name {
                continue;
            }
            for stmt in acts::statements(&block) {
                let binding = one(&stmt, K::BindingStatement)?;
                if exports::public(&binding)
                    && let (pat, None) = acts::member_parts(&binding, &[K::PubKw, K::OurKw])?
                {
                    let id = pat.first_child().ok_or_else(|| unsupported(&pat))?;
                    ops.push((identifier(&id)?, head.clone()));
                }
            }
        }
    }
    Ok(ops)
}
