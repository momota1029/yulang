//! Bundled definitions have no user file or navigation offset. Preserve
//! their real declaration keys without inventing file ids for the LSP.
use super::*;
use syntax::{
    modules::{self, At, Imports},
    prelude::{Module, ScriptModule},
};

#[derive(Default)]
pub(super) struct Index {
    declarations: HashMap<String, String>,
    uses: HashMap<(usize, usize), String>,
}

impl Analysis {
    #[doc(hidden)]
    pub fn standard_hover(&self, file: usize, start: usize) -> Option<&str> {
        let key = self.standard.uses.get(&(file, start))?;
        self.standard.declarations.get(key).map(String::as_str)
    }
}

fn header(item: &Node) -> Option<String> {
    if !super::super::exports::public(item) {
        return None;
    }
    Some(
        item.first_child()?
            .to_string()
            .trim()
            .trim_end_matches('=')
            .trim_end()
            .to_owned(),
    )
}

impl Index {
    pub(super) fn declare(&mut self, key: String, program: ScriptModule, item: &Node) {
        if let Some(header) = header(item) {
            let Some((path, _)) = ScriptModule::MODULES.iter().find(|(_, m)| *m == program) else {
                return;
            };
            self.declarations.insert(key, format!("{path}\n{header}"));
        }
    }

    pub(super) fn record(&mut self, lib: &Prelude, file: usize, start: usize, key: String) {
        if !self.declarations.contains_key(&key) {
            let Some((path, name)) = key.rsplit_once("::") else {
                return;
            };
            let Some((_, module)) = Module::values(path) else {
                return;
            };
            let Ok(root) = lib.bundled(module) else {
                return;
            };
            let Some(signature) = root.children().find_map(|item| {
                let header = header(&item)?;
                let pattern = item.first_child()?.first_child()?;
                syntax::binders::names(&pattern)
                    .ok()?
                    .contains(name)
                    .then_some(header)
            }) else {
                return;
            };
            self.declarations
                .insert(key.clone(), format!("{path}\n{signature}"));
        }
        self.uses.insert((file, start), key);
    }

    pub(super) fn inferred(&mut self, driver: &Driver<'_>) {
        let used: HashSet<_> = self.uses.values().collect();
        self.declarations.retain(|key, _| used.contains(key));
        for (key, header) in &mut self.declarations {
            if let Some(value) = driver.linked_value(key)
                && let Some(scheme) = driver
                    .stored
                    .original(key, value)
                    .and_then(|s| driver.stored.public(s.clone()))
            {
                header.push('\n');
                header.push_str(&scheme.to_string());
            }
        }
    }
}

pub(super) fn unqualified(
    lib: &Prelude,
    imports: &Imports,
    name: &str,
    site: &Node,
) -> Option<String> {
    match imports.lookup(name, site).ok()? {
        Some(key) => Some(key.to_owned()),
        None => modules::implicit_values(lib).ok()?.get(name).cloned(),
    }
}

pub(super) fn qualified(at: At<'_>, head: &Node, tails: &[Node]) -> Option<String> {
    let (last, rest) = tails.split_last()?;
    let mut path = syntax::identifier(head).ok()?;
    if path != "std" || at.has_module(&path) {
        return None;
    }
    for segment in rest {
        path.push_str("::");
        path.push_str(&syntax::identifier(segment).ok()?);
    }
    let (owner, _) = Module::values(&path)?;
    Some(format!("{owner}::{}", syntax::identifier(last).ok()?))
}

// Read the actual path containing the speculative token. A literal
// "std::int::" inside a string or comment is not a namespace query.
pub(super) fn members(lib: &Prelude, raw: &Node, start: usize) -> Option<Vec<String>> {
    let tok = raw
        .token_at_offset(rowan::TextSize::try_from(start).ok()?)
        .right_biased()?;
    if tok.kind() != K::Identifier || usize::from(tok.text_range().start()) != start {
        return None;
    }
    let leaf = tok.parent()?;
    let in_use = leaf.kind() == K::UsePath;
    let path = if in_use {
        tokens(&leaf)
            .take_while(|t| *t != tok)
            .filter(|t| t.kind() == K::Identifier)
            .map(|t| t.text().to_owned())
            .collect::<Vec<_>>()
            .join("::")
    } else if leaf.kind() == K::PathTail {
        let mut names = Vec::new();
        let mut prev = leaf.prev_sibling()?;
        while prev.kind() == K::PathTail {
            names.push(syntax::identifier(&prev).ok()?);
            prev = prev.prev_sibling()?;
        }
        if prev.kind() != K::IdentifierExpression {
            return None;
        }
        names.push(syntax::identifier(&prev).ok()?);
        names.reverse();
        names.join("::")
    } else {
        return None;
    };
    if path.split("::").next() != Some("std")
        || leaf.ancestors().any(|block| {
            block.children().any(|n| {
                n.kind() == K::ModDeclaration && syntax::identifier(&n).as_deref() == Ok("std")
            })
        })
    {
        return None;
    }
    let mut names = std::collections::BTreeSet::new();
    if let Some((owner, module)) = Module::values(&path) {
        names.extend(modules::library_keys(lib, owner, module).ok()?.into_keys());
    }
    let prefix = format!("{path}::");
    let mut add_module = |p: &str| {
        if let Some(tail) = p.strip_prefix(&prefix) {
            names.insert(tail.split("::").next().unwrap().to_owned());
        }
    };
    for &p in Module::VALUE_PATHS {
        add_module(p);
    }
    if in_use {
        for &(p, _) in ScriptModule::MODULES {
            add_module(p);
        }
        for &(p, _) in syntax::prelude::Headers::MODULES {
            add_module(p);
        }
    }
    Some(names.into_iter().collect())
}
