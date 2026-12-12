use super::{Cause, Diagnostic, K, Node, children, error, identifier, one, tokens, unsupported};
use crate::effect::nominal::{Decl, Key};
use std::collections::HashMap;

#[derive(Default)]
pub(super) struct Scope {
    types: Vec<Definition>,
    owners: HashMap<String, usize>,
    open: HashMap<String, Key>,
}

struct Definition {
    arity: usize,
    layout: Vec<Option<usize>>,
    tags: HashMap<String, usize>,
}

impl Scope {
    pub(super) fn declare(&mut self, node: &Node) -> Result<(), Diagnostic> {
        let name = identifier(node)?;
        if self.owners.contains_key(&name) {
            return Err(error(node, Cause::Duplicate(name)));
        }
        let mut params = HashMap::new();
        let mut layout = Vec::new();
        let mut tags = HashMap::new();
        for child in node.children() {
            match child.kind() {
                K::DeclarationTypeParameterList => {
                    if child.children().next().is_some() {
                        return Err(unsupported(&child));
                    }
                    for t in tokens(&child) {
                        if t.kind() != K::SigilIdentifier {
                            return Err(unsupported(&child));
                        }
                        if params.insert(t.text().to_owned(), params.len()).is_some() {
                            return Err(error(&child, Cause::Duplicate(t.text().to_owned())));
                        }
                    }
                }
                K::EnumVariant => {
                    let tag = identifier(&child)?;
                    if tags.insert(tag.clone(), layout.len()).is_some() {
                        return Err(error(&child, Cause::Duplicate(tag)));
                    }
                    if tokens(&child).any(|t| t.kind() != K::Identifier) {
                        return Err(unsupported(&child));
                    }
                    let field = if child.children().next().is_none() {
                        None
                    } else {
                        let ty = one(&child, K::TypeExpression)?;
                        let mut parts = tokens(&ty);
                        let t = parts.next().ok_or_else(|| unsupported(&ty))?;
                        if t.kind() != K::SigilIdentifier
                            || parts.next().is_some()
                            || ty.children().next().is_some()
                        {
                            return Err(unsupported(&ty));
                        }
                        Some(
                            *params
                                .get(t.text())
                                .ok_or_else(|| error(&ty, Cause::Unknown(t.text().to_owned())))?,
                        )
                    };
                    layout.push(field);
                }
                _ => return Err(unsupported(&child)),
            }
        }
        if layout.is_empty() {
            return Err(unsupported(node));
        }
        self.owners.insert(name, self.types.len());
        self.types.push(Definition {
            arity: params.len(),
            layout,
            tags,
        });
        Ok(())
    }

    // The prelude re-exports the two standard enums (spec §4.1). The
    // declaration itself can appear in the input when checking the library.
    pub(super) fn prelude(&mut self, root: &Node) -> Result<(), Diagnostic> {
        for (name, arity, variants) in [
            ("opt", 1, [("nil", None), ("just", Some(0))]),
            ("result", 2, [("ok", Some(0)), ("err", Some(1))]),
        ] {
            let owner = if let Some(&i) = self.owners.get(name) {
                let def = &self.types[i];
                if def.arity != arity
                    || def.layout.len() != variants.len()
                    || variants
                        .iter()
                        .any(|(tag, p)| def.tags.get(*tag).map(|&i| def.layout[i]) != Some(*p))
                {
                    return Err(unsupported(root));
                }
                i
            } else {
                let owner = self.types.len();
                self.owners.insert(name.into(), owner);
                self.types.push(Definition {
                    arity,
                    layout: variants.map(|(_, p)| p).into(),
                    tags: variants
                        .iter()
                        .enumerate()
                        .map(|(i, (tag, _))| (tag.to_string(), i))
                        .collect(),
                });
                owner
            };
            self.expose(owner, root)?;
        }
        Ok(())
    }

    pub(super) fn import(&mut self, node: &Node) -> Result<(), Diagnostic> {
        let tree = one(node, K::UseTree)?;
        let [path, glob] = children(&tree, [K::UsePath, K::UseGlob])?;
        if glob.children().next().is_some() || path.children().next().is_some() {
            return Err(unsupported(node));
        }
        let name = identifier(&path)?;
        let i = *self
            .owners
            .get(&name)
            .ok_or_else(|| error(&path, Cause::Unknown(name)))?;
        self.expose(i, node)
    }

    fn expose(&mut self, owner: usize, node: &Node) -> Result<(), Diagnostic> {
        // Report the first conflict in declaration order, independently
        // of the hash iteration order.
        let mut conflict: Option<(usize, &String)> = None;
        for (name, &tag) in &self.types[owner].tags {
            let key = Key { owner, tag };
            if let Some(prev) = self.open.insert(name.clone(), key)
                && prev != key
                && conflict.is_none_or(|(first, _)| tag < first)
            {
                conflict = Some((tag, name));
            }
        }
        match conflict {
            Some((_, name)) => Err(error(node, Cause::Duplicate(name.clone()))),
            None => Ok(()),
        }
    }

    pub(super) fn resolve(
        &self,
        base: &Node,
        tail: Option<&Node>,
    ) -> Result<Option<Key>, Diagnostic> {
        let name = identifier(base)?;
        let Some(tail) = tail else {
            return Ok(self.open.get(&name).copied());
        };
        let owner = *self
            .owners
            .get(&name)
            .ok_or_else(|| error(base, Cause::Unknown(name)))?;
        let variant = identifier(tail)?;
        let tag = *self.types[owner]
            .tags
            .get(&variant)
            .ok_or_else(|| error(tail, Cause::Unknown(variant)))?;
        Ok(Some(Key { owner, tag }))
    }

    pub(super) fn count(&self, owner: usize) -> usize {
        self.types[owner].layout.len()
    }
    pub(super) fn unary(&self, key: Key) -> bool {
        self.types[key.owner].layout[key.tag].is_some()
    }

    pub(super) fn qualified(&self, key: Key) -> Option<String> {
        let (name, _) = self.owners.iter().find(|(_, id)| **id == key.owner)?;
        let (variant, _) = self.types[key.owner]
            .tags
            .iter()
            .find(|(_, id)| **id == key.tag)?;
        Some(format!("{name}::{variant}"))
    }

    pub(super) fn take_decl(&mut self, owner: usize) -> Decl {
        let def = &mut self.types[owner];
        Decl {
            owner,
            arity: def.arity,
            layout: std::mem::take(&mut def.layout),
        }
    }
}
