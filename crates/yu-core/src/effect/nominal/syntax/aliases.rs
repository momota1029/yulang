//! §4.6. Resolve primitive aliases once per compilation unit. The edge
//! for "type a = b" goes from b to a (TypeAlias.same). No declaration
//! creates a value slot, and no lookup walks a chain.
use super::{Cause, Diagnostic, K, Node, error, identifier, one, tokens, unsupported};
use crate::interval::Base;
use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

#[derive(Clone, Default)]
pub(super) struct Aliases(Arc<HashMap<String, &'static str>>);

// Unit is the empty product, not a scalar register kind.
fn builtin(name: &str) -> Option<&'static str> {
    if name == "unit" {
        Some("unit")
    } else {
        Base::from_name(name).map(Base::name)
    }
}

fn empty_tuple(ty: &Node) -> bool {
    tokens(ty).next().is_none()
        && one(ty, K::ParenthesizedTypeGroup).is_ok_and(|g| super::acts::empty_call(&g).is_ok())
}

fn ungroup_source(mut ty: Node) -> Node {
    while tokens(&ty).next().is_none()
        && let Ok(group) = one(&ty, K::ParenthesizedTypeGroup)
        && !tokens(&group).any(|t| t.kind() == K::Comma)
        && let Ok(inner) = one(&group, K::TypeExpression)
    {
        ty = inner;
    }
    ty
}

pub(super) fn declaration(n: &Node) -> bool {
    n.kind() == K::TypeDeclaration && n.children().any(|t| t.kind() == K::TypeExpression)
}

impl Aliases {
    pub fn collect(root: &Node) -> Result<Self, Diagnostic> {
        let mut names = HashSet::new();
        let mut edges = Vec::new();
        for decl in root.children().filter(declaration) {
            let name = identifier(&decl)?;
            let ty = one(&decl, K::TypeExpression)?;
            let rhs = ungroup_source(ty.clone());
            let source = if empty_tuple(&rhs) {
                "unit".into()
            } else if rhs.first_child().is_none()
                && tokens(&rhs).map(|t| t.kind()).eq([K::Identifier])
            {
                identifier(&rhs)?
            } else {
                return Err(unsupported(&decl));
            };
            if builtin(&name).is_some() {
                return Err(unsupported(&decl));
            }
            if !names.insert(name.clone()) {
                return Err(error(&decl, Cause::Duplicate(name)));
            }
            edges.push((source, name, ty));
        }
        if edges.is_empty() {
            return Ok(Self::default());
        }
        for decl in root.children().filter(|n| {
            matches!(
                n.kind(),
                K::EnumDeclaration | K::StructDeclaration | K::ActDeclaration | K::TypeDeclaration
            ) && !declaration(n)
        }) {
            let name = if decl.kind() == K::ActDeclaration {
                identifier(&decl.first_child().ok_or_else(|| unsupported(&decl))?)?
            } else {
                identifier(&decl)?
            };
            if names.contains(&name) {
                return Err(error(&decl, Cause::Duplicate(name)));
            }
            if builtin(&name).is_some() {
                return Err(unsupported(&decl));
            }
        }

        let mut users: HashMap<&str, Vec<&str>> = HashMap::new();
        let mut todo = Vec::new();
        for (source, alias, _) in &edges {
            if let Some(primitive) = builtin(source) {
                todo.push((alias.as_str(), primitive));
            } else {
                users.entry(source).or_default().push(alias);
            }
        }
        // Every alias has one predecessor, hence only one work item.
        // Unreachable cycles never enter the work list.
        let mut table = HashMap::with_capacity(names.len());
        while let Some((name, base)) = todo.pop() {
            table.insert(name.to_owned(), base);
            if let Some(children) = users.remove(name) {
                todo.extend(children.into_iter().map(|id| (id, base)));
            }
        }
        if let Some((_, _, ty)) = edges
            .iter()
            .find(|(_, alias, _)| !table.contains_key(alias))
        {
            // Recursive and nonprimitive right hand sides require the
            // general type elaborator. Never treat them as nominal heads.
            return Err(unsupported(ty));
        }
        Ok(Self(Arc::new(table)))
    }

    pub fn canonical<'a>(&self, name: &'a str) -> &'a str {
        self.0.get(name).copied().unwrap_or(name)
    }

    pub fn unit(&self, ty: &Node) -> bool {
        empty_tuple(ty)
            || (ty.first_child().is_none()
                && tokens(ty).map(|t| t.kind()).eq([K::Identifier])
                && identifier(ty).is_ok_and(|name| self.canonical(&name) == "unit"))
    }

    pub fn primitive(&self, name: &str) -> Option<Base> {
        Base::from_name(self.canonical(name))
    }
}
