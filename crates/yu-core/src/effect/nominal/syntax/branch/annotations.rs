//! §4.2 and §6.5. Route a list demand to its construction before
//! lowering any reads. A bare [] and unannotated aliases of it remain
//! schemes. A call which returns [] still owns a single shared target.
use super::super::{declarations::Scope, identifier, tokens};
use super::{Body, Cause, Diagnostic, K, Name, Node, error, one, unsupported};
use crate::{
    interval::Base,
    recursive::branch::{Error, Union},
};
use std::collections::HashMap;

#[derive(Clone, Copy)]
pub(super) enum Annotation {
    Scalar(Union),
    List(Union),
}

impl Annotation {
    pub(super) fn read(scope: &Scope, node: &Node) -> Result<Self, Diagnostic> {
        let ty = one(node, K::TypeExpression)?;
        if ty.children().next().is_none() {
            return scalar(scope, &ty).map(Self::Scalar);
        }
        if nominal(scope, &ty)? != "list" {
            return Err(unsupported(&ty));
        }
        let arg = one(&one(&ty, K::TypeApplyArgument)?, K::TypeExpression)?;
        scalar(scope, &arg).map(Self::List)
    }
}

pub(super) fn inconsistent(site: &Node) -> Diagnostic {
    error(site, Cause::Branch(Error::Inconsistent))
}

/// Only files with explicit list annotations need the alias index.
/// The map holds direct origins, so even long alias chains take one
/// lookup per reference. Resolve each RHS before shadowing its name.
pub(super) fn route(lines: &mut [(Name, String, Body)]) -> Result<(), Diagnostic> {
    let mut origins: HashMap<&str, usize> = HashMap::new();
    let mut targets = vec![None; lines.len()];
    for (i, (initial, name, body)) in lines.iter().enumerate() {
        let Body::Value(rhs, ann) = body else {
            origins.remove(name.as_str());
            continue;
        };
        let mut origin = if let Ok(id) = one(rhs, K::IdentifierExpression) {
            origins.get(identifier(&id)?.as_str()).copied()
        } else {
            matches!(initial, Name::Later(_)).then_some(i)
        };
        if let Some(Annotation::List(ty)) = ann {
            // A concrete use of a generalized [] gets its own instance.
            let slot = origin.get_or_insert(i);
            if targets[*slot].replace(*ty).is_some_and(|old| old != *ty) {
                return Err(inconsistent(rhs));
            }
        }
        if let Some(slot) = origin {
            origins.insert(name, slot);
        } else {
            origins.remove(name.as_str());
        }
    }
    for ((_, _, body), target) in lines.iter_mut().zip(targets) {
        if let (Body::Value(_, ann @ None), Some(ty)) = (body, target) {
            *ann = Some(Annotation::List(ty));
        }
    }
    Ok(())
}

fn scalar(scope: &Scope, node: &Node) -> Result<Union, Diagnostic> {
    if node.children().next().is_some() {
        return Err(unsupported(node));
    }
    match nominal(scope, node)?.as_str() {
        "never" => Ok(Union::NEVER),
        name => Base::from_name(name)
            .map(Union::atom)
            .ok_or_else(|| unsupported(node)),
    }
}

pub(super) fn nominal(scope: &Scope, node: &Node) -> Result<String, Diagnostic> {
    if !tokens(node).map(|t| t.kind()).eq([K::Identifier]) {
        return Err(unsupported(node));
    }
    let name = identifier(node)?;
    let target = scope.aliases.canonical_at(node, &name);
    if target == name && scope.declared_type(&name) {
        return Err(unsupported(node));
    }
    Ok(target.to_owned())
}
