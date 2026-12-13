//! §2.1 and §3b. A module publishes each key at most once. Within
//! one product pattern even private keys must be distinct. The two
//! checks have different lifetimes. See Fresh.Binders.
use super::{Cause, Diagnostic, K, Node, error, identifier, tokens};
use std::collections::HashSet;

pub(super) fn exports(root: &Node) -> Result<(), Diagnostic> {
    let mut public = HashSet::new();
    for item in root.children().filter(|n| n.kind() == K::BindingStatement) {
        let Some(header) = item.first_child() else {
            continue;
        };
        if matches!(
            tokens(&header).next().map(|t| t.kind()),
            Some(K::PubKw | K::OurKw)
        ) && let Some(pat) = header.first_child()
        {
            collect(&pat, &mut public)?;
        }
    }
    Ok(())
}

pub(super) fn distinct(pat: &Node) -> Result<(), Diagnostic> {
    names(pat).map(drop)
}

pub(super) fn names(pat: &Node) -> Result<HashSet<String>, Diagnostic> {
    let mut bound = HashSet::new();
    collect(pat, &mut bound)?;
    Ok(bound)
}

fn collect(node: &Node, seen: &mut HashSet<String>) -> Result<(), Diagnostic> {
    match node.kind() {
        K::Pattern => {
            // Tails are formal parameters or annotations. They never
            // introduce names in the enclosing scope.
            if let Some(head) = node.first_child() {
                collect(&head, seen)?;
            }
        }
        K::ParenthesizedPattern | K::RecordPattern | K::RecordPatternSpreadItem => {
            for child in node.children() {
                collect(&child, seen)?;
            }
        }
        K::IdentifierPattern | K::RecordPatternField => {
            if let Some(sub) = node.children().find(|n| n.kind() == K::Pattern) {
                return collect(&sub, seen);
            }
            let name = match tokens(node).next() {
                Some(t) if t.kind() == K::SigilIdentifier => t.text().to_owned(),
                _ => identifier(node)?,
            };
            if name != "_" && !seen.insert(name.clone()) {
                return Err(error(node, Cause::Duplicate(name)));
            }
        }
        _ => {}
    }
    Ok(())
}
