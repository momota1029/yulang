//! §2.1 and §3b. A module publishes each key at most once. Within
//! one product pattern even private keys must be distinct. The two
//! checks have different lifetimes. See Fresh.Binders.
use super::{Cause, Diagnostic, K, Node, error, identifier, spellings};
use std::collections::HashSet;

pub(super) fn exports(root: &Node) -> Result<(), Diagnostic> {
    let mut public = HashSet::new();
    for item in root.children().filter(|n| n.kind() == K::BindingStatement) {
        let Some(header) = item.first_child() else {
            continue;
        };
        if published(&header.green())
            && let Some(pat) = header.first_child()
        {
            extend(&pat, &mut public)?;
        }
    }
    Ok(())
}

/// §2.2. Whether other modules see what a binding header declares. Only an
/// operator can leave its keyword out, and it is then `our`.
pub(super) fn published(header: &rowan::GreenNodeData) -> bool {
    matches!(
        spellings(header).next(),
        Some((
            K::PubKw | K::OurKw | K::LazyKw | K::InfixKw | K::NullfixKw,
            _
        ))
    )
}

pub(super) fn distinct(pat: &Node) -> Result<(), Diagnostic> {
    names(pat).map(drop)
}

pub(super) fn spelling(node: &Node) -> Result<String, Diagnostic> {
    match spellings(&node.green()).next() {
        Some((K::SigilIdentifier, text)) => Ok(text.to_owned()),
        _ => identifier(node),
    }
}

pub(super) fn names(pat: &Node) -> Result<HashSet<String>, Diagnostic> {
    with_defaults(pat, |_, _| {})
}

/// A linked pattern needs each introducing site for export diagnostics.
/// Visit the same binders, in the same order, as the flat scope check.
pub(super) fn sites(pat: &Node) -> Result<Vec<Node>, Diagnostic> {
    let mut sites = Vec::new();
    collect::<false>(pat, &mut HashSet::new(), &mut |_, _| {}, &mut |n| {
        sites.push(n.clone());
    })?;
    Ok(sites)
}

// A default sees the bindings already introduced by this pattern,
// before the subpattern on its own field binds anything.
pub(super) fn with_defaults(
    pat: &Node,
    default: impl FnMut(&Node, &HashSet<String>),
) -> Result<HashSet<String>, Diagnostic> {
    let mut bound = HashSet::new();
    extend_with_defaults(pat, &mut bound, default)?;
    Ok(bound)
}

/// Continue one pattern path, retaining names from earlier siblings.
pub(super) fn extend_with_defaults(
    pat: &Node,
    seen: &mut HashSet<String>,
    mut default: impl FnMut(&Node, &HashSet<String>),
) -> Result<(), Diagnostic> {
    collect::<false>(pat, seen, &mut default, &mut |_| {})
}

pub(super) fn extend(pat: &Node, seen: &mut HashSet<String>) -> Result<(), Diagnostic> {
    extend_with_defaults(pat, seen, |_, _| {})
}

pub(super) fn arm_names(pat: &Node, seen: &mut HashSet<String>) -> Result<(), Diagnostic> {
    collect::<true>(pat, seen, &mut |_, _| {}, &mut |_| {})
}

fn collect<const ARM: bool>(
    node: &Node,
    seen: &mut HashSet<String>,
    default: &mut dyn FnMut(&Node, &HashSet<String>),
    bind: &mut dyn FnMut(&Node),
) -> Result<(), Diagnostic> {
    collect_path::<ARM>(node, seen, default, bind, false)
}

fn collect_path<const ARM: bool>(
    node: &Node,
    seen: &mut HashSet<String>,
    default: &mut dyn FnMut(&Node, &HashSet<String>),
    bind: &mut dyn FnMut(&Node),
    boolean_tests: bool,
) -> Result<(), Diagnostic> {
    match node.kind() {
        K::Pattern if ARM => {
            // Every alternative must bind the same names. Inspect only
            // the first alternative and the aliases on the disjunction.
            // In `owner::op payload, k` the path does not bind owner.
            let mut parts = node.children();
            let mut head = parts.next();
            for tail in parts {
                match tail.kind() {
                    K::PatternPathTail => head = None,
                    K::PatternCallTail | K::PatternMlApplicationTail => {
                        head = None;
                        for arg in tail.children() {
                            arm_names(&arg, seen)?;
                        }
                    }
                    K::PatternAliasTail => {
                        let id = identifier(&tail)?;
                        if id != "_" {
                            seen.insert(id);
                        }
                    }
                    _ => (),
                }
            }
            if let Some(h) = head {
                arm_names(&h, seen)?;
            }
        }
        K::Pattern => {
            let mut parts = node.children();
            if let Some(head) = parts.next() {
                // The first path summarizes an or-pattern's names.
                // In a tuple or scalar choice, plain true/false are
                // tests (as in the ordinary matcher), not introductions.
                // Do not change bare declaration names or field names.
                let tests = boolean_tests
                    || matches!(head.kind(), K::ParenthesizedPattern | K::IdentifierPattern)
                        && node
                            .green()
                            .children()
                            .filter_map(rowan::NodeOrToken::into_node)
                            .any(|n| n.kind() == K::PatternAlternationTail.into());
                collect_path::<ARM>(&head, seen, default, bind, tests)?;
            }
            // An alias adds a name to this pattern, unlike an annotation
            // or the arguments following a declaration's callable name.
            for alias in parts.filter(|part| part.kind() == K::PatternAliasTail) {
                let name = identifier(&alias)?;
                if name != "_" {
                    if !seen.insert(name) {
                        return Err(error(&alias, Cause::Duplicate(identifier(&alias)?)));
                    }
                    bind(&alias);
                }
            }
        }
        K::ParenthesizedPattern
        | K::RecordPattern
        | K::RecordPatternSpreadItem
        | K::ListPattern
        | K::ListPatternSpreadItem => {
            for child in node.children() {
                collect_path::<ARM>(&child, seen, default, bind, boolean_tests)?;
            }
        }
        K::IdentifierPattern | K::RecordPatternField => {
            if node.kind() == K::RecordPatternField
                && let Some(rhs) = node.last_child().filter(|n| n.kind() == K::OperatorChain)
            {
                default(&rhs, seen);
            }
            if let Some(sub) = node.children().find(|n| n.kind() == K::Pattern) {
                return collect_path::<ARM>(&sub, seen, default, bind, boolean_tests);
            }
            if boolean_tests
                && node.kind() == K::IdentifierPattern
                && super::plain_identifier(node).is_some_and(|s| matches!(s, "true" | "false"))
            {
                return Ok(());
            }
            let name = spelling(node)?;
            if name != "_" {
                if !seen.insert(name) {
                    return Err(error(node, Cause::Duplicate(spelling(node)?)));
                }
                bind(node);
            }
        }
        _ => {}
    }
    Ok(())
}
