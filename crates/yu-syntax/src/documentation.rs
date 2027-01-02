//! Source declarations for documentation. Keep the original Yumark nodes
//! and byte ranges. The type checker owns signature and visibility resolution.
use crate::{SyntaxKind as K, SyntaxNode as Node};

pub struct Declaration {
    pub item: Node,
    pub line: usize,
    pub name: String,
    pub owner: Option<String>,
    pub module: String,
    pub header: String,
    pub documents: Vec<Node>,
}

impl Declaration {
    pub fn text(&self) -> String {
        self.documents
            .iter()
            .map(|doc| doc.to_string().trim().replace("\r\n", "\n"))
            .collect::<Vec<_>>()
            .join("\n")
    }
}

pub fn declarations(
    file: &str,
    root: &Node,
    source: &str,
    private: bool,
) -> Result<Vec<Declaration>, String> {
    declarations_with_patterns(file, root, source, private, |_| None)
}

/// A consumer that has resolved product patterns can provide all of
/// their binders. The syntax-only index remains strict about unknown heads.
pub fn declarations_with_patterns(
    file: &str,
    root: &Node,
    source: &str,
    private: bool,
    patterns: impl Fn(&Node) -> Option<Vec<String>>,
) -> Result<Vec<Declaration>, String> {
    let mut entries = Vec::new();
    let mut line = 1;
    let mut cursor = 0;
    let mut pending: Vec<_> = root
        .children()
        .map(|item| (item, String::new(), None::<String>))
        .collect();
    pending.reverse();
    while let Some((item, module, parent)) = pending.pop() {
        let visibility = item.first_token().map(|t| t.kind());
        if item.kind() == K::UseDeclaration
            || !(visibility == Some(K::PubKw)
                || private && matches!(visibility, Some(K::OurKw | K::MyKw | K::ModKw)))
        {
            continue;
        }
        let start = usize::from(item.text_range().start());
        if start < cursor
            || !source.is_char_boundary(start)
            || usize::from(item.text_range().end()) > source.len()
        {
            return Err(format!("{file}: invalid declaration range"));
        }
        line += source[cursor..start].matches('\n').count();
        cursor = start;
        let owner = if item.kind() == K::BindingStatement {
            item.first_child()
                .filter(|h| h.kind() == K::BindingHeader)
                .ok_or_else(|| format!("{file}:{line}: missing binding header"))?
        } else {
            item.clone()
        };
        let Some(name) = name(&owner) else {
            if owner.kind() == K::BindingHeader
                && let Some(pattern) = owner.first_child()
                && let Some(names) = patterns(&pattern)
            {
                for name in names {
                    entries.push(Declaration {
                        item: item.clone(),
                        line,
                        name,
                        owner: parent.clone(),
                        module: module.clone(),
                        header: header(&owner, source),
                        documents: documentation(&item, source),
                    });
                }
                continue;
            }
            if visibility == Some(K::PubKw) {
                return Err(format!("{file}:{line}: unsupported public declaration"));
            }
            continue;
        };
        if parent.is_none() {
            let mut members = Vec::new();
            let nested = item.kind() == K::ModDeclaration;
            direct_members(&item, &mut members, nested);
            for child in members.into_iter().rev() {
                if nested {
                    pending.push((child, format!("{module}{name}::"), None));
                } else {
                    pending.push((child, module.clone(), Some(name.clone())));
                }
            }
        }
        entries.push(Declaration {
            line,
            name,
            owner: parent,
            module,
            header: header(&owner, source),
            documents: documentation(&item, source),
            item,
        });
    }
    Ok(entries)
}

// Descend only through block wrappers, never into an impl or function body.
fn direct_members(node: &Node, members: &mut Vec<Node>, nested: bool) {
    for child in node.children() {
        match child.kind() {
            K::DeclarationCompanion
            | K::DeclarationCompanionIndentedBody
            | K::IndentedStatementBlock
            | K::BracedStatementBlockExpression
            | K::Statement => direct_members(&child, members, nested),
            K::BindingStatement => members.push(child),
            _ if nested => members.push(child),
            _ => {}
        }
    }
}

fn header(owner: &Node, source: &str) -> String {
    // Stop only at a direct delimiter. An '=' inside a default
    // argument or a ':' inside a parameter belongs to the pattern.
    let end = owner
        .children_with_tokens()
        .find(|e| {
            matches!(
                e.kind(),
                K::Equals
                    | K::Colon
                    | K::LBrace
                    | K::DeclarationCompanion
                    | K::BracedStatementBlockExpression
            )
        })
        .map_or(owner.text_range().end(), |e| e.text_range().start());
    source[usize::from(owner.text_range().start())..usize::from(end)]
        .trim_end()
        .replace("\r\n", "\n")
}

fn name(item: &Node) -> Option<String> {
    let (owner, kind) = match item.kind() {
        K::BindingHeader => {
            let pattern = item.first_child()?;
            if let Some(field) = pattern.children().find(|n| n.kind() == K::PatternFieldTail) {
                return field
                    .children_with_tokens()
                    .find(|t| t.kind() == K::Identifier)
                    .map(|t| t.to_string());
            }
            let mut head = pattern.first_child()?;
            // Parentheses allow a keyword as a name, e.g. pub (mod) x y.
            if head.kind() == K::ParenthesizedPattern && head.children().count() == 1 {
                head = head.first_child()?.first_child()?;
            }
            if head.kind() != K::IdentifierPattern {
                return None;
            }
            (head, K::Identifier)
        }
        K::OperatorHeader => (
            item.children().find(|n| n.kind() == K::OperatorName)?,
            K::Operator,
        ),
        K::ActDeclaration | K::RoleDeclaration => (
            item.children().find(|n| n.kind() == K::TypeExpression)?,
            K::Identifier,
        ),
        K::ModDeclaration
        | K::StructDeclaration
        | K::EnumDeclaration
        | K::TypeDeclaration
        | K::ErrorDeclaration => (item.clone(), K::Identifier),
        _ => return None,
    };
    owner
        .children_with_tokens()
        .find(|e| e.kind() == kind)
        .map(|e| e.to_string())
}

fn documentation(item: &Node, source: &str) -> Vec<Node> {
    // §1.2. Adjacent leading documents are siblings. Only a binding's
    // direct children can attach a line doc to the declaration itself.
    let mut docs = Vec::new();
    let mut next = item
        .parent()
        .filter(|n| n.kind() == K::Statement)
        .unwrap_or_else(|| item.clone());
    while let Some(prev) = next.prev_sibling().and_then(|n| {
        if n.kind() == K::BlockStatementSeparator {
            n.prev_sibling()
        } else {
            Some(n)
        }
    }) {
        let doc = if prev.kind() == K::Statement {
            prev.first_child()
        } else {
            Some(prev.clone())
        };
        let Some(doc) = doc.filter(|d| d.kind() == K::DocCommentDeclaration) else {
            break;
        };
        let gap =
            &source[usize::from(doc.text_range().end())..usize::from(next.text_range().start())];
        if !gap.trim().is_empty() || gap.matches('\n').count() != 1 {
            break;
        }
        docs.push(doc);
        next = prev;
    }
    docs.reverse();
    if item.kind() == K::BindingStatement {
        docs.extend(
            item.children()
                .filter(|n| n.kind() == K::DocCommentDeclaration),
        );
    }
    docs.iter()
        .filter_map(|d| d.children().find(|n| n.kind() == K::YmDoc))
        .collect()
}
