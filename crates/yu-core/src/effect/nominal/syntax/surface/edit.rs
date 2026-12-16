//! Literal edits in an already checked surface. Keep the parser as the
//! authority for every token boundary, newline and recovery decision.
use super::{GreenToken, K, Node, Surface};
use rowan::{TextRange, TextSize};
use yu_syntax::SyntaxToken;

impl Surface {
    pub(in super::super) fn edit(&self, old: &str, new: &str) -> Option<Self> {
        u32::try_from(new.len()).ok()?;
        let first = common_prefix(old.as_bytes(), new.as_bytes());
        if first == old.len() && first == new.len() {
            return Some(self.clone());
        }
        // A pure insertion can belong to either adjacent token. Probe a
        // nonempty byte range to use Rowan's binary child search. The
        // first different byte may be inside a UTF-8 scalar.
        for at in [Some(first), first.checked_sub(1)].into_iter().flatten() {
            if at >= old.len() {
                continue;
            }
            let range = TextRange::at(TextSize::try_from(at).ok()?, 1.into());
            let Some(token) = self.root.covering_element(range).into_token() else {
                continue;
            };
            if let Some(root) = replace(&token, old, new) {
                return Some(Self {
                    root,
                    ..self.clone()
                });
            }
        }
        None
    }
}

// Callers supply complete UTF-8 buffers. Compare long unchanged runs
// a block at a time, then locate the exact differing byte in one block.
fn common_prefix(old: &[u8], new: &[u8]) -> usize {
    const WIDTH: usize = 128;
    let mut matched = 0;
    for (a, b) in old.chunks_exact(WIDTH).zip(new.chunks_exact(WIDTH)) {
        if a != b {
            break;
        }
        matched += WIDTH;
    }
    matched
        + old[matched..]
            .iter()
            .zip(&new[matched..])
            .take_while(|(a, b)| a == b)
            .count()
}

fn replace(token: &SyntaxToken, old: &str, new: &str) -> Option<Node> {
    let start = usize::from(token.text_range().start());
    let end = usize::from(token.text_range().end());
    let tail = old.get(end..)?;
    let text = new.get(start..)?.strip_suffix(tail)?;
    let before = token.text();
    if text.is_empty() || before == text || old.get(start..end)? != before {
        return None;
    }
    let owner = token.parent()?;
    match (token.kind(), owner.kind()) {
        (K::Integer, K::IntegerLiteral) => {
            // Exclude radix, exponent and identifier continuations.
            if !before
                .bytes()
                .chain(text.bytes())
                .all(|b| b.is_ascii_digit())
                || tail
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_alphanumeric() || c == '_')
            {
                return None;
            }
        }
        (K::StringText, K::StringLiteral) => {
            let opener = token.prev_token()?;
            if opener.kind() != K::StringStart
                || opener.text() != "\""
                || token.next_token()?.kind() != K::StringEnd
                || before.contains(['\\', '%', '"', '\n', '\r'])
                || text.contains(['\\', '%', '"', '\n', '\r'])
            {
                return None;
            }
        }
        (K::YmText, K::YmDoc) => {
            // A reference without ';' can consume a new identifier suffix.
            // Keep paragraph, fence, list, and inline markers out entirely.
            let safe = |s: &str| {
                s.chars()
                    .all(|c| c.is_alphanumeric() || " \t、。！？,，".contains(c))
            };
            if !safe(before)
                || !safe(text)
                || !old.get(..start)?.ends_with(['[', '{', ';', '\n'])
                || !matches!(
                    owner.ancestors().find(|n| n.kind() != K::YmDoc)?.kind(),
                    K::InlineDocumentExpression | K::BlockDocumentExpression
                )
            {
                return None;
            }
        }
        _ => return None,
    }
    // Surface::project uses these spellings even for non-identifiers.
    let testing = |s: &str| matches!(s, "assert" | "assert_eq" | "assertion");
    if testing(before) || testing(text) {
        return None;
    }
    // A file-scope binder (including defaults) or parser directive
    // requires independent validation. Only expression bodies qualify.
    let mut item = owner.clone();
    for n in owner.ancestors() {
        match n.kind() {
            K::BindingHeader | K::OperatorHeader | K::UseDeclaration => return None,
            K::Root => break,
            _ => item = n,
        }
    }
    if !matches!(item.kind(), K::BindingStatement | K::OperatorChain) {
        return None;
    }
    // Iterative path copying also handles deep projected documents.
    let mut element = GreenToken::new(token.kind().into(), text).into();
    let mut index = token.index();
    for n in owner.ancestors() {
        element = n.green().replace_child(index, element).into();
        index = n.index();
    }
    Some(Node::new_root(element.into_node()?))
}
