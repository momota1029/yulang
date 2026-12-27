//! Single-token edits in an already checked surface. Keep the parser as the
//! authority for every token boundary, newline and recovery decision.
use super::{GreenToken, K, Node, Surface};
use rowan::{TextRange, TextSize};
use std::ops::Range;
use yu_syntax::SyntaxToken;

pub(in super::super) struct Update {
    pub surface: Surface,
    pub change: Change,
}

pub(in super::super) enum Change {
    // Identical source, or a text run with unchanged blank/nonblank status.
    Text(Option<SyntaxToken>),
    Literal,
    // A locally parsed declaration can change every lexical reference.
    Declaration {
        bytes: usize,
        // Root child ordinals, including the adjacent LF if edited.
        removed: Range<usize>,
        added: usize,
        // Only for a pure insertion with no old occurrence of the new name.
        fresh: bool,
    },
    // The new IdentifierExpression. Lexical edges may have changed.
    Reference(Node),
}

impl Surface {
    #[cfg(test)]
    pub(in super::super) fn edit(&self, old: &str, new: &str) -> Option<Self> {
        Some(self.compare(old, new)?.surface)
    }

    #[cfg(test)]
    pub(in super::super) fn compare(&self, old: &str, new: &str) -> Option<Update> {
        self.compare_or(old, new, |_| None)
    }

    pub(in super::super) fn compare_or(
        &self,
        old: &str,
        new: &str,
        fallback: impl FnOnce(usize) -> Option<Update>,
    ) -> Option<Update> {
        u32::try_from(new.len()).ok()?;
        let first = common_prefix(old.as_bytes(), new.as_bytes());
        if first == old.len() && first == new.len() {
            return Some(Update {
                surface: self.clone(),
                change: Change::Text(None),
            });
        }
        self.update(first, |token| {
            let start = usize::from(token.text_range().start());
            let end = usize::from(token.text_range().end());
            let tail = old.get(end..)?;
            let text = new.get(start..)?.strip_suffix(tail)?;
            self.replace(token, text)
        })
        .or_else(|| fallback(first))
    }

    // On a hit, inspect and copy only the old token and its ancestor path.
    pub(in super::super) fn splice(&self, range: Range<usize>, insert: &str) -> Option<Update> {
        self.update(range.start, |token| {
            // Editors often replace the whole reference, including both
            // delimiters. Narrow only when the old tokens own them too.
            let mut insert = insert;
            let mut range = range.clone();
            let id;
            let token = if token.kind() == K::YmBackslash {
                // update() also probes the preceding token on a miss.
                // Its slash cannot be consumed by an edit starting after it.
                if range.start != usize::from(token.text_range().start()) || range.is_empty() {
                    return None;
                }
                insert = insert.strip_prefix('\\')?;
                range.start += 1;
                id = token.next_token()?;
                &id
            } else {
                token
            };
            let end = usize::from(token.text_range().end());
            if token.kind() == K::Identifier
                && range.end.checked_sub(end) == Some(1)
                && token.next_token()?.kind() == K::Semicolon
            {
                insert = insert.strip_suffix(';')?;
                range.end -= 1;
            }
            let start = usize::from(token.text_range().start());
            let left = token.text().get(..range.start.checked_sub(start)?)?;
            let right = token.text().get(range.end.checked_sub(start)?..)?;
            let mut text = String::with_capacity(left.len() + insert.len() + right.len());
            text.push_str(left);
            text.push_str(insert);
            text.push_str(right);
            self.replace(token, &text)
        })
    }

    fn update(
        &self,
        first: usize,
        mut try_token: impl FnMut(&SyntaxToken) -> Option<Update>,
    ) -> Option<Update> {
        if !self.sites.embeds.is_empty() || !self.sites.anchors.is_empty() {
            return None;
        }
        // A pure insertion can belong to either adjacent token. Probe a
        // nonempty byte range to use Rowan's binary child search. The
        // first different byte may be inside a UTF-8 scalar.
        for at in [Some(first), first.checked_sub(1)].into_iter().flatten() {
            if at >= usize::from(self.root.text_range().end()) {
                continue;
            }
            let range = TextRange::at(TextSize::try_from(at).ok()?, 1.into());
            let Some(token) = self.root.covering_element(range).into_token() else {
                continue;
            };
            if let Some(result) = try_token(&token) {
                return Some(result);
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

impl Surface {
    fn replace(&self, token: &SyntaxToken, text: &str) -> Option<Update> {
        let before = token.text();
        if text.is_empty() || before == text {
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
                    || token
                        .next_token()
                        .and_then(|t| t.text().chars().next())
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
            (K::Identifier, K::IdentifierExpression) => {
                // Only a direct name in a projected inline reference.
                // The name may precede arguments, but is never inside them.
                let chain = owner.parent()?;
                if chain.kind() != K::OperatorChain
                    || chain.parent()?.kind() != K::YmInlineRef
                    || token.prev_token()?.kind() != K::YmBackslash
                    || !yu_syntax::is_yumark_identifier(text)
                    // Surface::project observes this spelling before projection.
                    || matches!(before,"loop"|"my"|"embed") || matches!(text,"loop"|"my"|"embed")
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
                let previous = token.prev_token()?;
                if !safe(before)
                    || !safe(text)
                    // Edits can change whether a following slash pair
                    // opens a comment and whether it occupies a whole line.
                    || token.next_token().is_some_and(|next| {
                        matches!(next.kind(), K::LineComment | K::BlockComment)
                    })
                    || !previous.text().ends_with(['[', '{', ';', '\n'])
                    // A newly blank prefix can attach [next] to a
                    // block argument on the preceding line.
                    || (previous.kind() == K::Newline
                        && text.trim().is_empty() && !before.trim().is_empty())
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
        let mut surface = Self {
            root: Node::new_root(element.into_node()?),
            ..self.clone()
        };
        // The token keeps its kind. A longer or shorter spelling moves
        // all later annotations, but cannot create a new one.
        if before.len() != text.len()
            && let Some(starts) = &mut surface.sites.pattern_type_starts
        {
            let first = starts.partition_point(|&at| at < token.text_range().end());
            if first < starts.len() {
                for at in &mut std::sync::Arc::make_mut(starts)[first..] {
                    *at = *at - token.text_range().len() + TextSize::of(text);
                }
            }
        }
        let change = match token.kind() {
            K::Identifier => {
                let at = TextRange::at(token.text_range().start(), 1.into());
                let id = surface.root.covering_element(at).into_token()?.parent()?;
                Change::Reference(id)
            }
            K::YmText if before.trim().is_empty() == text.trim().is_empty() => {
                let at = TextRange::at(token.text_range().start(), 1.into());
                Change::Text(Some(surface.root.covering_element(at).into_token()?))
            }
            _ => Change::Literal,
        };
        Some(Update { surface, change })
    }
}
