//! Reparse a line between two verified, unchanged statements. This is
//! confined to one standard-prelude script. There is no lexer restart
//! state for an arbitrary Yulang line.
use super::{Change, K, Node, Prelude, Snapshot, Surface, Update, insertion, same_tree};
use crate::effect::nominal::syntax::binders;
use rowan::{GreenNodeData, GreenTokenData, Language, NodeOrToken, TextRange, TextSize};
use std::ops::Range;
use yu_syntax::YulangLanguage;

impl Snapshot {
    // The first different byte may be deep inside a shared prefix such
    // as "our ". Only discard that prefix if the entire old tail matches.
    pub(super) fn line_change(
        &self,
        old: &Surface,
        before: &str,
        after: &str,
        first: usize,
    ) -> Option<Update> {
        let (short, long) = if after.len() > before.len() {
            (before, after)
        } else if after.len() < before.len() {
            (after, before)
        } else {
            return None;
        };
        let start = if first == short.len() {
            first
        } else {
            short.as_bytes()[..first]
                .iter()
                .rposition(|&c| c == b'\n')
                .map_or(0, |i| i + 1)
        };
        let end = start + (long.len() - short.len());
        if short.get(start..)? != long.get(end..)? {
            return None;
        }
        if after.len() > before.len() {
            self.declaration(old, start..start, &after[start..end])
        } else {
            self.declaration(old, start..end, "")
        }
    }

    pub(super) fn declaration(
        &self,
        old: &Surface,
        range: Range<usize>,
        insert: &str,
    ) -> Option<Update> {
        // When the last statement has no LF, an append supplies its
        // terminator before the optional unit separator and declaration.
        // added_name below checks the exact statements and their position.
        let lines = insert.strip_prefix('\n').unwrap_or(insert);
        if !insert.is_empty() && (!insert.contains('=') || lines.lines().nth(2).is_some()) {
            return None;
        }
        let root = old.root.green();
        let count = root.children().len();
        let start = boundary(&old.root, range.start, count)?;
        let end = boundary(&old.root, range.end, count)?;
        if count == 0 || end - start > 2 {
            return None;
        }
        let index = self
            .flat
            .get_or_init(|| Index::check(old, self.names.borrow().distinct_names()))
            .as_ref()?;
        if start != end {
            insertion::added_name(root.children().skip(start).take(end - start), false)?;
        }

        // Statement, LF, statement, LF, ... with an optional final LF.
        // Include one statement at each seam. They must parse identically
        // even if an operator, continuation or layout decision looks ahead.
        let left = start.saturating_sub(1) & !1;
        let right = (end + 1 + end % 2).min(count);
        let prefix = start - left;
        let suffix = right - end;
        let mut window = String::new();
        for part in root.children().skip(left).take(prefix) {
            append(&mut window, part);
        }
        window.push_str(insert);
        for part in root.children().skip(end).take(suffix) {
            append(&mut window, part);
        }
        let bytes = window.len();
        let parsed = Prelude::standard().ok()?.surface(window.into()).ok()?;
        if !flat(&parsed, |_| {}) {
            return None;
        }
        let fragment = parsed.root.green();
        let added = fragment.children().len().checked_sub(prefix + suffix)?;
        if !same_parts(&root, left, &fragment, 0, prefix)
            || !same_parts(&root, end, &fragment, prefix + added, suffix)
        {
            return None;
        }
        let middle = fragment.children().skip(prefix).take(added);
        let check_exports = if insert.is_empty() {
            if added != 0 {
                return None;
            }
            false
        } else {
            let name = insertion::added_name(middle.clone(), start == count)?;
            !index.absent(name)
        };
        let root = Node::new_root(root.splice_children(start..end, middle.map(|c| c.to_owned())));
        // A single bare binder can only conflict at its own spelling. On
        // any prior occurrence keep the normal check and diagnostic order.
        if check_exports {
            binders::exports(&root).ok()?;
        }
        Some(Update {
            surface: Surface {
                root,
                ..old.clone()
            },
            change: Change::Declaration {
                bytes,
                removed: start..end,
                added,
                fresh: start == end && !insert.is_empty() && !check_exports,
            },
        })
    }
}

// The index is valid only for the checked flat grammar below. Include
// parameters and uses (even of the prelude), not just exported names.
#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Index(rustc_hash::FxHashMap<Word, usize>);

// bare_name admits only Identifier tokens. Index their exact bytes, so
// a repeated occurrence can borrow its spelling without cloning a leaf.
// Keep one parentless green token per distinct spelling.
#[derive(Debug)]
struct Word(rowan::GreenToken);

impl std::borrow::Borrow<str> for Word {
    fn borrow(&self) -> &str {
        self.0.text()
    }
}

impl std::hash::Hash for Word {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.text().hash(state);
    }
}

impl PartialEq for Word {
    fn eq(&self, other: &Self) -> bool {
        self.0.text() == other.0.text()
    }
}
impl Eq for Word {}

impl Index {
    pub(super) fn check(s: &Surface, names: usize) -> Option<Self> {
        let mut index = Self::default();
        flat(s, |word| {
            if index.0.is_empty() {
                index.0.reserve(names);
            }
            index.add(word)
        })
        .then_some(index)
    }

    fn absent(&self, name: &GreenTokenData) -> bool {
        !matches!(name.text(), "my" | "our") && !self.0.contains_key(name.text())
    }

    fn add(&mut self, name: &GreenTokenData) {
        if let Some(count) = self.0.get_mut(name.text()) {
            *count += 1;
        } else {
            self.0.insert(Word(name.to_owned()), 1);
        }
    }

    fn remove(&mut self, name: &GreenTokenData) {
        let n = self.0.get_mut(name.text()).expect("indexed identifier");
        *n -= 1;
        if *n == 0 {
            self.0.remove(name.text());
        }
    }
}

impl Snapshot {
    // Called only on publication. Move the old table instead of copying
    // every key or trying to roll back a failed edit.
    pub(super) fn inherit_index(&mut self, old: &mut Self, change: Option<Change>) {
        let Some(Some(mut index)) = old.flat.take() else {
            return;
        };
        match change {
            Some(Change::Declaration { removed, added, .. }) => {
                let start = removed.start;
                old.identifiers(removed, |name| index.remove(name));
                self.identifiers(start..start + added, |name| index.add(name));
            }
            // In this grammar the only replaceable literal is a decimal integer.
            Some(Change::Literal | Change::Text(None)) => {}
            _ => return,
        }
        self.flat = std::cell::OnceCell::from(Some(index));
    }

    fn identifiers(&self, range: Range<usize>, mut visit: impl FnMut(&GreenTokenData)) {
        let root = &self.surface.as_ref().expect("checked document").1.root;
        for part in root.green().children().skip(range.start).take(range.len()) {
            if let Some(n) = part.into_node() {
                let valid = insertion::lexical_tokens(n, None, simple_token, &mut visit);
                debug_assert!(valid);
            }
        }
    }
}

// GreenNode's Display recurses. Traverse just the adjacent statement
// iteratively, even when an earlier range edit discarded the flat source.
fn append(text: &mut String, part: NodeOrToken<&GreenNodeData, &GreenTokenData>) {
    match part {
        NodeOrToken::Token(t) => text.push_str(t.text()),
        NodeOrToken::Node(n) => Node::new_root(n.to_owned())
            .text()
            .for_each_chunk(|t| text.push_str(t)),
    }
}

fn boundary(root: &Node, byte: usize, count: usize) -> Option<usize> {
    let at = TextSize::try_from(byte).ok()?;
    if at == root.text_range().end() {
        return Some(count);
    }
    let part = root.child_or_token_at_range(TextRange::at(at, 1.into()))?;
    (part.text_range().start() == at).then(|| part.index())
}

fn same_parts(a: &GreenNodeData, i: usize, b: &GreenNodeData, j: usize, count: usize) -> bool {
    a.children()
        .skip(i)
        .zip(b.children().skip(j))
        .take(count)
        .all(|(x, y)| match (x, y) {
            (NodeOrToken::Node(a), NodeOrToken::Node(b)) => same_tree(a, b),
            (NodeOrToken::Token(a), NodeOrToken::Token(b)) => a == b,
            _ => false,
        })
}

// No imports, operator declarations, projections, comment ownership,
// indentation, embedded newlines or offset-bearing side tables. The same
// predicate must hold for the old surface and for the parsed window.
fn flat(s: &Surface, mut identifier: impl FnMut(&GreenTokenData)) -> bool {
    if s.sites.infixes.active()
        || s.sites.infixes.has_imports()
        || !s.sites.embeds.is_empty()
        || !s.sites.anchors.is_empty()
        || !s.sites.local_libraries.is_empty()
        || s.sites.control_names
        || s.sites.needs_pattern_checks
        || s.sites.parser_actions
        || s.handlers
        || s.flow
        || s.args
        || s.float_rows
        || s.hdf5
        || s.read_stream
        || s.time
        || s.files
        || s.net
        || s.config
        || s.testing
        || s.math
        || s.math_type
    {
        return false;
    }
    s.root
        .green()
        .children()
        .enumerate()
        .all(|(i, part)| match part {
            NodeOrToken::Token(t) => {
                i % 2 == 1 && t.kind() == K::Newline.into() && t.text() == "\n"
            }
            NodeOrToken::Node(n) => {
                i % 2 == 0
                    && (n.kind() == K::BindingStatement.into()
                        || n.kind() == K::OperatorChain.into())
                    && insertion::lexical_tokens(n, None, simple_token, &mut identifier)
            }
        })
}

fn simple_token(token: &GreenTokenData) -> bool {
    match YulangLanguage::kind_from_raw(token.kind()) {
        K::MyKw | K::OurKw | K::Equals | K::LParen | K::RParen | K::Comma => true,
        K::Integer => token.text().bytes().all(|c| c.is_ascii_digit()),
        K::Whitespace => token.text().bytes().all(|c| c == b' '),
        _ => false,
    }
}
