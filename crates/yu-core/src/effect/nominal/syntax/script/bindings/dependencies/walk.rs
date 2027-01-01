//! A preorder walk of the immutable tree. Most nodes contribute only
//! their kind. Build Rowan cursors lazily, once per requested path.
use super::{K, Node};
use crate::effect::nominal::syntax::trivia_kind;
use rowan::{Children, GreenNodeData, Language, NodeOrToken, TextRange, TextSize};
use yu_syntax::YulangLanguage;

pub(super) struct Walk<'a> {
    path: smallvec::SmallVec<[Frame<'a>; 8]>,
    first: bool,
}

struct Frame<'a> {
    green: &'a GreenNodeData,
    rest: Children<'a>,
    start: TextSize,
    offset: TextSize,
    cursor: Option<Node>,
}

impl<'a> Walk<'a> {
    pub(super) fn new(root: &Node, green: &'a GreenNodeData) -> Self {
        let mut frame = Frame::new(green, root.text_range().start());
        frame.cursor = Some(root.clone());
        Self {
            path: smallvec::smallvec![frame],
            first: true,
        }
    }

    pub(super) fn next(&mut self) -> Option<K> {
        if self.first {
            self.first = false;
        } else {
            loop {
                let parent = self.path.last_mut()?;
                if let Some(child) = parent.child() {
                    self.path.push(child);
                    break;
                }
                self.path.pop();
            }
        }
        Some(YulangLanguage::kind_from_raw(self.green().kind()))
    }

    // A preorder visit never moves back across a source byte. Keep the
    // first possible annotation at the front, even after skip_subtree.
    pub(super) fn next_annotated(&mut self, starts: &mut Option<&[TextSize]>) -> Option<K> {
        let Some(rest) = starts else {
            return self.next();
        };
        loop {
            let kind = self.next()?;
            let current = self.path.last()?;
            while *rest.first()? < current.start {
                *rest = &rest[1..];
            }
            if rest[0] < current.start + current.green.text_len() {
                return Some(kind);
            }
            self.skip_subtree();
        }
    }

    pub(super) fn depth(&self) -> usize {
        self.path.len()
    }

    pub(super) fn skip_subtree(&mut self) {
        self.path.pop();
    }

    pub(super) fn green(&self) -> &'a GreenNodeData {
        self.path.last().unwrap().green
    }

    pub(super) fn parent_kind(&self) -> Option<K> {
        let [.., parent, _] = self.path.as_slice() else {
            // A scan can start inside a larger tree.
            return self.path[0].cursor.as_ref()?.parent().map(|n| n.kind());
        };
        Some(YulangLanguage::kind_from_raw(parent.green.kind()))
    }

    // Direct pattern parts of a binding header or lambda. An annotation
    // under a grouped pattern is not a direct value annotation.
    pub(super) fn pattern_parts(&self) -> impl Iterator<Item = K> + 'a {
        self.green()
            .children()
            .filter_map(NodeOrToken::into_node)
            .filter(|p| p.kind() == K::Pattern.into())
            .flat_map(|p| p.children())
            .filter_map(NodeOrToken::into_node)
            .map(|part| YulangLanguage::kind_from_raw(part.kind()))
    }

    pub(super) fn next_kind(&self) -> Option<K> {
        let [.., parent, _] = self.path.as_slice() else {
            return self.path[0]
                .cursor
                .as_ref()?
                .next_sibling()
                .map(|s| s.kind());
        };
        let next = parent.rest.clone().find_map(NodeOrToken::into_node)?;
        Some(YulangLanguage::kind_from_raw(next.kind()))
    }

    // Same direct, non-trivia token as tokens(node).next().
    pub(super) fn word(&self) -> Option<(&'a str, u32)> {
        let frame = self.path.last()?;
        let mut start = frame.start;
        for part in frame.green.children() {
            if let NodeOrToken::Token(t) = part
                && !trivia_kind(YulangLanguage::kind_from_raw(t.kind()))
            {
                return Some((t.text(), start.into()));
            }
            start += part.text_len();
        }
        None
    }

    pub(super) fn node(&mut self) -> &Node {
        let path = self.path.as_mut_slice();
        let mut i = path.len() - 1;
        while path[i].cursor.is_none() {
            i -= 1;
        }
        while i + 1 < path.len() {
            let parent = &path[i];
            let cursor = parent.cursor.as_ref().unwrap();
            let child = &path[i + 1];
            // Empty siblings can share an offset. Use the actual element
            // index there, including whitespace and punctuation.
            let element = if child.green.text_len() == TextSize::default() {
                let index = parent.green.children().len() - parent.rest.len() - 1;
                cursor.children_with_tokens().nth(index)
            } else {
                cursor.child_or_token_at_range(TextRange::at(child.start, child.green.text_len()))
            };
            let node = element
                .and_then(NodeOrToken::into_node)
                .expect("child on immutable path");
            debug_assert_eq!(node.text_range().start(), child.start);
            debug_assert_eq!(node.green().kind(), child.green.kind());
            i += 1;
            path[i].cursor = Some(node);
        }
        path[i].cursor.as_ref().unwrap()
    }
}

impl<'a> Frame<'a> {
    fn new(green: &'a GreenNodeData, start: TextSize) -> Self {
        Self {
            green,
            rest: green.children(),
            start,
            offset: start,
            cursor: None,
        }
    }

    fn child(&mut self) -> Option<Self> {
        for part in &mut self.rest {
            let start = self.offset;
            self.offset += part.text_len();
            if let NodeOrToken::Node(child) = part {
                return Some(Self::new(child, start));
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Prelude, tokens};
    use super::*;
    use yu_syntax::WalkEvent;

    fn compare(root: &Node, skip: Option<K>) {
        let green = root.green();
        let mut actual = Walk::new(root, &green);
        let mut reference = root.preorder();
        while let Some(event) = reference.next() {
            let WalkEvent::Enter(n) = event else { continue };
            assert_eq!(actual.next(), Some(n.kind()));
            assert_eq!(actual.parent_kind(), n.parent().map(|p| p.kind()));
            assert_eq!(actual.next_kind(), n.next_sibling().map(|s| s.kind()));
            let green = n.green();
            let spellings = crate::effect::nominal::syntax::spellings(&green);
            assert!(
                spellings
                    .map(|(k, t)| (k, t.to_owned()))
                    .eq(tokens(&n).map(|t| (t.kind(), t.text().to_owned())))
            );
            if let Some(t) = tokens(&n).next() {
                assert_eq!(
                    actual.word(),
                    Some((t.text(), t.text_range().start().into()))
                );
            } else {
                assert_eq!(actual.word(), None);
            }
            if Some(n.kind()) == skip {
                reference.skip_subtree();
                actual.skip_subtree();
            } else if matches!(n.kind(), K::IdentifierExpression | K::CaseArm) {
                // Leave the intermediate nodes unmaterialized.
                assert_eq!(actual.node(), &n);
            }
        }
        assert_eq!(actual.next(), None);
    }

    #[test]
    fn annotated_walk_tracks_shifted_headers_and_skipped_siblings() {
        let lib = Prelude::standard().unwrap();
        let src = "my f(x:int) = {my plain = 42; my g(y:int) = y; my z:int = x; z}\nf 1";
        let surface = lib.surface(src.into()).unwrap();
        let longer = src.replace("42", "123456");
        let edited = surface.edit(src, &longer).unwrap();
        let shorter = longer.replace("123456", "0");
        let last = edited.edit(&longer, &shorter).unwrap();
        for (tree, text) in [(&surface, src), (&edited, &longer), (&last, &shorter)] {
            let fresh = lib.surface(text.into()).unwrap();
            let expected: Vec<_> = fresh
                .root
                .descendants()
                .filter(|n| n.kind() == K::PatternTypeAnnotation)
                .map(|n| n.text_range().start())
                .collect();
            assert_eq!(expected.len(), 3);
            let starts = tree.sites.pattern_type_starts.as_deref().unwrap();
            assert_eq!(starts, expected);
            for root in tree
                .root
                .descendants()
                .filter(|n| matches!(n.kind(), K::BindingBody | K::BindingStatement))
            {
                let green = root.green();
                for mut index in [Some(starts), None] {
                    let mut walk = Walk::new(&root, &green);
                    let mut reference = root.preorder();
                    let indexed = index.is_some();
                    while let Some(event) = reference.next() {
                        let WalkEvent::Enter(node) = event else {
                            continue;
                        };
                        if indexed && !expected.iter().any(|&at| node.text_range().contains(at)) {
                            continue;
                        }
                        assert_eq!(walk.next_annotated(&mut index), Some(node.kind()));
                        assert_eq!(walk.node(), &node);
                        if node.kind() == K::BindingHeader {
                            walk.skip_subtree();
                            reference.skip_subtree();
                        }
                    }
                    assert_eq!(walk.next_annotated(&mut index), None);
                }
            }
        }
    }

    #[test]
    fn pattern_parts_match_direct_children_in_typed_and_plain_headers() {
        let lib = Prelude::standard().unwrap();
        let src = "my f(x:int) = {my plain = x; my y:int = plain; y}\nf 1";
        let root = lib.surface(src.into()).unwrap().root;
        let green = root.green();
        let mut walk = Walk::new(&root, &green);
        let mut direct = 0;
        while let Some(kind) = walk.next() {
            if kind == K::BindingHeader {
                let parts: Vec<_> = walk.pattern_parts().collect();
                let expected = walk
                    .node()
                    .children()
                    .filter(|n| n.kind() == K::Pattern)
                    .flat_map(|p| p.children())
                    .map(|p| p.kind());
                assert!(parts.iter().copied().eq(expected));
                direct += usize::from(parts.contains(&K::PatternTypeAnnotation));
                walk.skip_subtree();
            }
        }
        assert_eq!(direct, 1);
    }

    #[test]
    fn paths_and_offsets_match_rowan_at_nonzero_roots_and_empty_siblings() {
        let lib = Prelude::standard().unwrap();
        let src =
            "my offset = 41\npub add x =\n    my inc y = y+1\n    (\\a -> inc a) (x+offset)\nadd 0";
        let root = lib.surface(src.into()).unwrap().root;
        for n in root.descendants() {
            compare(&n, None);
            compare(&n, Some(K::BindingHeader));
        }
        let mut b = rowan::GreenNodeBuilder::new();
        b.start_node(K::Root.into());
        b.token(K::Whitespace.into(), "  ");
        for text in ["", "", "数", ""] {
            b.start_node(K::IdentifierExpression.into());
            if !text.is_empty() {
                b.token(K::Identifier.into(), text);
            }
            b.finish_node();
        }
        b.finish_node();
        compare(&Node::new_root(b.finish()), None);
    }
}
