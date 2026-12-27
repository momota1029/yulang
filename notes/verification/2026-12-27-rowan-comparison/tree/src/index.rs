//! Occurrence IDs are local to one root. An edit shares unmodified
//! fragments, then constructs an independent index for the new snapshot.
use super::*;
use std::{
    borrow::Cow,
    fmt,
    hash::{Hash, Hasher},
    marker::PhantomData,
    rc::Rc,
};

#[derive(Clone)]
pub struct SyntaxNode<L> {
    tree: Rc<Vec<Occurrence>>,
    id: u32,
    marker: PhantomData<L>,
}

#[derive(Clone)]
pub struct SyntaxToken<L> {
    parent: SyntaxNode<L>,
    index: u32,
}
pub type SyntaxElement<L> = NodeOrToken<SyntaxNode<L>, SyntaxToken<L>>;

struct Occurrence {
    green: GreenNode,
    parent: u32,
    index: u32,
    start: TextSize,
}

impl<L: Language> SyntaxNode<L> {
    pub fn new_root(green: GreenNode) -> Self {
        let mut rows = Vec::with_capacity(green.nodes() as usize);
        rows.push(Occurrence {
            green,
            parent: 0,
            index: 0,
            start: 0.into(),
        });
        // Preorder, using the completed parent links to unwind. Never use
        // the process stack, even for a deeply nested fragment.
        let (mut id, mut slot) = (0u32, 0usize);
        loop {
            let parent = &rows[id as usize];
            let slots = parent.green.slots();
            if let Some((i, child)) = slots
                .iter()
                .enumerate()
                .skip(slot)
                .find(|(_, s)| s.element.as_node().is_some())
            {
                let next = Occurrence {
                    green: child.element.as_node().unwrap().clone(),
                    parent: id,
                    index: u32::try_from(i).unwrap(),
                    start: parent.start + child.at,
                };
                debug_assert_eq!(id + child.before, rows.len() as u32);
                id = rows.len() as u32;
                rows.push(next);
                slot = 0;
            } else if id != 0 {
                slot = parent.index as usize + 1;
                id = parent.parent;
            } else {
                break;
            }
        }
        debug_assert_eq!(rows.len(), rows[0].green.nodes() as usize);
        Self {
            tree: Rc::new(rows),
            id: 0,
            marker: PhantomData,
        }
    }
    fn row(&self) -> &Occurrence {
        &self.tree[self.id as usize]
    }
    fn at(&self, id: u32) -> Self {
        Self {
            tree: self.tree.clone(),
            id,
            marker: PhantomData,
        }
    }
    pub fn kind(&self) -> L::Kind {
        L::kind_from_raw(self.row().green.kind())
    }
    pub fn index(&self) -> usize {
        self.row().index as usize
    }
    pub fn green(&self) -> Cow<'_, GreenNodeData> {
        Cow::Borrowed(&self.row().green)
    }
    pub fn text_range(&self) -> TextRange {
        TextRange::at(self.row().start, self.row().green.text_len())
    }
    pub fn parent(&self) -> Option<Self> {
        (self.id != 0).then(|| self.at(self.row().parent))
    }
    pub fn ancestors(&self) -> impl Iterator<Item = Self> + use<L> {
        std::iter::successors(Some(self.clone()), Self::parent)
    }
    pub fn descendants(&self) -> impl Iterator<Item = Self> + use<L> {
        let root = self.clone();
        (self.id..self.id + self.row().green.nodes()).map(move |id| root.at(id))
    }
    fn element(&self, i: usize) -> Option<SyntaxElement<L>> {
        let slot = self.row().green.slots().get(i)?;
        Some(match slot.element {
            NodeOrToken::Node(_) => NodeOrToken::Node(self.at(self.id + slot.before)),
            NodeOrToken::Token(_) => NodeOrToken::Token(SyntaxToken {
                parent: self.clone(),
                index: u32::try_from(i).unwrap(),
            }),
        })
    }
    pub fn children_with_tokens(&self) -> SyntaxElementChildren<L> {
        SyntaxElementChildren {
            parent: self.clone(),
            slots: 0..self.row().green.slots().len(),
        }
    }
    pub fn children(&self) -> SyntaxNodeChildren<L> {
        SyntaxNodeChildren(self.children_with_tokens())
    }
    pub fn first_child(&self) -> Option<Self> {
        self.children().next()
    }
    pub fn last_child(&self) -> Option<Self> {
        self.children().next_back()
    }
    pub fn first_child_or_token(&self) -> Option<SyntaxElement<L>> {
        self.element(0)
    }
    pub fn last_child_or_token(&self) -> Option<SyntaxElement<L>> {
        self.children_with_tokens().next_back()
    }
    pub fn next_sibling(&self) -> Option<Self> {
        let next = self.id + self.row().green.nodes();
        let row = self.tree.get(next as usize)?;
        (row.parent == self.row().parent).then(|| self.at(next))
    }
    pub fn prev_sibling(&self) -> Option<Self> {
        let parent = self.parent()?;
        let slot = parent.row().green.slots()[..self.index()]
            .iter()
            .rfind(|s| s.element.as_node().is_some())?;
        Some(self.at(parent.id + slot.before))
    }
    pub fn siblings(&self, dir: Direction) -> impl Iterator<Item = Self> + use<L> {
        std::iter::successors(Some(self.clone()), move |n| match dir {
            Direction::Next => n.next_sibling(),
            Direction::Prev => n.prev_sibling(),
        })
    }
    pub fn child_or_token_at_range(&self, range: TextRange) -> Option<SyntaxElement<L>> {
        let row = self.row();
        let slots = row.green.slots();
        let range_of = |slot: &Slot| TextRange::at(row.start + slot.at, slot.element.text_len());
        let i = match slots.binary_search_by(|slot| TextRange::ordering(range_of(slot), range)) {
            Ok(i) => i,
            Err(end) => end.saturating_sub(1),
        };
        if !range_of(slots.get(i)?).contains_range(range) {
            return None;
        }
        self.element(i)
    }
    pub fn covering_element(&self, range: TextRange) -> SyntaxElement<L> {
        assert!(self.text_range().contains_range(range));
        let mut current = NodeOrToken::Node(self.clone());
        while let Some(child) = current
            .as_node()
            .and_then(|n| n.child_or_token_at_range(range))
        {
            current = child;
        }
        current
    }
    pub fn token_at_offset(&self, pos: TextSize) -> TokenAtOffset<L> {
        let span = self.text_range();
        assert!(span.start() <= pos && pos <= span.end());
        TokenAtOffset {
            root: self.clone(),
            pos,
        }
    }
    pub fn text(&self) -> SyntaxText<L> {
        SyntaxText(self.clone())
    }
}

pub struct TokenAtOffset<L> {
    root: SyntaxNode<L>,
    pos: TextSize,
}
impl<L: Language> TokenAtOffset<L> {
    pub fn right_biased(self) -> Option<SyntaxToken<L>> {
        let span = self.root.text_range();
        if span.is_empty() {
            return None;
        }
        let start = if self.pos == span.end() {
            self.pos - TextSize::from(1)
        } else {
            self.pos
        };
        self.root
            .covering_element(TextRange::at(start, 1.into()))
            .into_token()
    }
}

impl<L: Language> SyntaxToken<L> {
    pub fn index(&self) -> usize {
        self.index as usize
    }
    fn slot(&self) -> &Slot {
        &self.parent.row().green.slots()[self.index()]
    }
    pub fn green(&self) -> &GreenTokenData {
        self.slot().element.as_token().unwrap()
    }
    pub fn kind(&self) -> L::Kind {
        L::kind_from_raw(self.green().kind())
    }
    pub fn parent(&self) -> Option<SyntaxNode<L>> {
        Some(self.parent.clone())
    }
    pub fn parent_ancestors(&self) -> impl Iterator<Item = SyntaxNode<L>> + use<L> {
        self.parent.ancestors()
    }
    pub fn text(&self) -> &str {
        self.green().text()
    }
    pub fn text_range(&self) -> TextRange {
        TextRange::at(
            self.parent.row().start + self.slot().at,
            self.green().text_len(),
        )
    }
    pub fn next_token(&self) -> Option<Self> {
        let right = self.next_sibling_or_token().or_else(|| {
            self.parent_ancestors()
                .find_map(|n| n.next_sibling_or_token())
        })?;
        right.first_token()
    }
    pub fn prev_token(&self) -> Option<Self> {
        let left = self.prev_sibling_or_token().or_else(|| {
            self.parent_ancestors()
                .find_map(|n| n.prev_sibling_or_token())
        })?;
        left.last_token()
    }
}

macro_rules! siblings {
    () => {
        pub fn next_sibling_or_token(&self) -> Option<SyntaxElement<L>> {
            self.parent()?.element(self.index() + 1)
        }
        pub fn prev_sibling_or_token(&self) -> Option<SyntaxElement<L>> {
            self.parent()?.element(self.index().checked_sub(1)?)
        }
    };
}
impl<L: Language> SyntaxNode<L> {
    siblings!();
}
impl<L: Language> SyntaxToken<L> {
    siblings!();
}
impl<L: Language> SyntaxElement<L> {
    siblings!();
    pub fn index(&self) -> usize {
        match self {
            Self::Node(n) => n.index(),
            Self::Token(t) => t.index(),
        }
    }
    pub fn parent(&self) -> Option<SyntaxNode<L>> {
        match self {
            Self::Node(n) => n.parent(),
            Self::Token(t) => t.parent(),
        }
    }
    pub fn kind(&self) -> L::Kind {
        match self {
            Self::Node(n) => n.kind(),
            Self::Token(t) => t.kind(),
        }
    }
    pub fn text_range(&self) -> TextRange {
        match self {
            Self::Node(n) => n.text_range(),
            Self::Token(t) => t.text_range(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct SyntaxElementChildren<L: Language> {
    parent: SyntaxNode<L>,
    slots: std::ops::Range<usize>,
}
impl<L: Language> Iterator for SyntaxElementChildren<L> {
    type Item = SyntaxElement<L>;
    fn next(&mut self) -> Option<Self::Item> {
        self.parent.element(self.slots.next()?)
    }
    fn nth(&mut self, i: usize) -> Option<Self::Item> {
        self.parent.element(self.slots.nth(i)?)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.slots.size_hint()
    }
}
impl<L: Language> DoubleEndedIterator for SyntaxElementChildren<L> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.parent.element(self.slots.next_back()?)
    }
}
impl<L: Language> ExactSizeIterator for SyntaxElementChildren<L> {}

#[derive(Clone, Debug)]
pub struct SyntaxNodeChildren<L: Language>(SyntaxElementChildren<L>);
impl<L: Language> Iterator for SyntaxNodeChildren<L> {
    type Item = SyntaxNode<L>;
    fn next(&mut self) -> Option<Self::Item> {
        self.0.find_map(NodeOrToken::into_node)
    }
}
impl<L: Language> DoubleEndedIterator for SyntaxNodeChildren<L> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.by_ref().rev().find_map(NodeOrToken::into_node)
    }
}

// Compiler maps key a shared fragment by its address and byte position.
// Keep that equality even when two handles were opened on separate roots.
macro_rules! identity {
    ($handle:ident, $data:ident, $fragment:expr) => {
        impl<L: Language> $handle<L> {
            fn key(&self) -> (*const $data, TextSize) {
                ($fragment(self), self.text_range().start())
            }
        }
        impl<L: Language> PartialEq for $handle<L> {
            fn eq(&self, other: &Self) -> bool {
                self.key() == other.key()
            }
        }
        impl<L: Language> Eq for $handle<L> {}
        impl<L: Language> Hash for $handle<L> {
            fn hash<H: Hasher>(&self, h: &mut H) {
                self.key().hash(h)
            }
        }
    };
}
identity!(SyntaxNode, GreenNodeData, |n: &Self| &*n.row().green
    as *const _);
identity!(SyntaxToken, GreenTokenData, |t: &Self| t.green()
    as *const _);
impl<L: Language> fmt::Display for SyntaxToken<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.text())
    }
}
impl<L: Language> fmt::Display for SyntaxNode<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.row().green.fmt(f)
    }
}
pub struct SyntaxText<L: Language>(SyntaxNode<L>);
impl<L: Language> fmt::Display for SyntaxText<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}
impl<L: Language> SyntaxText<L> {
    pub fn for_each_chunk(&self, mut emit: impl FnMut(&str)) {
        let Ok(()) = self.0.row().green.chunks(|s| {
            emit(s);
            Ok::<_, std::convert::Infallible>(())
        });
    }
}
impl<L: Language> PartialEq<&str> for SyntaxText<L> {
    fn eq(&self, s: &&str) -> bool {
        let mut rest = Some(*s);
        self.for_each_chunk(|part| rest = rest.and_then(|t| t.strip_prefix(part)));
        rest == Some("")
    }
}
impl<L: Language> fmt::Debug for SyntaxText<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl<L: Language> From<SyntaxToken<L>> for SyntaxElement<L> {
    fn from(token: SyntaxToken<L>) -> Self {
        Self::Token(token)
    }
}
impl<L: Language> From<SyntaxNode<L>> for SyntaxElement<L> {
    fn from(node: SyntaxNode<L>) -> Self {
        Self::Node(node)
    }
}
impl<L: Language> SyntaxElement<L> {
    pub fn ancestors(&self) -> impl Iterator<Item = SyntaxNode<L>> + use<L> {
        let start = match self {
            Self::Node(node) => Some(node.clone()),
            Self::Token(token) => token.parent(),
        };
        std::iter::successors(start, SyntaxNode::parent)
    }
}
impl<L: Language> SyntaxText<L> {
    pub fn len(&self) -> TextSize {
        self.0.row().green.text_len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == TextSize::default()
    }
}

// The parser's recovery fixtures also exercise the formatted CST.
impl<L: Language> fmt::Debug for SyntaxNode<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !f.alternate() {
            return write!(f, "{:?}@{:?}", self.kind(), self.text_range());
        }
        let mut width = 0usize;
        for event in self.preorder_with_tokens() {
            let WalkEvent::Enter(part) = event else {
                width -= 2;
                continue;
            };
            write!(f, "{:width$}", "")?;
            match part {
                NodeOrToken::Node(node) => writeln!(f, "{node:?}")?,
                NodeOrToken::Token(token) => writeln!(f, "{token:?}")?,
            }
            width += 2;
        }
        Ok(())
    }
}
impl<L: Language> fmt::Debug for SyntaxToken<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = self.text();
        write!(f, "{:?}@{:?} ", self.kind(), self.text_range())?;
        if text.len() >= 25 {
            let stop = text.ceil_char_boundary(21);
            write!(f, "{:?}", format!("{} ...", &text[..stop]))
        } else {
            write!(f, "{text:?}")
        }
    }
}
