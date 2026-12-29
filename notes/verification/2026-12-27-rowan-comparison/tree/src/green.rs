//! Shared immutable fragments. Offsets and node counts are relative to
//! the owning fragment and survive insertion elsewhere in a document.
use super::*;
use smallvec::SmallVec;
use smol_str::SmolStr;
use std::{
    borrow::Borrow,
    fmt,
    ops::{Deref, Range},
    sync::{Arc, Weak},
};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GreenNode(Arc<GreenNodeData>);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GreenToken(Arc<GreenTokenData>);

pub type GreenElement = NodeOrToken<GreenNode, GreenToken>;
pub type GreenElementRef<'a> = NodeOrToken<&'a GreenNodeData, &'a GreenTokenData>;

#[derive(Debug, PartialEq, Eq, Hash)]
struct Body {
    kind: SyntaxKind,
    bytes: TextSize,
    nodes: u32,
    slots: SmallVec<[Slot; 1]>,
}

#[derive(Debug, PartialEq, Eq, Hash)]
pub(crate) struct Slot {
    pub(crate) at: TextSize,
    pub(crate) before: u32,
    pub(crate) element: GreenElement,
}

// Keep address identity when callers take ownership of a borrowed fragment.
// A weak link lets us do this without reconstructing an Arc from a raw pointer.
macro_rules! fragment {
    ($owned:ident, $data:ident, $body:ty $(, $cache:ident: $type:ty)?) => {
        pub struct $data {
            owner: Weak<Self>,
            body: $body,
            // Derived data is not part of equality, hashing or formatting.
            $(#[cfg(feature = "shared-index")]
              pub(crate) $cache: $type,)?
        }
        impl $owned {
            fn wrap(body: $body) -> Self {
                Self(Arc::new_cyclic(|owner| $data {
                    owner: owner.clone(),
                    body,
                    $(#[cfg(feature = "shared-index")]
                      $cache: Default::default(),)?
                }))
            }
        }
        impl Deref for $owned {
            type Target = $data;
            fn deref(&self) -> &$data {
                &self.0
            }
        }
        impl Borrow<$data> for $owned {
            fn borrow(&self) -> &$data {
                self
            }
        }
        impl ToOwned for $data {
            type Owned = $owned;
            fn to_owned(&self) -> $owned {
                $owned(self.owner.upgrade().unwrap())
            }
        }
        impl PartialEq for $data {
            fn eq(&self, other: &Self) -> bool {
                std::ptr::eq(self, other) || self.body == other.body
            }
        }
        impl Eq for $data {}
        impl std::hash::Hash for $data {
            fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
                self.body.hash(h);
            }
        }
        impl fmt::Debug for $data {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                self.body.fmt(f)
            }
        }
    };
}
fragment!(GreenNode, GreenNodeData, Body,
    descendants: once_cell::race::OnceBox<Vec<crate::index::Occurrence>>);
fragment!(GreenToken, GreenTokenData, (SyntaxKind, SmolStr));

impl GreenNode {
    pub fn new(kind: SyntaxKind, children: impl IntoIterator<Item = GreenElement>) -> Self {
        let mut bytes = TextSize::default();
        let mut nodes = 1u32;
        let slots = children
            .into_iter()
            .map(|element| {
                let at = bytes;
                let before = nodes;
                bytes += element.text_len();
                if let NodeOrToken::Node(n) = &element {
                    nodes = nodes.checked_add(n.nodes()).unwrap();
                }
                Slot {
                    at,
                    before,
                    element,
                }
            })
            .collect();
        Self::wrap(Body {
            kind,
            bytes,
            nodes,
            slots,
        })
    }
}
impl GreenToken {
    pub fn new(kind: SyntaxKind, text: &str) -> Self {
        Self::wrap((kind, SmolStr::new(text)))
    }
}

impl GreenNodeData {
    pub fn kind(&self) -> SyntaxKind {
        self.body.kind
    }
    pub fn text_len(&self) -> TextSize {
        self.body.bytes
    }
    pub(crate) fn nodes(&self) -> u32 {
        self.body.nodes
    }
    #[inline]
    pub(crate) fn slots(&self) -> &[Slot] {
        &self.body.slots
    }
    pub fn children(&self) -> Children<'_> {
        Children(self.slots().iter())
    }
    pub fn replace_child(&self, i: usize, e: GreenElement) -> GreenNode {
        self.splice_children(i..i + 1, [e])
    }
    pub fn splice_children(
        &self,
        range: Range<usize>,
        add: impl IntoIterator<Item = GreenElement>,
    ) -> GreenNode {
        let slots = self.slots();
        assert!(range.start <= range.end);
        let left = slots[..range.start].iter();
        let right = slots[range.end..].iter();
        GreenNode::new(
            self.kind(),
            left.map(|s| s.element.clone())
                .chain(add)
                .chain(right.map(|s| s.element.clone())),
        )
    }
}
impl GreenTokenData {
    pub fn kind(&self) -> SyntaxKind {
        self.body.0
    }
    pub fn text(&self) -> &str {
        &self.body.1
    }
    pub fn text_len(&self) -> TextSize {
        TextSize::of(self.text())
    }
}
impl From<GreenNode> for GreenElement {
    fn from(n: GreenNode) -> Self {
        Self::Node(n)
    }
}
impl From<GreenToken> for GreenElement {
    fn from(t: GreenToken) -> Self {
        Self::Token(t)
    }
}

impl GreenElement {
    pub fn as_ref(&self) -> GreenElementRef<'_> {
        match self {
            Self::Node(n) => NodeOrToken::Node(n),
            Self::Token(t) => NodeOrToken::Token(t),
        }
    }
    pub fn kind(&self) -> SyntaxKind {
        self.as_ref().kind()
    }
    pub fn text_len(&self) -> TextSize {
        self.as_ref().text_len()
    }
}
impl GreenElementRef<'_> {
    pub fn kind(&self) -> SyntaxKind {
        match self {
            Self::Node(n) => n.kind(),
            Self::Token(t) => t.kind(),
        }
    }
    pub fn text_len(&self) -> TextSize {
        match self {
            Self::Node(n) => n.text_len(),
            Self::Token(t) => t.text_len(),
        }
    }
    pub fn to_owned(&self) -> GreenElement {
        match *self {
            Self::Node(n) => n.to_owned().into(),
            Self::Token(t) => t.to_owned().into(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Children<'a>(std::slice::Iter<'a, Slot>);
impl<'a> Iterator for Children<'a> {
    type Item = GreenElementRef<'a>;
    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(|s| s.element.as_ref())
    }
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        self.0.nth(n).map(|s| s.element.as_ref())
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}
impl DoubleEndedIterator for Children<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back().map(|s| s.element.as_ref())
    }
}
impl ExactSizeIterator for Children<'_> {}

#[derive(Clone, Copy, Debug)]
pub struct Checkpoint(usize);

#[derive(Default)]
pub struct GreenNodeBuilder<'a> {
    frames: Vec<(SyntaxKind, usize)>,
    children: Vec<GreenElement>,
    marker: std::marker::PhantomData<&'a ()>,
}
impl GreenNodeBuilder<'_> {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn start_node(&mut self, kind: SyntaxKind) {
        self.start_node_at(self.checkpoint(), kind);
    }
    pub fn checkpoint(&self) -> Checkpoint {
        Checkpoint(self.children.len())
    }
    pub fn start_node_at(&mut self, checkpoint: Checkpoint, kind: SyntaxKind) {
        let i = checkpoint.0;
        assert!(
            i <= self.children.len() && self.frames.last().is_none_or(|&(_, start)| start <= i)
        );
        self.frames.push((kind, i));
    }
    pub fn token(&mut self, kind: SyntaxKind, text: &str) {
        self.children.push(GreenToken::new(kind, text).into());
    }
    pub fn finish_node(&mut self) {
        let (kind, start) = self.frames.pop().unwrap();
        let n = GreenNode::new(kind, self.children.drain(start..));
        self.children.push(n.into());
    }
    pub fn finish(mut self) -> GreenNode {
        assert!(self.frames.is_empty() && self.children.len() == 1);
        self.children.pop().unwrap().into_node().unwrap()
    }
}

impl GreenNodeData {
    pub fn remove_child(&self, index: usize) -> GreenNode {
        self.splice_children(index..index + 1, [])
    }
    pub(crate) fn chunks<E>(&self, mut emit: impl FnMut(&str) -> Result<(), E>) -> Result<(), E> {
        let mut stack = SmallVec::<[Children<'_>; 8]>::new();
        stack.push(self.children());
        while let Some(children) = stack.last_mut() {
            match children.next() {
                Some(NodeOrToken::Token(t)) => emit(t.text())?,
                Some(NodeOrToken::Node(n)) => stack.push(n.children()),
                None => {
                    stack.pop();
                }
            }
        }
        Ok(())
    }
}
impl fmt::Display for GreenNodeData {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.chunks(|s| f.write_str(s))
    }
}
impl fmt::Display for GreenNode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&**self, f)
    }
}
impl fmt::Display for GreenTokenData {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.text())
    }
}
impl fmt::Display for GreenToken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.text())
    }
}
impl<N: fmt::Display, T: fmt::Display> fmt::Display for NodeOrToken<N, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Node(n) => n.fmt(f),
            Self::Token(t) => t.fmt(f),
        }
    }
}

#[cfg(feature = "index-counters")]
pub mod counters;

#[cfg(all(test, feature = "shared-index"))]
mod tests;
