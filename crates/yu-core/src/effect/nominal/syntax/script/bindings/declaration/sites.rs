//! Only the relative offsets live in the reusable declaration. Each new
//! definition opens its parameter and read locations independently.
use super::super::Reference;
use super::{Declaration, K, Node, Param, ParameterShape, Rc, TextRange, TextSize};
use std::{cell::OnceCell, ops::Deref};
use yu_syntax::SyntaxToken;

#[derive(Clone)]
pub(in super::super::super) enum Sites<T> {
    Current(Vec<T>),
    Deferred {
        item: Node,
        saved: Rc<Declaration>,
        opened: OnceCell<Vec<T>>,
    },
}

impl<T> From<Vec<T>> for Sites<T> {
    fn from(values: Vec<T>) -> Self {
        Self::Current(values)
    }
}

impl<T: Site> Sites<T> {
    pub(super) fn deferred(saved: &Rc<Declaration>, item: &Node) -> Self {
        if T::count(saved) == 0 {
            return Self::Current(Vec::new());
        }
        Self::Deferred {
            item: item.clone(),
            saved: saved.clone(),
            opened: OnceCell::new(),
        }
    }

    pub fn len(&self) -> usize {
        match self {
            Self::Current(values) => values.len(),
            Self::Deferred { saved, .. } => T::count(saved),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl<T: Site> Deref for Sites<T> {
    type Target = Vec<T>;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Current(values) => values,
            Self::Deferred {
                item,
                saved,
                opened,
            } => opened.get_or_init(|| T::open(saved, item)),
        }
    }
}

impl<'a, T: Site> IntoIterator for &'a Sites<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

pub(in super::super::super) trait Site: Sized {
    fn count(saved: &Declaration) -> usize;
    fn open(saved: &Declaration, item: &Node) -> Vec<Self>;
}

// record accepts only nonempty sites inside this item. Its identical
// green tree has the same token at each byte offset, even after a move.
fn at(item: &Node, offset: TextSize) -> SyntaxToken {
    let byte = item.text_range().start() + offset;
    item.covering_element(TextRange::at(byte, 1.into()))
        .into_token()
        .expect("a byte of the retained declaration belongs to a token")
}

impl Site for Param {
    fn count(saved: &Declaration) -> usize {
        saved.params.len()
    }

    fn open(saved: &Declaration, item: &Node) -> Vec<Self> {
        #[cfg(test)]
        OPENED.with(|n| n.set((n.get().0 + 1, n.get().1)));
        saved
            .params
            .iter()
            .map(|&offset| {
                let Some(offset) = offset else {
                    return Self::Unit;
                };
                let node = at(item, offset)
                    .parent_ancestors()
                    .find(|n| n.kind() == K::Pattern)
                    .expect("retained direct parameter pattern");
                debug_assert_eq!(
                    node.text_range().start(),
                    item.text_range().start() + offset
                );
                Self::Pattern {
                    node,
                    effective: ParameterShape::Direct,
                    optional_record: false,
                    computation: false,
                    binds_only: OnceCell::new(),
                }
            })
            .collect()
    }
}

impl Site for Reference {
    fn count(saved: &Declaration) -> usize {
        saved.reads.len()
    }

    fn open(saved: &Declaration, item: &Node) -> Vec<Self> {
        #[cfg(test)]
        OPENED.with(|n| n.set((n.get().0, n.get().1 + 1)));
        saved
            .reads
            .iter()
            .map(|&offset| Reference::Exact(at(item, offset)))
            .collect()
    }
}

#[cfg(test)]
thread_local! {
    static OPENED: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

#[cfg(test)]
impl Declaration {
    pub(in super::super::super) fn take_opened_lists() -> (usize, usize) {
        OPENED.with(|n| n.take())
    }
}
