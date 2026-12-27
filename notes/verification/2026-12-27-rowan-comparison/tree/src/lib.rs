//! Isolated read-only CST experiment. The compiler imports this crate under
//! the name of the dependency it replaces in a separate checkout.
#![forbid(unsafe_code)]

pub mod ast;
mod green;
mod index;
mod walk;
pub use green::*;
pub use index::*;
pub use text_size::{TextRange, TextSize};
pub use walk::*;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct SyntaxKind(pub u16);

pub trait Language: Copy + std::fmt::Debug + Eq + Ord + std::hash::Hash + 'static {
    type Kind: Copy + std::fmt::Debug + Eq + Ord + std::hash::Hash;
    fn kind_from_raw(raw: SyntaxKind) -> Self::Kind;
    fn kind_to_raw(kind: Self::Kind) -> SyntaxKind;
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Direction {
    Next,
    Prev,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum NodeOrToken<N, T> {
    Node(N),
    Token(T),
}

impl<N, T> NodeOrToken<N, T> {
    pub fn into_node(self) -> Option<N> {
        if let Self::Node(n) = self {
            Some(n)
        } else {
            None
        }
    }
    pub fn into_token(self) -> Option<T> {
        if let Self::Token(t) = self {
            Some(t)
        } else {
            None
        }
    }
    pub fn as_node(&self) -> Option<&N> {
        if let Self::Node(n) = self {
            Some(n)
        } else {
            None
        }
    }
    pub fn as_token(&self) -> Option<&T> {
        if let Self::Token(t) = self {
            Some(t)
        } else {
            None
        }
    }
}
