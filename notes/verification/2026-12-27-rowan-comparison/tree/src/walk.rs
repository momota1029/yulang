//! Depth-first event streams with explicit subtree skipping.
use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WalkEvent<T> {
    Enter(T),
    Leave(T),
}

pub struct Walk<T> {
    current: Option<WalkEvent<T>>,
    depth: usize,
    skip: bool,
    first: bool,
}
impl<T> Walk<T> {
    fn start(root: T) -> Self {
        Self {
            current: Some(WalkEvent::Enter(root)),
            depth: 0,
            skip: false,
            first: true,
        }
    }
    pub fn skip_subtree(&mut self) {
        self.skip = true;
    }
}
trait Step: Clone {
    fn down(&self) -> Option<Self>;
    fn right(&self) -> Option<Self>;
    fn up(&self) -> Option<Self>;
}
impl<L: Language> Step for SyntaxNode<L> {
    fn down(&self) -> Option<Self> {
        self.first_child()
    }
    fn right(&self) -> Option<Self> {
        self.next_sibling()
    }
    fn up(&self) -> Option<Self> {
        self.parent()
    }
}
impl<L: Language> Step for SyntaxElement<L> {
    fn down(&self) -> Option<Self> {
        self.as_node()?.first_child_or_token()
    }
    fn right(&self) -> Option<Self> {
        self.next_sibling_or_token()
    }
    fn up(&self) -> Option<Self> {
        self.parent().map(Self::Node)
    }
}
impl<T: Step> Iterator for Walk<T> {
    type Item = WalkEvent<T>;
    fn next(&mut self) -> Option<Self::Item> {
        use WalkEvent::{Enter, Leave};
        if std::mem::take(&mut self.first) {
            return self.current.clone();
        }
        let skip = std::mem::take(&mut self.skip);
        let event = match self.current.take()? {
            Enter(n) => {
                if !skip && let Some(child) = n.down() {
                    self.depth += 1;
                    Enter(child)
                } else {
                    Leave(n)
                }
            }
            Leave(_) if self.depth == 0 => return None,
            Leave(n) => {
                if let Some(right) = n.right() {
                    Enter(right)
                } else {
                    self.depth -= 1;
                    Leave(n.up()?)
                }
            }
        };
        self.current = Some(event.clone());
        Some(event)
    }
}

impl<L: Language> SyntaxNode<L> {
    pub fn preorder(&self) -> Walk<Self> {
        Walk::start(self.clone())
    }
    pub fn preorder_with_tokens(&self) -> Walk<SyntaxElement<L>> {
        Walk::start(NodeOrToken::Node(self.clone()))
    }
    pub fn descendants_with_tokens(&self) -> impl Iterator<Item = SyntaxElement<L>> + use<L> {
        self.preorder_with_tokens().filter_map(|event| match event {
            WalkEvent::Enter(x) => Some(x),
            WalkEvent::Leave(_) => None,
        })
    }
    pub fn first_token(&self) -> Option<SyntaxToken<L>> {
        self.first_child_or_token()?.first_token()
    }
    pub fn last_token(&self) -> Option<SyntaxToken<L>> {
        self.last_child_or_token()?.last_token()
    }
}
impl<L: Language> SyntaxElement<L> {
    pub fn first_token(&self) -> Option<SyntaxToken<L>> {
        self.edge(Direction::Next)
    }
    pub fn last_token(&self) -> Option<SyntaxToken<L>> {
        self.edge(Direction::Prev)
    }
    fn edge(&self, dir: Direction) -> Option<SyntaxToken<L>> {
        let mut part = self.clone();
        while let Self::Node(n) = part {
            part = match dir {
                Direction::Next => n.first_child_or_token()?,
                Direction::Prev => n.last_child_or_token()?,
            }
        }
        part.into_token()
    }
}
