//! A verified flat splice keeps every old green statement. Share the
//! current file's offsets between the linker, library and header checker.
//! A full pass can still request the ordinary contiguous stream.
use super::{K, Node, Rc};
use rowan::{GreenNode, GreenNodeData, Language, TextRange};
use std::cell::OnceCell;
use yu_syntax::YulangLanguage;

#[derive(Clone)]
pub(in super::super) enum Statements {
    Ready(Vec<Node>),
    Indexed(Rc<Flat>),
}

pub(in super::super) struct Flat {
    root: Node,
    green: GreenNode,
    slots: Vec<(TextRange, OnceCell<Node>)>,
    all: OnceCell<Vec<Node>>,
}

impl Flat {
    // local::flat certified alternating statements and single LF tokens.
    // Statement text lengths and Rowan offsets are both measured in bytes.
    pub(in super::super) fn new(root: &Node) -> Rc<Self> {
        let green = root.green().into_owned();
        let mut slots = Vec::with_capacity(green.children().len().div_ceil(2));
        let mut end = root.text_range().start();
        for part in green.children().step_by(2) {
            let node = part.into_node().expect("flat statement");
            let start = end + rowan::TextSize::from(u32::from(!slots.is_empty()));
            let range = TextRange::at(start, node.text_len());
            debug_assert!(!range.is_empty());
            end = range.end();
            slots.push((range, OnceCell::new()));
        }
        Rc::new(Self {
            root: root.clone(),
            green,
            slots,
            all: OnceCell::new(),
        })
    }

    pub(in super::super) fn nodes(&self) -> impl Iterator<Item = &GreenNodeData> {
        self.green
            .children()
            .step_by(2)
            .map(|part| part.into_node().expect("flat statement"))
    }

    pub(in super::super) fn item(&self, i: usize) -> &Node {
        if let Some(all) = self.all.get() {
            return &all[i];
        }
        let (range, slot) = &self.slots[i];
        slot.get_or_init(|| {
            #[cfg(test)]
            OPENED.with(|n| n.set(n.get() + 1));
            let item = self
                .root
                .child_or_token_at_range(*range)
                .and_then(rowan::NodeOrToken::into_node)
                .expect("range of current flat statement");
            debug_assert_eq!(item.index(), 2 * i);
            item
        })
    }
}

impl Default for Statements {
    fn default() -> Self {
        Self::Ready(Vec::new())
    }
}

impl Statements {
    pub(in super::super) fn len(&self) -> usize {
        match self {
            Self::Ready(v) => v.len(),
            Self::Indexed(f) => f.slots.len(),
        }
    }

    pub(in super::super) fn kind(&self, i: usize) -> K {
        match self {
            Self::Ready(v) => v[i].kind(),
            Self::Indexed(f) => {
                YulangLanguage::kind_from_raw(f.green.children().nth(2 * i).unwrap().kind())
            }
        }
    }

    pub(in super::super) fn get(&self, i: usize) -> Option<&Node> {
        (i < self.len()).then(|| &self[i])
    }

    pub(in super::super) fn all(&self) -> &[Node] {
        match self {
            Self::Ready(v) => v,
            Self::Indexed(f) => f.all.get_or_init(|| {
                #[cfg(test)]
                OPENED.with(|n| n.set(n.get() + f.slots.len()));
                f.root.children().collect()
            }),
        }
    }

    pub(super) fn entry(&self) -> Option<Node> {
        match self {
            Self::Ready(v) => v.first().and_then(|n| n.ancestors().last()),
            Self::Indexed(f) => Some(f.root.clone()),
        }
    }

    pub(super) fn push(&mut self, item: Node) {
        let Self::Ready(items) = self else {
            unreachable!("only module links grow")
        };
        items.push(item);
    }
}

impl std::ops::Index<usize> for Statements {
    type Output = Node;

    fn index(&self, i: usize) -> &Node {
        match self {
            Self::Ready(v) => &v[i],
            Self::Indexed(f) => f.item(i),
        }
    }
}

#[cfg(test)]
thread_local! {
    static OPENED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
impl Statements {
    pub(in super::super) fn take_opened() -> usize {
        OPENED.with(|n| n.take())
    }
}
