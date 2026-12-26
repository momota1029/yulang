//! Locations belong to one library image. Retaining a checked object
//! shares code across edits, never a cursor into the previous file.
use super::{K, Node};
use crate::effect::nominal::syntax::script::same_tree;
use rowan::{GreenNodeData, NodeOrToken};
use std::cell::OnceCell;

pub(super) enum Site {
    Body(Node),
    Retained { item: Node, body: OnceCell<Node> },
}

impl Site {
    // Check the same two levels as binding_parts without opening either
    // cursor. same_tree includes the header and expression node kinds.
    pub(super) fn retained(
        item: Node,
        header: &GreenNodeData,
        rhs: &GreenNodeData,
    ) -> Option<Self> {
        {
            let green = item.green();
            let mut parts = green.children().filter_map(NodeOrToken::into_node);
            let head = parts.next()?;
            let body = parts.next()?;
            if parts.next().is_some()
                || body.kind() != K::BindingBody.into()
                || !same_tree(header, head)
            {
                return None;
            }
            let mut exprs = body.children().filter_map(NodeOrToken::into_node);
            if !same_tree(rhs, exprs.next()?) || exprs.next().is_some() {
                return None;
            }
        }
        Some(Self::Retained {
            item,
            body: OnceCell::new(),
        })
    }

    pub(super) fn body(&self) -> &Node {
        match self {
            Self::Body(site) => site,
            Self::Retained { item, body } => body.get_or_init(|| {
                #[cfg(test)]
                OPENED.with(|n| n.set(n.get() + 1));
                item.last_child()
                    .and_then(|b| b.first_child())
                    .expect("checked binding shape")
            }),
        }
    }

    pub(super) fn belongs_to(&self, item: &Node) -> bool {
        match self {
            Self::Body(site) => site.parent().and_then(|p| p.parent()).as_ref() == Some(item),
            Self::Retained { item: owner, .. } => owner == item,
        }
    }
}

#[cfg(test)]
thread_local! {
    static OPENED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
impl super::Library {
    pub(in super::super::super) fn take_opened_bodies() -> usize {
        OPENED.with(|n| n.take())
    }
}
