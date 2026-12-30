//! ClosedReceivers.Packed. Preorder keeps declaration order without
//! nesting Rust values. The layout on each head supplies its arity.
use super::*;

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug)]
pub(in super::super) struct Packed(Arc<[Head]>);

impl Packed {
    pub(super) fn collect(g: &Graph, root: Id, left: &mut usize) -> Option<Self> {
        let mut pending = vec![root];
        let mut heads = Vec::new();
        while let Some(id) = pending.pop() {
            // One nominal and one argument tuple, even for a shared path.
            *left = left.checked_sub(2)?;
            let (head, args) = g.variants.get(&id)?;
            let items = g.products.get(args)?;
            if !g.closed_nominals.contains(&id) || items.len() != head.layout.as_ref()?.arity {
                return None;
            }
            pending.extend(items.values().rev().copied());
            heads.push(head.clone());
        }
        Some(Self(heads.into()))
    }

    pub(in super::super) fn open(&self, g: &mut Graph, pos: bool) -> Id {
        let mut stack = Vec::new();
        for head in self.0.iter().rev() {
            let arity = head.layout.as_ref().unwrap().arity;
            let args = (0..arity)
                .map(|i| (Field::Index(i), stack.pop().unwrap()))
                .collect();
            let tuple = g.port();
            g.product(tuple, args, pos);
            stack.push(g.variant(head.clone(), tuple, pos));
        }
        debug_assert_eq!(stack.len(), 1);
        stack[0]
    }

    pub(in super::super) fn head(&self) -> &Head {
        &self.0[0]
    }

    // Append each fragment once. Rebuilding a String for each parent
    // copies a skewed type quadratically.
    pub(in super::super) fn text(&self) -> String {
        let mut text = String::new();
        let mut pending = Vec::new();
        for head in self.0.iter() {
            text.push_str(&head.name);
            let layout = head.layout.as_ref().unwrap();
            if layout.arity > 0 {
                let parens = layout.arity > 1 || !layout.nested();
                if layout.arity == 1 {
                    text.push(' ');
                }
                if parens {
                    text.push('(');
                }
                pending.push((layout.arity, parens));
                continue;
            }
            while let Some((n, parens)) = pending.pop() {
                if n > 1 {
                    text.push_str(", ");
                    pending.push((n - 1, parens));
                    break;
                }
                if parens {
                    text.push(')');
                }
            }
        }
        debug_assert!(pending.is_empty());
        text
    }
}
