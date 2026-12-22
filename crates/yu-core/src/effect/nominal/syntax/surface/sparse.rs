//! Demand.selected_sites. Walk immutable occurrences in preorder and open
//! cursors on demand. Prefer Rowan's usual preorder for dense selections.
use super::{Diagnostic, K, Node};
use rowan::{Children, Language, NodeOrToken, SyntaxNodeChildren};
use yu_syntax::YulangLanguage;

pub(in super::super) fn visit_selected(
    root: &Node,
    want: impl Fn(K, bool) -> bool,
    mut visit: impl FnMut(Node, bool) -> Result<(), Diagnostic>,
) -> Result<(), Diagnostic> {
    let green = root.green();
    let mut frames = Vec::<Frame>::new();
    let mut path = Vec::<(Node, Option<SyntaxNodeChildren<YulangLanguage>>)>::new();
    let mut node = &*green;
    let mut index = 0;
    'enter: loop {
        let kind = YulangLanguage::kind_from_raw(node.kind());
        let in_row = kind == K::BracketRow || frames.last().is_some_and(|f| f.in_row);
        frames.push(Frame {
            children: node.children().enumerate(),
            index,
            in_row,
        });
        if want(kind, in_row) {
            // Resume the child iterator of the closest materialized
            // ancestor. Each cursor advances only to the right. Even
            // zero-width siblings have distinct indices.
            if path.is_empty() {
                path.push((root.clone(), None));
            }
            for frame in &frames[path.len()..] {
                let (parent, children) = path.last_mut().unwrap();
                let next = children
                    .get_or_insert_with(|| parent.children())
                    .find(|n| n.index() == frame.index)
                    .unwrap();
                path.push((next, None));
            }
            visit(path.last().unwrap().0.clone(), in_row)?;
        }
        while let Some(f) = frames.last_mut() {
            for (i, child) in &mut f.children {
                if let NodeOrToken::Node(n) = child {
                    node = n;
                    index = i;
                    continue 'enter;
                }
            }
            frames.pop();
            path.truncate(frames.len());
        }
        return Ok(());
    }
}

struct Frame<'a> {
    children: std::iter::Enumerate<Children<'a>>,
    index: usize,
    in_row: bool,
}

#[cfg(test)]
mod tests {
    use super::*;
    use rowan::{GreenNode, GreenToken, WalkEvent};

    fn compare(root: &Node, want: impl Fn(K, bool) -> bool) {
        let mut all = Vec::new();
        let mut rows = 0;
        for event in root.preorder() {
            match event {
                WalkEvent::Enter(n) => {
                    rows += usize::from(n.kind() == K::BracketRow);
                    if want(n.kind(), rows != 0) {
                        all.push((n, rows != 0));
                    }
                }
                WalkEvent::Leave(n) => rows -= usize::from(n.kind() == K::BracketRow),
            }
        }
        let mut i = 0;
        visit_selected(root, want, |n, row| {
            let (other, inside) = &all[i];
            assert_eq!(row, *inside);
            assert_eq!(&n, other);
            assert!(
                n.ancestors()
                    .map(|n| n.index())
                    .eq(other.ancestors().map(|n| n.index()))
            );
            i += 1;
            Ok(())
        })
        .unwrap();
        assert_eq!(i, all.len());
    }

    #[test]
    fn occurrences_keep_parents_rows_and_adjacent_empty_ranges() {
        let leaf = GreenNode::new(
            K::TypeExpression.into(),
            [GreenToken::new(K::Identifier.into(), "値").into()],
        );
        let blank = GreenNode::new(K::TypeExpression.into(), []);
        let branch = GreenNode::new(
            K::BracketRow.into(),
            [
                blank.clone().into(),
                blank.clone().into(),
                leaf.clone().into(),
            ],
        );
        let nested = GreenNode::new(
            K::BracketRow.into(),
            [branch.clone().into(), leaf.clone().into()],
        );
        let root = Node::new_root(GreenNode::new(
            K::OperatorChain.into(),
            [
                GreenToken::new(K::Whitespace.into(), " ").into(),
                leaf.clone().into(),
                branch.into(),
                nested.into(),
                leaf.into(),
                blank.into(),
            ],
        ));
        for node in root.descendants() {
            compare(&node, |_, _| true);
            compare(&node, |k, _| k == K::TypeExpression);
            compare(&node, |k, row| k == K::TypeExpression && !row);
        }
    }

    #[test]
    fn bundled_annotations_and_handler_arms_match_full_preorder() {
        use super::super::super::prelude::{Prelude, ScriptModule};
        let lib = Prelude::standard().unwrap();
        let module = ScriptModule::Typeset.load(&lib).unwrap();
        let root = Node::new_root(module.root.clone());
        for item in root.children() {
            compare(&item, |k, _| matches!(k, K::TypeExpression | K::CatchArm));
            compare(&item, |k, _| k == K::CatchArm);
        }
    }
}
