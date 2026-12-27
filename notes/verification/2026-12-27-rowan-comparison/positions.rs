//! Run the same assertions with either implementation linked as tree.
use tree::{
    GreenNode, GreenToken, Language, SyntaxKind, SyntaxNode, TextRange, WalkEvent,
    ast::SyntaxNodePtr,
};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum Raw {}
impl Language for Raw {
    type Kind = SyntaxKind;
    fn kind_to_raw(kind: Self::Kind) -> SyntaxKind {
        kind
    }
    fn kind_from_raw(kind: SyntaxKind) -> Self::Kind {
        kind
    }
}
type Node = SyntaxNode<Raw>;

fn fixture() -> Node {
    let word = GreenNode::new(SyntaxKind(1), [GreenToken::new(SyntaxKind(2), "音").into()]);
    let gap = GreenNode::new(SyntaxKind(3), []);
    Node::new_root(GreenNode::new(
        SyntaxKind(0),
        [
            word.clone().into(),
            gap.clone().into(),
            gap.into(),
            GreenToken::new(SyntaxKind(4), " ").into(),
            word.into(),
        ],
    ))
}

#[test]
fn old_positions_survive_a_shift_and_unmodified_fragments_are_shared() {
    let root = fixture();
    let old = root.last_child().unwrap();
    let mark = SyntaxNodePtr::new(&old);
    assert_eq!(mark.try_to_node(&root), Some(old.clone()));
    let changed = root
        .green()
        .replace_child(3, GreenToken::new(SyntaxKind(4), "   ").into());
    let next = Node::new_root(changed);
    let current = next.last_child().unwrap();
    assert!(std::ptr::eq(&*old.green(), &*current.green()));
    assert_ne!(old, current);
    assert_eq!(old.text_range(), TextRange::new(4.into(), 7.into()));
    assert_eq!(current.text_range(), TextRange::new(6.into(), 9.into()));
    assert_eq!(old.parent().unwrap().to_string(), "音 音");
    assert_eq!(mark.try_to_node(&next), None);
    assert_eq!(root.first_child(), next.first_child());
}

#[test]
fn equal_empty_children_still_have_distinct_slots() {
    let root = fixture();
    let first = root.first_child().unwrap().next_sibling().unwrap();
    let second = first.next_sibling().unwrap();
    assert_eq!(first, second);
    assert_eq!((first.index(), second.index()), (1, 2));
    assert_eq!(second.prev_sibling().unwrap().index(), 1);
    let mut walk = second.preorder_with_tokens();
    assert!(matches!(walk.next(), Some(WalkEvent::Enter(_))));
    assert!(matches!(walk.next(), Some(WalkEvent::Leave(_))));
    assert!(walk.next().is_none());
}

#[test]
fn range_and_token_edges_are_byte_based() {
    let root = fixture();
    for (i, t) in ["音", "音", "音", " ", "音", "音", "音", "音"]
        .into_iter()
        .enumerate()
    {
        let here = root
            .token_at_offset((i as u32).into())
            .right_biased()
            .unwrap();
        assert_eq!(here.text(), t);
    }
    let span = TextRange::new(2.into(), 5.into());
    assert_eq!(root.covering_element(span).into_node(), Some(root.clone()));
    let mut walk = root.preorder();
    assert!(matches!(walk.next(),Some(WalkEvent::Enter(x)) if x == root));
    walk.skip_subtree();
    assert!(matches!(walk.next(),Some(WalkEvent::Leave(x)) if x == root));
    assert!(walk.next().is_none());
}
