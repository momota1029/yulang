use super::*;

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

fn token(s: &str) -> GreenElement {
    GreenToken::new(SyntaxKind(0), s).into()
}

fn fragment() -> GreenNode {
    let word = GreenNode::new(SyntaxKind(1), [token("音")]);
    let nested = GreenNode::new(SyntaxKind(2), [token("("), word.into(), token(")")]);
    let gap = GreenNode::new(SyntaxKind(3), []);
    GreenNode::new(
        SyntaxKind(4),
        [gap.clone().into(), gap.into(), nested.into()],
    )
}

#[test]
fn repeated_fragment_uses_the_current_slot_and_relative_byte_offsets() {
    let f = fragment();
    let green = GreenNode::new(
        SyntaxKind(5),
        [f.clone().into(), token(" "), f.clone().into()],
    );
    let old = Node::new_root(green.clone());
    let second = old.first_child().unwrap().next_sibling().unwrap();
    assert_eq!(second.index(), 2);
    assert!(f.descendants.get().is_none());
    let gap = second.first_child().unwrap();
    let next = gap.next_sibling().unwrap();
    assert_eq!(gap, next);
    assert_eq!(next.index(), 1);
    assert_eq!(next.prev_sibling().unwrap().index(), 0);
    let nested = next.next_sibling().unwrap();
    let word = nested.first_child().unwrap();
    assert_eq!(word.text_range(), TextRange::new(7.into(), 10.into()));
    assert!(word.next_sibling().is_none());
    let rows = f.descendants.get().unwrap();
    assert_eq!(rows.len(), 4);
    assert_eq!(f, fragment());
    let new = Node::new_root(green.splice_children(0..0, [token("前")]));
    let shifted = new.last_child().unwrap();
    assert_eq!(shifted.index(), 3);
    assert_eq!(shifted.prev_sibling().unwrap().index(), 1);
    let moved = shifted.last_child().unwrap().first_child().unwrap();
    assert_eq!(moved.text_range(), TextRange::new(10.into(), 13.into()));
    assert!(std::ptr::eq(&*word.green(), &*moved.green()));
    assert_ne!(word, moved);
    assert_eq!(word.ancestors().last(), Some(old.clone()));
    assert_eq!(moved.ancestors().last(), Some(new.clone()));
    assert_eq!(old.to_string(), "(音) (音)");
    assert_eq!(new.to_string(), "前(音) (音)");
    assert_eq!(new.descendants().count(), 11);
    assert_eq!(shifted.descendants().count(), 5);
    assert_eq!(moved.ancestors().count(), 4);
    assert_eq!(
        new.covering_element(moved.text_range())
            .into_token()
            .unwrap()
            .text(),
        "音"
    );
    assert!(std::ptr::eq(
        rows,
        shifted.green().descendants.get().unwrap()
    ));
}

#[test]
fn replacing_a_fragment_gets_a_fresh_index_and_drops_the_old_one() {
    let owner = fragment();
    let weak = Arc::downgrade(&owner.0);
    let green = GreenNode::new(SyntaxKind(5), [owner.into()]);
    let old = Node::new_root(green.clone());
    let word = old.descendants().last().unwrap();
    assert_eq!(word.text_range().start(), 1.into());
    let changed = old
        .first_child()
        .unwrap()
        .green()
        .replace_child(0, token("あ"));
    assert!(changed.descendants.get().is_none());
    let new = Node::new_root(green.replace_child(0, changed.into()));
    assert_eq!(
        new.descendants().last().unwrap().text_range().start(),
        4.into()
    );
    drop((green, old));
    assert!(weak.upgrade().is_some());
    drop(word);
    assert!(weak.upgrade().is_none());
    assert_eq!(new.to_string(), "あ(音)");
}
