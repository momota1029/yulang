//! Demand.selected_sites. Walk immutable occurrences in preorder and open
//! cursors on demand. Prefer Rowan's usual preorder for dense selections.
use super::{Diagnostic, K, Node};
use rowan::{Children, Language, NodeOrToken};
use smallvec::SmallVec;
use yu_syntax::YulangLanguage;

pub(in super::super) fn visit_selected(
    root: &Node,
    want: impl Fn(K, bool) -> bool,
    visit: impl FnMut(Node, bool) -> Result<(), Diagnostic>,
) -> Result<(), Diagnostic> {
    visit_matching(root, |k, row, _| want(k, row), visit)
}

pub(in super::super) fn visit_matching(
    root: &Node,
    want: impl Fn(K, bool, &rowan::GreenNodeData) -> bool,
    visit: impl FnMut(Node, bool) -> Result<(), Diagnostic>,
) -> Result<(), Diagnostic> {
    walk(
        root,
        false,
        |row, kind| row || kind == K::BracketRow,
        want,
        visit,
    )
}

// SiteContext.site_exact. An act or companion requires an intervening
// binding statement. A cast alone suffices. Roles and impls start over.
#[derive(Clone, Copy)]
enum Member {
    Outside,
    NeedsBinding,
    Inside,
}

impl Member {
    fn push(self, kind: K) -> Self {
        match kind {
            K::BindingStatement if matches!(self, Self::NeedsBinding) => Self::Inside,
            K::RoleDeclaration | K::ImplDeclaration => Self::Outside,
            K::DeclarationCompanion | K::ActDeclaration => Self::NeedsBinding,
            K::CastDeclaration => Self::Inside,
            _ => self,
        }
    }
}

fn pattern_site(kind: K) -> bool {
    matches!(
        kind,
        K::PatternTypeAnnotation | K::BindingHeader | K::LambdaExpression
    )
}

// SiteContext.fused_eq. Pattern checks run immediately. Only after all
// succeed may the caller check the queued names, in this item's preorder.
pub(in super::super) fn visit_written_sites(
    root: &Node,
    linked: bool,
    needs_check: impl Fn(K, &rowan::GreenNodeData) -> bool,
    mut pattern: impl FnMut(Node) -> Result<(), Diagnostic>,
) -> Result<SmallVec<[Node; 4]>, Diagnostic> {
    let mut types = SmallVec::new();
    let selected =
        |kind, node: &rowan::GreenNodeData| pattern_site(kind) && needs_check(kind, node);
    if !linked {
        walk(
            root,
            (),
            |_, _| (),
            |kind, _, node| selected(kind, node),
            |node, _| pattern(node),
        )?;
        return Ok(types);
    }
    // The item can start inside a declaration. Only the row test is
    // restricted to the visited subtree.
    let outer: SmallVec<[K; 8]> = root.ancestors().skip(1).map(|n| n.kind()).collect();
    let member = outer.into_iter().rev().fold(Member::Outside, Member::push);
    walk(
        root,
        (member, false),
        |(scope, row), kind| (scope.push(kind), row || kind == K::BracketRow),
        |kind, (scope, row), node| {
            selected(kind, node)
                || !row
                    && (kind == K::TypePathTail
                        || kind == K::TypeExpression && matches!(scope, Member::Inside))
        },
        |node, _| {
            if pattern_site(node.kind()) {
                pattern(node)
            } else {
                types.push(node);
                Ok(())
            }
        },
    )?;
    Ok(types)
}

// Keep the existing row-only visitors independent of member selection.
fn walk<C: Copy>(
    root: &Node,
    initial: C,
    push: impl Fn(C, K) -> C,
    want: impl Fn(K, C, &rowan::GreenNodeData) -> bool,
    mut visit: impl FnMut(Node, C) -> Result<(), Diagnostic>,
) -> Result<(), Diagnostic> {
    let green = root.green();
    let mut frames = Vec::<Frame<C>>::new();
    let mut path = Vec::<(Node, Option<Node>)>::new();
    let mut node = &*green;
    let mut index = 0;
    'enter: loop {
        let kind = YulangLanguage::kind_from_raw(node.kind());
        let context = push(frames.last().map_or(initial, |f| f.context), kind);
        frames.push(Frame {
            children: node.children().enumerate(),
            index,
            context,
        });
        if want(kind, context, node) {
            // Resume at the closest materialized ancestor. Skipping
            // a declaration body must not create its first cursor.
            if path.is_empty() {
                path.push((root.clone(), None));
            }
            for frame in &frames[path.len()..] {
                let (parent, last) = path.last_mut().unwrap();
                let next = super::super::next_selected_child(parent, last, frame.index).unwrap();
                path.push((next, None));
            }
            visit(path.last().unwrap().0.clone(), context)?;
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

struct Frame<'a, C> {
    children: std::iter::Enumerate<Children<'a>>,
    index: usize,
    context: C,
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

    fn member_type(ty: &Node) -> bool {
        let mut binding = false;
        for node in ty.ancestors().skip(1) {
            match node.kind() {
                K::BindingStatement => binding = true,
                K::RoleDeclaration | K::ImplDeclaration => return false,
                K::DeclarationCompanion | K::ActDeclaration => return binding,
                K::CastDeclaration => return true,
                _ => (),
            }
        }
        false
    }

    fn tree<const N: usize>(kind: K, children: [GreenNode; N]) -> GreenNode {
        GreenNode::new(kind.into(), children.map(NodeOrToken::Node))
    }

    #[test]
    fn written_sites_keep_outer_members_but_only_rows_inside_the_item() {
        let ty = tree(K::TypeExpression, [tree(K::TypePathTail, [])]);
        let binding = tree(
            K::BindingStatement,
            [
                tree(
                    K::BindingHeader,
                    [tree(K::PatternTypeAnnotation, [ty.clone()])],
                ),
                tree(K::BracketRow, [ty.clone(), tree(K::LambdaExpression, [])]),
                tree(K::ImplDeclaration, [ty.clone()]),
                tree(K::ActDeclaration, [ty.clone()]),
                ty.clone(),
            ],
        );
        let root = Node::new_root(tree(
            K::Root,
            [
                tree(K::DeclarationCompanion, [ty.clone(), binding.clone()]),
                tree(
                    K::CastDeclaration,
                    [tree(K::RoleDeclaration, [binding.clone()]), ty],
                ),
                tree(K::ActDeclaration, [binding.clone()]),
                binding,
            ],
        ));
        for item in root.descendants() {
            for linked in [false, true] {
                let mut expected_types = Vec::new();
                let mut expected_patterns = Vec::new();
                for n in item.descendants() {
                    if matches!(
                        n.kind(),
                        K::BindingHeader | K::LambdaExpression | K::PatternTypeAnnotation
                    ) {
                        expected_patterns.push(n.clone());
                    }
                    if linked
                        && (n.kind() == K::TypePathTail
                            || n.kind() == K::TypeExpression && member_type(&n))
                        && !n
                            .ancestors()
                            .take_while(|a| a != &item)
                            .chain([item.clone()])
                            .any(|a| a.kind() == K::BracketRow)
                    {
                        expected_types.push(n);
                    }
                }
                let mut patterns = Vec::new();
                let types = visit_written_sites(
                    &item,
                    linked,
                    |_, _| true,
                    |n| {
                        patterns.push(n);
                        Ok(())
                    },
                )
                .unwrap();
                let path = |n: &Node| n.ancestors().map(|a| a.index()).collect::<Vec<_>>();
                assert!(
                    patterns
                        .iter()
                        .map(path)
                        .eq(expected_patterns.iter().map(path))
                );
                assert!(types.iter().map(path).eq(expected_types.iter().map(path)));
            }
        }
    }

    #[test]
    fn a_pattern_error_precedes_pending_types_and_stops_the_walk() {
        use super::super::Cause;
        let root = Node::new_root(tree(
            K::CastDeclaration,
            [
                tree(K::TypeExpression, []),
                tree(K::BindingHeader, []),
                tree(K::LambdaExpression, []),
            ],
        ));
        let result = visit_written_sites(
            &root,
            true,
            |_, _| true,
            |node| {
                assert_eq!(node.kind(), K::BindingHeader);
                Err(Diagnostic::new(0..0, Cause::RefutableParameter))
            },
        );
        assert!(matches!(
            result.unwrap_err().cause,
            Cause::RefutableParameter
        ));
    }

    #[test]
    fn projection_tracks_binding_barriers_and_member_scopes() {
        use super::super::{Cause, project_root};
        let ty = tree(K::TypeExpression, []);
        let pattern = tree(K::Pattern, [tree(K::RuleExpression, [])]);
        for owner in [
            K::DeclarationCompanion,
            K::CastDeclaration,
            K::ActDeclaration,
        ] {
            let root = tree(owner, [tree(K::RoleDeclaration, [ty.clone()])]);
            assert!(project_root(&root, "").unwrap().sites.needs_site_checks);
        }
        let outside = tree(K::Root, [tree(K::CastDeclaration, []), ty]);
        assert!(!project_root(&outside, "").unwrap().sites.needs_site_checks);
        for binder in [K::BindingHeader, K::LambdaExpression] {
            for stop in [K::OperatorChain, K::CaseArm, K::CatchArm] {
                let branch = tree(stop, [pattern.clone()]);
                assert!(project_root(&tree(binder, [branch.clone()]), "").is_ok());
                let root = tree(binder, [branch, pattern.clone()]);
                assert!(matches!(
                    project_root(&root, "").err().unwrap().cause,
                    Cause::RefutableParameter
                ));
            }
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
