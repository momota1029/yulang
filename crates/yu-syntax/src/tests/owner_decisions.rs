//! Surface grammar decisions approved on 2026-12-01.
use std::sync::Arc;

use crate::{ParsedFile, SyntaxEnvironment, SyntaxKind::*, SyntaxNode, parse_file, scan_header};

fn parse(source: &str) -> ParsedFile {
    let source: Arc<str> = Arc::from(source);
    let parsed = parse_file(
        source.clone(),
        Arc::new(scan_header(source.clone())),
        Arc::new(SyntaxEnvironment::empty()),
    );
    assert_eq!(parsed.green().to_string(), &*source);
    parsed
}

fn clean(source: &str) -> SyntaxNode {
    let parsed = parse(source);
    let root = SyntaxNode::new_root(parsed.green().clone());
    let diagnostics = parsed.syntax_diagnostics().unwrap();
    assert!(diagnostics.is_empty(), "{diagnostics:?}\n{root:#?}");
    root
}

#[test]
fn role_where_preamble_closes_at_the_first_member() {
    let root = clean("role R 'a:\n    where 'a: Add\n    our f: 'a -> 'a\n    where 'a: Sub");
    let clauses: Vec<_> = root
        .descendants()
        .filter(|n| n.kind() == WhereClause)
        .collect();
    assert_eq!(clauses.len(), 1, "{root:#?}");
    assert_eq!(clauses[0].text().to_string(), "where 'a: Add");
    assert!(
        root.descendants()
            .any(|n| n.kind() == OperatorChain && n.text().to_string().trim() == "where 'a: Sub")
    );
}

#[test]
fn impl_inline_where_ends_the_head_and_keeps_the_body_preamble() {
    let root =
        clean("impl Wrap int where Container int:\n    where int: Right\n    type out = int");
    let implementation = root.first_child().unwrap();
    assert_eq!(implementation.kind(), ImplDeclaration);
    let inline = implementation
        .children()
        .find(|n| n.kind() == WhereClause)
        .unwrap();
    assert_eq!(inline.text().to_string().trim(), "where Container int");
    assert_eq!(
        implementation
            .children()
            .find(|n| n.kind() == TypeExpression)
            .unwrap()
            .text()
            .to_string()
            .trim(),
        "Wrap int",
    );
    assert_eq!(
        implementation
            .descendants()
            .filter(|n| n.kind() == WhereClause)
            .count(),
        2
    );
}

#[test]
fn where_accepts_mixed_goal_lists_and_zero_argument_goals() {
    for (source, goals) in [
        (
            "impl Wrap int:\n    where Left int, Right int\n    type out = int",
            2,
        ),
        ("impl Wrap int:\n    where Z\n    type out = int", 1),
        (
            "impl Wrap int where int: Left, Right int, Z:\n    type out = int",
            4,
        ),
        ("impl Wrap int where int: Left:\n    type out = int", 2),
    ] {
        let root = clean(source);
        let clause = root
            .descendants()
            .find(|n| n.kind() == WhereClause)
            .unwrap();
        assert_eq!(
            clause
                .children()
                .filter(|n| n.kind() == TypeExpression)
                .count(),
            goals,
            "{root:#?}"
        );
    }
}

#[test]
fn role_calls_accept_named_associated_arguments() {
    for (source, name_count) in [
        (
            "impl Index(str, int, value = char):\n    type value = char",
            1,
        ),
        (
            "impl Wrap int:\n    where 'c: Index(int, value = 'v)\n    type out = int",
            1,
        ),
        (
            "impl Wrap int where Index('c, int, value = 'v):\n    type out = int",
            1,
        ),
        (
            "impl Wrap int:\n    where 'c: Index(int)\n    type out = int",
            0,
        ),
    ] {
        let root = clean(source);
        let call = root
            .descendants()
            .find(|n| n.kind() == TypeCallTail)
            .unwrap();
        assert_eq!(
            call.descendants_with_tokens()
                .filter(|e| e.kind() == Equals)
                .count(),
            name_count,
            "{root:#?}"
        );
    }
}

#[test]
fn dash_comments_win_over_registered_operators() {
    let headers =
        "prefix (-) 9.0.0 = neg\ninfix (-) 5.0.0 5.0.1 = sub\ninfix (+) 5.0.0 5.0.1 = add\n";
    let root = clean(&format!(
        "{headers}my a = g(x -- note\n  , y)\nmy b = 1 + -- c\n    2\nmy d = x - -y"
    ));
    let comments: Vec<_> = root
        .descendants_with_tokens()
        .filter(|e| e.kind() == LineComment)
        .map(|e| e.to_string())
        .collect();
    assert_eq!(comments, ["-- note", "-- c"]);
    assert_eq!(
        root.descendants_with_tokens()
            .filter(|e| e.kind() == Operator && e.to_string() == "-")
            .count(),
        4,
    );
}

#[test]
fn dash_comment_spellings_cannot_be_declared_as_operators() {
    for spelling in ["--", "--+", "---"] {
        let source = format!("infix ({spelling}) 5.0.0 5.0.1 = bad\nmy x = 1");
        let parsed = parse(&source);
        let root = SyntaxNode::new_root(parsed.green().clone());
        assert!(
            parsed.operators().definition(spelling).is_none(),
            "{root:#?}"
        );
        assert!(
            root.descendants_with_tokens()
                .any(|e| e.kind() == LineComment && e.to_string().starts_with(spelling)),
            "{root:#?}"
        );
        assert!(root.descendants().any(|n| n.kind() == BindingStatement));
    }
}

#[test]
fn bare_quoted_patterns_are_strings_and_tilde_patterns_are_rules() {
    for (source, expected) in [
        ("case x:\n    \":tag\" -> 1", "\":tag\""),
        ("case x:\n    \"\" -> 1", "\"\""),
    ] {
        let root = clean(source);
        let string = root
            .descendants()
            .find(|n| n.kind() == StringLiteral)
            .unwrap();
        assert_eq!(string.text().to_string().trim(), expected);
        assert!(
            !root
                .descendants()
                .any(|n| n.kind() == RuleLiteral || n.kind() == RuleLazyCapture)
        );
    }
    let root = clean("case x:\n    ~\":tag\" -> 2");
    assert!(root.descendants().any(|n| n.kind() == RuleLiteral));
    assert!(root.descendants().any(|n| n.kind() == RuleLazyCapture));
}

#[test]
fn lambda_headers_accept_bare_label_parameters() {
    for (source, parameters) in [
        (r"\'done -> 'done.return 42", 1),
        (r"sub \'done -> body", 1),
        (r"xs.for \'label x -> x", 1),
        (r"\('done) -> 'done.return 42", 1),
    ] {
        let root = clean(source);
        let lambda = root
            .descendants()
            .find(|n| n.kind() == LambdaExpression)
            .unwrap();
        assert_eq!(
            lambda.children().filter(|n| n.kind() == Pattern).count(),
            parameters,
            "{root:#?}"
        );
        assert!(
            lambda
                .descendants()
                .filter(|n| n.kind() == Pattern)
                .any(|n| n
                    .descendants_with_tokens()
                    .any(|e| e.kind() == SigilIdentifier))
        );
    }
}

#[test]
fn grouped_types_start_fresh_application_in_each_context() {
    for source in [
        "impl Display (list 'a):\n    our f = 0",
        "type W = Wrap (list 'a)",
        "type W = (list int)",
        "type W = (ref _ int)",
        "type W = :{Tag (G (F A)) (F A)}",
    ] {
        let root = clean(source);
        assert!(
            root.descendants()
                .any(|n| n.kind() == ParenthesizedTypeGroup),
            "{root:#?}"
        );
    }
}

#[test]
fn single_tag_variant_types_can_omit_braces_and_bars() {
    for (source, tag, payload) in [
        ("type T = :ready", "ready", false),
        ("my f(x: :ready) = 0", "ready", false),
        ("type T = :some int", "some", true),
        ("type T = :{ready}", "ready", false),
    ] {
        let root = clean(source);
        let variant = root
            .descendants()
            .find(|n| n.kind() == PolymorphicVariantType)
            .unwrap();
        let tags: Vec<_> = variant
            .children()
            .filter(|n| n.kind() == PolymorphicVariantTag)
            .collect();
        assert_eq!(tags.len(), 1, "{root:#?}");
        assert!(
            tags[0].children_with_tokens().any(|e| e.to_string() == tag),
            "{root:#?}"
        );
        assert_eq!(
            tags[0]
                .children()
                .any(|n| n.kind() == PolymorphicVariantPayload),
            payload
        );
    }
}

#[test]
fn bodyless_impl_ends_at_eof_or_dedent_but_continues_at_deeper_indent() {
    for (source, head) in [
        ("impl R 't 't", "R 't 't"),
        ("impl R 't 't\nmy x = 1", "R 't 't"),
        ("impl R 't\n    't\nmy x = 1", "R 't\n    't"),
        ("impl R 't 't;", "R 't 't"),
    ] {
        let root = clean(source);
        let implementation = root.first_child().unwrap();
        assert_eq!(implementation.kind(), ImplDeclaration);
        assert_eq!(
            implementation
                .children()
                .find(|n| n.kind() == TypeExpression)
                .unwrap()
                .text()
                .to_string()
                .trim(),
            head
        );
        assert_eq!(
            root.children().any(|n| n.kind() == BindingStatement),
            source.contains("my x")
        );
    }
}
