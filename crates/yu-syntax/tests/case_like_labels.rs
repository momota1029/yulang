use std::sync::Arc;
use yu_syntax::{SyntaxEnvironment, SyntaxKind as K, SyntaxNode, parse_file, scan_header};

#[test]
fn only_apostrophe_identifiers_are_labels_before_a_case_or_catch_scrutinee() {
    for (keyword, expr, label, subject) in [
        ("case", K::CaseExpression, K::CaseLabel, K::CaseScrutinee),
        (
            "catch",
            K::CatchExpression,
            K::CatchLabel,
            K::CatchScrutinee,
        ),
    ] {
        for (head, expected_label, expected_subject) in [
            (" $r", None, Some("$r")),
            (" &r", None, Some("&r")),
            (" 'go $r", Some("'go"), Some("$r")),
            ("", None, None),
        ] {
            let source: Arc<str> = format!("{keyword}{head}: n -> n").into();
            let header = Arc::new(scan_header(source.clone()));
            let parsed = parse_file(source.clone(), header, Arc::new(SyntaxEnvironment::empty()));
            assert_eq!(parsed.green().to_string(), source.as_ref());
            assert!(parsed.syntax_diagnostics().unwrap().is_empty(), "{source}");
            let root = SyntaxNode::new_root(parsed.green().clone());
            let control = root.descendants().find(|n| n.kind() == expr).unwrap();
            for (kind, expected) in [(label, expected_label), (subject, expected_subject)] {
                let texts = control
                    .children()
                    .filter(|n| n.kind() == kind)
                    .map(|n| n.text().to_string().trim().to_owned())
                    .collect::<Vec<_>>();
                assert_eq!(texts, expected.into_iter().collect::<Vec<_>>(), "{source}");
            }
        }
    }
}
