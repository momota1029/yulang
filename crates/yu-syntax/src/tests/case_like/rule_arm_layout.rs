use super::*;

#[test]
fn later_rule_literal_belongs_to_the_next_indented_arm() {
    for head in ["case line:", "catch line:", "case:", "catch:"] {
        for body in [
            "key",
            "\"GET \" + key",
            "\n        my result = key\n        result",
        ] {
            let src = format!(
                "infix (+) 50 51 = add\n{head}\n    ~\"get :key\" -> {body}\n    ~\"set :key\" if ready -> key\n    _ -> fallback\n"
            );
            let root = case_like_literal_production(&src);
            let arms = root
                .descendants()
                .filter(|n| matches!(n.kind(), SyntaxKind::CaseArm | SyntaxKind::CatchArm))
                .collect::<Vec<_>>();
            assert_eq!(arms.len(), 3, "{src:?}");
            assert_eq!(
                arms[0].last_child().unwrap().to_string().trim(),
                body.trim()
            );
            let second = arms[1].first_child().unwrap().first_child().unwrap();
            assert_eq!(second.kind(), SyntaxKind::RuleLiteral);
            assert_eq!(second.to_string(), "~\"set :key\"");
            let opener = second.first_token().unwrap();
            assert_eq!(opener.kind(), SyntaxKind::RuleLiteralStart);
            assert_eq!(
                usize::from(opener.text_range().start()),
                src.find("~\"set").unwrap()
            );
        }
    }
}

#[test]
fn rule_literal_opener_requires_adjacency_and_the_arm_indent() {
    use std::sync::Arc;
    for head in ["case line:", "catch line:"] {
        for tail in [" ~\"b\"", "\n        ~\"b\"", "\n    ~ \"b\"", "\n    ~bad"] {
            let src = format!("{head}\n    _ -> key{tail} -> fallback\n");
            let text: Arc<crate::SourceText> = Arc::from(src.as_str());
            let file = crate::parse_file(
                text.clone(),
                Arc::new(crate::scan_header(text)),
                Arc::new(crate::SyntaxEnvironment::empty()),
            );
            assert_eq!(file.green().to_string(), src);
            assert!(!file.syntax_diagnostics().unwrap().is_empty(), "{src:?}");
            let root = SyntaxNode::new_root(file.green().clone());
            assert!(
                !root
                    .descendants()
                    .any(|n| n.kind() == SyntaxKind::RuleLiteral
                        && n.parent().is_some_and(|p| p.kind() == SyntaxKind::Pattern)),
                "{src:?}"
            );
        }
    }
}
