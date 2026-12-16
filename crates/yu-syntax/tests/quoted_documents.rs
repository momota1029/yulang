use std::sync::Arc;
use yu_syntax::{
    ParsedFile, SourceText, SyntaxEnvironment, SyntaxKind as K, parse_file, scan_header,
};

fn parse(src: &str) -> ParsedFile {
    let source: Arc<SourceText> = Arc::from(src);
    let tree = parse_file(
        source.clone(),
        Arc::new(scan_header(source)),
        Arc::new(SyntaxEnvironment::empty()),
    );
    assert_eq!(tree.source_root().syntax().text().to_string(), src);
    tree
}

#[test]
fn quotes_in_expression_positions() {
    for (src, kind, n) in [
        ("'[]", K::InlineDocumentExpression, 0),
        ("my x = '[あ\n\\eq;です]", K::InlineDocumentExpression, 1),
        ("f '[abc [inside] \\eq;]", K::InlineDocumentExpression, 1),
        ("f('[\\f(\"]\");終])", K::InlineDocumentExpression, 1),
        (
            "my x = '{前\n\\eq;。\n\n\\eq;}",
            K::BlockDocumentExpression,
            2,
        ),
        ("'{\\f(\"}\");}.render", K::BlockDocumentExpression, 1),
    ] {
        let file = parse(src);
        let root = file.source_root();
        let root = root.syntax();
        assert!(file.structural_recoveries().is_empty(), "{src}: {root:#?}");
        let quote = root
            .descendants()
            .find(|node| node.kind() == kind)
            .unwrap_or_else(|| panic!("{src}: {root:#?}"));
        assert_eq!(
            quote
                .descendants()
                .filter(|node| node.kind() == K::YmInlineRef)
                .count(),
            n,
            "{src}: {root:#?}"
        );
    }
}

#[test]
fn quote_delimiter_is_owned_through_eof() {
    for src in ["my x = '[abc\nmy y = 1", "my x = '{abc\nmy y = 1"] {
        let file = parse(src);
        let recovery = file.structural_recoveries();
        assert_eq!(recovery.len(), 1, "{:#?}", file.source_root().syntax());
        assert_eq!(recovery[0].range(), &(src.len()..src.len()));
        assert_eq!(file.syntax_diagnostics().unwrap().len(), 1);
    }
}

#[test]
fn block_syntax_is_not_silently_rendered_as_text() {
    for src in ["'{# title}", "'{first\n  - item}", "'{1. item}"] {
        assert!(!parse(src).structural_recoveries().is_empty(), "{src}");
    }
    let row = parse("type effects = '[ask]");
    assert!(
        row.source_root()
            .syntax()
            .descendants()
            .all(|node| node.kind() != K::InlineDocumentExpression)
    );
}
