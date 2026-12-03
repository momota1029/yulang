use std::{env, fs, sync::Arc};
use yu_syntax::{SyntaxEnvironment, SyntaxKind, SourceText, parse_file, scan_header};

fn main() {
    let mut any_failure = false;
    for path in env::args().skip(1) {
        let text = fs::read_to_string(&path).expect("UTF-8 Yulang fixture");
        let source: Arc<SourceText> = Arc::from(text.as_str());
        let header = Arc::new(scan_header(source.clone()));
        let parsed = parse_file(source, header, Arc::new(SyntaxEnvironment::empty()));
        let root = parsed.source_root();
        let syntax = root.syntax();
        let recoveries = parsed.try_structural_recoveries().expect("structural recoveries");
        let diagnostics = parsed.syntax_diagnostics().expect("syntax diagnostics");
        let errors: Vec<_> = syntax.descendants_with_tokens().filter(|node| {
            matches!(node.kind(), SyntaxKind::Missing | SyntaxKind::Error | SyntaxKind::Invalid)
        }).collect();
        let bad_nodes = errors.len();
        let lossless = syntax.text().to_string() == text;
        println!("{path}: {} bytes, {} recoveries, {} diagnostics, {bad_nodes} error tokens, lossless={lossless}",
            text.len(), recoveries.len(), diagnostics.len());
        for node in syntax.descendants().filter(|node| {
            matches!(node.kind(), SyntaxKind::WhereClause | SyntaxKind::TypeApplyArgument)
        }) {
            println!("  {:?} {:?} {}", node.kind(), node.text_range(), node.text());
        }
        for node in errors {
            println!("  recovery {:?} {:?} {:?}", node.kind(), node.text_range(), node);
        }
        for diagnostic in &diagnostics {
            println!("  diagnostic {diagnostic:?}");
        }
        any_failure |= !lossless || bad_nodes != 0 || !recoveries.is_empty() || !diagnostics.is_empty();
    }
    if any_failure {
        std::process::exit(1);
    }
}
