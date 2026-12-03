use std::{env, fs, sync::Arc};
use yu_syntax::{SourceText, SyntaxEnvironment, SyntaxKind as K, SyntaxNode, parse_file, scan_header};

fn root_kind(k: K) -> bool {
    matches!(k, K::EnumDeclaration | K::RoleDeclaration | K::ImplDeclaration | K::BindingStatement)
}
fn span(text: &str, n: &SyntaxNode) -> (usize, usize) {
    let r = n.text_range();
    let (lo, hi) = (u32::from(r.start()) as usize, u32::from(r.end()) as usize);
    let raw = &text[lo..hi];
    let start = lo + raw.len() - raw.trim_start().len();
    (start, start + raw.trim().len())
}
fn name(k: K) -> &'static str {
    match k {
        K::TypeDeclaration => "typeDecl",
        K::Statement => "statement",
        K::WhereClause => "whereClause",
        K::IndentedStatementBlock => "indentedBlock",
        K::TypeCallTail => "typeCallTail",
        K::TypeExpression => "typeExpression",
        K::TypeNamedArgument => "typeNamedArgument",
        _ => panic!("untracked syntax kind {k:?}"),
    }
}
fn origin_site(n: &SyntaxNode, parent: &SyntaxNode, owner: K) -> Option<&'static str> {
    match (n.kind(), parent.kind()) {
        (K::TypeDeclaration, K::Statement) => Some(if owner == K::RoleDeclaration {
            "roleField"
        } else {
            "implField"
        }),
        (K::WhereClause, K::IndentedStatementBlock) => Some("whereClause"),
        (K::TypeCallTail, K::TypeExpression)
            if n.ancestors().any(|p| p.kind() == K::WhereClause) => Some("whereTail"),
        (K::TypeNamedArgument, K::TypeCallTail) => Some("whereArg"),
        (K::TypeExpression, K::TypeNamedArgument) => Some("whereRhs"),
        (K::TypeExpression, K::TypeDeclaration) => Some("implRhs"),
        _ => None,
    }
}
fn hex(s: &str) -> String {
    use std::fmt::Write;
    let mut r = String::with_capacity(2 * s.len());
    for b in s.bytes() {
        write!(&mut r, "{b:02x}").unwrap();
    }
    r
}
fn root_name(top: &SyntaxNode) -> &'static str {
    match top.kind() {
        K::EnumDeclaration => "enum",
        K::RoleDeclaration => "role",
        K::ImplDeclaration => "impl",
        K::BindingStatement if top.descendants().any(|n| n.kind() == K::PatternCallTail) => "recursive",
        K::BindingStatement => "call",
        kind => panic!("unexpected root {kind:?}"),
    }
}
fn original_lexical_atoms(top: &SyntaxNode) -> Vec<String> {
    top.descendants_with_tokens()
        .filter_map(|el| {
            let t = el.into_token()?;
            match t.kind() {
                K::Identifier | K::SigilIdentifier | K::Integer | K::StringText => Some(hex(t.text())),
                _ => None,
            }
        })
        .collect()
}
fn main() {
    let paths: Vec<_> = env::args().skip(1).collect();
    assert!(!paths.is_empty(), "expected canonical files");
    for path in paths {
        let fi = std::path::Path::new(&path).file_name().unwrap().to_str().unwrap();
        let text = fs::read_to_string(&path).expect("canonical UTF-8 input");
        let src: Arc<SourceText> = Arc::from(text.as_str());
        let scan = Arc::new(scan_header(src.clone()));
        let parsed = parse_file(src, scan, Arc::new(SyntaxEnvironment::empty()));
        let root = parsed.source_root();
        let syntax = root.syntax();
        let rec = parsed.try_structural_recoveries().expect("recoveries").len();
        let diag = parsed.syntax_diagnostics().expect("diagnostics").len();
        let bad = syntax.descendants_with_tokens().filter(|n|
            matches!(n.kind(),K::Missing | K::Error | K::Invalid)).count();
        assert_eq!(syntax.text().to_string(), text, "non-lossless syntax for {fi}");
        assert_eq!((rec,diag,bad), (0,0,0), "recovered canonical input {fi}");
        let tops: Vec<_> = syntax.descendants().filter(|n| root_kind(n.kind()) &&
            !n.ancestors().skip(1).any(|a| root_kind(a.kind()))).collect();
        eprintln!("{fi}: bytes={} roots={} zero recovery/diagnostics and lossless", text.len(), tops.len());
        for (ord, top) in tops.iter().enumerate() {
            let (a,b) = span(&text,top);
            let rr = top.text_range();
            let raw_start = u32::from(rr.start());
            let raw_end = u32::from(rr.end());
            println!("ROW\t{fi}\t{ord}\t{}\t{raw_start}\t{raw_end}\t{a}\t{b}\t{}",
                root_name(top), original_lexical_atoms(top).join(","));
            if std::env::var_os("C596_CST_DEBUG").is_some() {
                eprintln!("{fi} top {ord}: {top:#?}");
            }
            let owner = match top.kind() {
                K::RoleDeclaration => "roleDecl",
                K::ImplDeclaration => "implDecl",
                _ => continue,
            };
            let (oa, ob) = span(&text, top);
            for node in top.descendants().skip(1) {
                let Some(parent) = node.parent() else { continue; };
                let Some(site) = origin_site(&node, &parent, top.kind()) else { continue; };
                let container = match site {
                    "whereTail" => node.ancestors().skip(1).find(|p| p.kind() == K::WhereClause)
                        .expect("tail under the original where"),
                    "whereArg" | "whereRhs" | "implRhs" => parent.clone(),
                    _ => top.clone(),
                };
                let (pa, pb) = span(&text, &container);
                let (a, b) = span(&text, &node);
                assert!(oa <= pa && pa <= a && a <= b && b <= pb && pb <= ob,
                    "{fi}: nonnested owner {ord} {site} ({oa} {ob}/{pa} {pb}/{a} {b})");
                let raw = node.text_range();
                let rs = u32::from(raw.start()) as usize;
                let re = u32::from(raw.end()) as usize;
                eprintln!("RAW\t{fi}\t{ord}\t{site}\t{rs}\t{re}");
                if a != rs || b != re {
                    eprintln!("{fi} owner {ord}: {site} raw={rs}..{re}, authored={a}..{b}");
                }
                let token = &text[a..b];
                assert!(!token.contains(['\t','\n','\r']), "TSV requires single-line token");
                println!("PART\t{fi}\t{ord}\t{owner}\t{oa}\t{ob}\t{site}\t{}\t{}\t{pa}\t{pb}\t{a}\t{b}\t{token}",
                    name(node.kind()), name(parent.kind()));
            }
        }
    }
}
