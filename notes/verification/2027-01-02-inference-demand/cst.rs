use std::{env, fs, sync::Arc};
use yu_syntax::{
    SourceRevision, SyntaxDependencyProvenance, SyntaxDependencySlot, SyntaxEnvironmentKey,
};
use yu_syntax::{SyntaxEnvironment, SyntaxNode, parse_file, scan_header};
fn environment() -> SyntaxEnvironment {
    use std::hash::{DefaultHasher, Hash, Hasher};
    let p = fs::read_to_string("lib/std/prelude.yu").unwrap();
    let mut h = DefaultHasher::new();
    p.hash(&mut h);
    let header = scan_header(p.into());
    SyntaxEnvironment::from_imported_headers(
        SyntaxEnvironmentKey::from_fingerprint(h.finish()),
        [(SyntaxDependencySlot::from_index(0).unwrap(), &header)],
        vec![SyntaxDependencyProvenance::new(
            "prelude".into(),
            SourceRevision::UNTRACKED,
        )]
        .into(),
    )
    .unwrap()
}
fn main() {
    let syntax = Arc::new(environment());
    let text: Arc<str> = fs::read_to_string(env::args().nth(1).unwrap())
        .unwrap()
        .into();
    let names: Vec<String> = env::args().skip(2).collect();
    let parsed = parse_file(text.clone(), Arc::new(scan_header(text)), syntax);
    assert!(parsed.syntax_diagnostics().unwrap().is_empty());
    let root = SyntaxNode::new_root(parsed.green().clone());
    use yu_syntax::SyntaxKind as K;
    for def in root.children().filter(|d| d.kind() == K::BindingStatement) {
        let Some(id) = def
            .children()
            .find(|n| n.kind() == K::BindingHeader)
            .and_then(|h| h.descendants().find(|n| n.kind() == K::IdentifierPattern))
        else {
            continue;
        };
        if !names
            .iter()
            .any(|name| name == id.text().to_string().trim())
        {
            continue;
        }
        for n in def.descendants() {
            let r = n.text_range();
            println!(
                "{} {:?} {} {}",
                n.ancestors().count() - 2,
                n.kind(),
                u32::from(r.start()),
                u32::from(r.end())
            );
        }
    }
}
