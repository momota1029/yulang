use std::{env, fs, sync::Arc};
use yu_syntax::{SyntaxEnvironment, SyntaxKind as K, SourceText, parse_file, scan_header};

fn main() {
    let paths: Vec<_> = env::args().skip(1).collect();
    assert!(!paths.is_empty(), "expected paths to the C594 fixtures");
    let mut failures = 0usize;
    for path in paths {
        let text = fs::read_to_string(&path).expect("UTF-8 source");
        let source: Arc<SourceText> = Arc::from(text.as_str());
        let header = Arc::new(scan_header(source.clone()));
        let parsed = parse_file(source, header, Arc::new(SyntaxEnvironment::empty()));
        let source_root = parsed.source_root();
        let syntax = source_root.syntax();
        let recoveries = parsed.try_structural_recoveries().expect("project recovery");
        let diagnostics = parsed.syntax_diagnostics().expect("project diagnostics");
        let mut bad = [0usize;3];
        for part in syntax.descendants_with_tokens() {
            match part.kind() {
                K::Missing => bad[0] += 1,
                K::Error => bad[1] += 1,
                K::Invalid => bad[2] += 1,
                _ => continue,
            }
            println!("  recovery-CST {:?} {:?}", part.kind(), part.text_range());
        }
        let exact_source = syntax.text().to_string() == text;
        println!("{path}: bytes={} recoveries={} diagnostics={} Missing/Error/Invalid={bad:?} lossless={exact_source}",
            text.len(), recoveries.len(), diagnostics.len());
        if bad != [0, 0, 0] || !recoveries.is_empty() || !diagnostics.is_empty() || !exact_source {
            failures += 1;
        }
        let mut cursor = 0usize;
        let mut declaration = None;
        for line in text.split_inclusive('\n') {
            let term = line.trim();
            if !line.starts_with(' ') && !term.is_empty() {
                declaration = if term.starts_with("role ") {
                    Some((K::RoleDeclaration, cursor))
                } else if term.starts_with("impl ") {
                    Some((K::ImplDeclaration, cursor))
                } else {
                    None
                };
            }
            let expected = if term.starts_with("where ") {
                Some(K::WhereClause)
            } else if term == "type out" || term.starts_with("type out = ") {
                Some(K::TypeDeclaration)
            } else if term.starts_with("our ") && declaration.is_some() {
                Some(K::BindingStatement)
            } else {
                None
            };
            if let Some(want) = expected {
                let start = cursor + line.len() - line.trim_start().len();
                let stop = start + term.len();
                let matching = syntax.descendants().find(|n| {
                    let r = n.text_range();
                    let lo = u32::from(r.start()) as usize;
                    let hi = u32::from(r.end()) as usize;
                    n.kind() == want && lo <= start && stop <= hi &&
                        text.get(lo..hi).is_some_and(|s| s.trim() == term)
                });
                match matching {
                    None => {
                        eprintln!("  missing exact {:?} at {start}..{stop}: {term}", want);
                        failures += 1;
                    }
                    Some(node) => {
                        let parents: Vec<_> = node.ancestors().skip(1).take(7).map(|a| a.kind()).collect();
                        let declaring = node.ancestors().skip(1).find(|a|
                            a.kind() == K::ImplDeclaration || a.kind() == K::RoleDeclaration);
                        let owner = declaring.as_ref().map(|a|
                            (a.kind(), u32::from(a.text_range().start()) as usize));
                        println!("  {:?} {:?} {term} owner={owner:?} parents={parents:?}", want, node.text_range());
                        if owner != declaration {
                            failures += 1;
                        }
                        let wrappers_match = match want {
                            K::WhereClause => parents.starts_with(&[K::IndentedStatementBlock, K::ImplDeclaration]),
                            K::TypeDeclaration | K::BindingStatement =>
                                parents.starts_with(&[K::Statement, K::IndentedStatementBlock]),
                            _ => false,
                        };
                        if !wrappers_match {
                            failures += 1;
                        }
                        if let Some((_, tail)) = term.split_once(" = ") {
                            let rhs = tail.trim_end_matches(')');
                            let at = stop - if want == K::WhereClause { 1 } else { 0 } - rhs.len();
                            let exact_end = at + rhs.len();
                            let rhs_nodes: Vec<_> = node.descendants().filter(|d| {
                                let v = d.text_range();
                                let lo = u32::from(v.start()) as usize;
                                let hi = u32::from(v.end()) as usize;
                                hi == exact_end && text.get(lo..hi).is_some_and(|s|
                                    s.trim_start() == rhs && lo + s.len() - s.trim_start().len() == at) &&
                                    (want != K::WhereClause ||
                                     (d.kind() == K::TypeExpression && d.parent().is_some_and(|p| p.kind() == K::TypeNamedArgument)))
                            }).map(|d| d.kind()).collect();
                            let lossless_rhs = text.get(at..exact_end) == Some(rhs);
                            println!("    rhs {at}..{exact_end}: {rhs} kinds={rhs_nodes:?}");
                            if !lossless_rhs || rhs_nodes.is_empty() {
                                failures += 1;
                            }
                            if want == K::WhereClause {
                                let written = format!("out = {rhs}");
                                let written_start = at - "out = ".len();
                                let arg = node.descendants().find(|d| {
                                    let pos = d.text_range();
                                    d.kind() == K::TypeNamedArgument &&
                                        u32::from(pos.start()) as usize == written_start &&
                                        u32::from(pos.end()) as usize == exact_end &&
                                        d.text().to_string() == written &&
                                        d.parent().is_some_and(|p| p.kind() == K::TypeCallTail)
                                });
                                println!("    named-arg {written_start}..{exact_end}, direct owner TypeCallTail: {}", arg.is_some());
                                if arg.is_none() {
                                    failures += 1;
                                }
                            }
                        }
                    }
                }
            }
            cursor += line.len();
        }
    }
    if failures != 0 {
        eprintln!("{failures} CST/recovery/owner checks did not pass; no semantic result");
        std::process::exit(1);
    }
}
