use std::{env, fs, path::Path, sync::Arc};

use yu_syntax::{SyntaxEnvironment, SyntaxKind, parse_file, scan_header};

fn main() {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [old, audit] = args.as_slice() else {
        panic!("expected C650 and C651 fixture directories");
    };
    let old = Path::new(old);
    let audit = Path::new(audit);
    for (dir, file, expected_call, expected_comment) in [
        (old, "entry.yu", true, None),
        (audit, "no-call.yu", false, None),
        (audit, "utf8-prefix.yu", true, None),
        (audit, "unselectable.yu", true, None),
        (audit, "extra-space.yu", true, None),
        (
            audit,
            "line-comment.yu",
            false,
            Some(SyntaxKind::LineComment),
        ),
        (
            audit,
            "open-block-comment.yu",
            false,
            Some(SyntaxKind::BlockComment),
        ),
        (audit, "reserved-argument.yu", false, None),
    ] {
        let source: Arc<str> = fs::read_to_string(dir.join(file)).unwrap().into();
        let last_line = source.trim_end_matches('\n').rfind('\n').unwrap() + 1;
        let body = last_line..source.len();
        let header = Arc::new(scan_header(Arc::clone(&source)));
        let parsed = parse_file(source, header, Arc::new(SyntaxEnvironment::empty()));
        let recoveries: Vec<_> = parsed
            .structural_recoveries()
            .into_iter()
            .filter(|item| item.range().start >= last_line || item.range().end > last_line)
            .collect();
        let root = parsed.source_root();
        let has_terminal = |kind| {
            root.syntax().descendants().any(|node| {
                node.kind() == kind && body.contains(&usize::from(node.text_range().start()))
            })
        };
        let access = has_terminal(SyntaxKind::FieldTail);
        let argument = has_terminal(SyntaxKind::MlArgument);
        let comment = root.syntax().descendants_with_tokens().find_map(|element| {
            let token = element.into_token()?;
            let overlaps = usize::from(token.text_range().end()) > body.start
                && usize::from(token.text_range().start()) < body.end;
            (overlaps
                && matches!(
                    token.kind(),
                    SyntaxKind::LineComment | SyntaxKind::BlockComment
                ))
            .then_some(token.kind())
        });
        println!(
            "{file}: field access={access}, argument={argument}, comment={comment:?}, recoveries={recoveries:?}"
        );
        assert_eq!(comment, expected_comment, "{file}");
        assert_eq!(
            access && argument && recoveries.is_empty(),
            expected_call,
            "{file}"
        );
    }
}
