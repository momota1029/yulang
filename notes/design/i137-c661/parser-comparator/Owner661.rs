// Follow-up comparator for a checkout of integration/m1-final
// 5000431825d0f1bb0aac32d4f765054f8a57eaa2.
// Draft for a Cargo-equipped environment. Not executed in C661.
use std::{env, fs, ops::Range, path::Path, sync::Arc};

use yu_syntax::{SyntaxEnvironment, SyntaxKind as K, SyntaxNode, parse_file, scan_header};

fn extent(node: &SyntaxNode) -> Range<usize> {
    let range = node.text_range();
    usize::from(range.start())..usize::from(range.end())
}

fn covers_or_is_zero_width_at(w: &Range<usize>, r: &Range<usize>) -> bool {
    if r.is_empty() {
        w.start <= r.start && r.start <= w.end
    } else {
        r.start < w.end && w.start < r.end
    }
}

fn terminal_windows(root: &SyntaxNode, w: &Range<usize>) -> Option<[Range<usize>; 3]> {
    let mut hits = root.children().filter_map(|statement| {
        if statement.kind() != K::BindingStatement {
            return None;
        }
        let has_exact_my = statement.descendants_with_tokens().any(|element| {
            let Some(t) = element.into_token() else { return None };
            t.kind() == K::MyKw && usize::from(t.text_range().start()) == w.start
        });
        if !has_exact_my {
            return None;
        }
        let Some(body) = statement.children().find(|n| n.kind() == K::BindingBody) else {
            return None;
        };
        let Some(chain) = body.children().find(|n| n.kind() == K::OperatorChain) else {
            return None;
        };
        let nodes: Vec<_> = chain.children().collect();
        let [recv, field, arg] = nodes.as_slice() else { return None };
        // Direct source-order siblings of one outer chain, not existential
        // descendants possibly from separate calls or recovered statements.
        if recv.kind() != K::ParenthesizedExpression
            || field.kind() != K::FieldTail
            || arg.kind() != K::MlArgument
            || extent(recv).end != extent(field).start
            || extent(field).end >= extent(arg).start
            || extent(arg).end != w.end
        {
            return None;
        }
        let inner: Vec<_> = arg.children().collect();
        let [arg_chain] = inner.as_slice() else { return None };
        if arg_chain.kind() != K::OperatorChain {
            return None;
        }
        let inner: Vec<_> = arg_chain.children().collect();
        matches!(inner.as_slice(), [group] if group.kind() == K::ParenthesizedExpression)
            .then(|| [extent(recv), extent(field), extent(arg)])
    });
    let one = hits.next()?;
    if hits.next().is_some() { None } else { Some(one) }
}

fn main() {
    let dir = env::args_os().nth(1).expect("pass the fixture directory");
    let dir = Path::new(&dir);
    for (name, expected) in [
        ("entry.yu", true),
        ("no-call.yu", false),
        ("utf8-prefix.yu", true),
        ("unselectable.yu", true),
        ("extra-space.yu", true),
        ("line-comment.yu", false),
        ("open-block-comment.yu", false),
        ("reserved-argument.yu", false),
        ("field-entry.yu", true),
        ("companion-entry.yu", true),
    ] {
        let source: Arc<str> = fs::read_to_string(dir.join(name)).unwrap().into();
        let end = source.strip_suffix('\n').expect("pinned final LF").len();
        let start = source[..end].rfind('\n').map(|n| n + 1).unwrap_or(0);
        let window = start..end;
        let header = Arc::new(scan_header(Arc::clone(&source)));
        // The exact test environment from the supervisor's C651 comparator;
        // this probe does not model user-defined operators in other bundles.
        let parsed = parse_file(source, header, Arc::new(SyntaxEnvironment::empty()));
        let recoveries = parsed
            .try_structural_recoveries()
            .expect("projection failure is not recovery-free syntax");
        let local: Vec<_> = recoveries
            .iter()
            .filter(|r| covers_or_is_zero_width_at(&window, r.range()))
            .collect();
        let root = parsed.source_root();
        let owned = terminal_windows(root.syntax(), &window);
        println!("{name}: one root binding's receiver, field and argument = {owned:?}; recovery = {local:?}");
        assert_eq!(owned.is_some() && local.is_empty(), expected, "{name}");
        let audited_ranges = match name {
            "entry.yu" => Some([1157..1180, 1180..1187, 1188..1202]),
            "extra-space.yu" => Some([1158..1181, 1181..1188, 1189..1203]),
            "utf8-prefix.yu" => Some([1160..1183, 1183..1190, 1191..1205]),
            "unselectable.yu" => Some([1157..1180, 1180..1196, 1197..1211]),
            _ => None,
        };
        if let Some(want) = audited_ranges {
            assert_eq!(owned, Some(want), "{name}: physical byte windows");
        }
        if name == "reserved-argument.yu" {
            for point in [1192, 1196] {
                assert!(local.iter().any(|r| r.range() == &(point..point)),
                    "{name}: expected supervisor's zero-width recovery at {point}");
            }
        }
    }

    // Exploratory only, not part of the original independent truth table.
    let baseline = fs::read_to_string(dir.join("entry.yu")).unwrap();
    let header_end = "mod spare;\n\n";
    let declaration = "pub infix (released) 5.0.0 5.0.1 = \\x -> \\y -> x\n\n";
    for (label, variant) in [
        ("operator heading", baseline.replace(header_end, &(header_end.to_owned() + declaration))),
        ("contextual field name", baseline.replace("}).render (", "}).if (")),
    ] {
        let variant: Arc<str> = variant.into();
        let end = variant.strip_suffix('\n').expect("final LF").len();
        let start = variant[..end].rfind('\n').map(|n| n + 1).unwrap_or(0);
        let window = start..end;
        let header = Arc::new(scan_header(Arc::clone(&variant)));
        let local_operators = header.operators().len();
        let parsed = parse_file(variant, header, Arc::new(SyntaxEnvironment::empty()));
        let projected = parsed.try_structural_recoveries().expect("structural projection");
        let root = parsed.source_root();
        let located = terminal_windows(root.syntax(), &window);
        let local: Vec<_> = projected.iter()
            .filter(|r| covers_or_is_zero_width_at(&window, r.range()))
            .collect();
        println!("{label} (exploratory): declared operators = {local_operators}, \
            terminal = {located:?}, recovery = {local:?}");
    }
}
