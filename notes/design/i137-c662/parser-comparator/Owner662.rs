// Read-only comparator for integration/m1-final 5000431825d0f1bb0aac32d4f765054f8a57eaa2.
// This version has a source review and exact fixture byte checks; do not
// report a new Rust run without a successful execution of run.sh.
use std::{env, fs, ops::Range, path::Path, sync::Arc};
use yu_syntax::{
    HeaderStop, ParsedFile, SourceRevision, StructuralRecovery,
    SyntaxDependencyProvenance, SyntaxDependencySlot, SyntaxEnvironment,
    SyntaxEnvironmentKey, SyntaxKind as K, SyntaxNode, parse_file, scan_header,
};

fn range(node: &SyntaxNode) -> Range<usize> {
    let r = node.text_range();
    usize::from(r.start())..usize::from(r.end())
}

fn physical_interference(w: &Range<usize>, r: &Range<usize>) -> bool {
    if r.is_empty() {
        w.start <= r.start && r.start <= w.end
    } else {
        r.start < w.end && w.start < r.end
    }
}

fn terminal_window(source: &str) -> Range<usize> {
    let body = source.strip_suffix('\n').expect("fixture has a final LF");
    assert!(!body.is_empty() && !body.ends_with('\n'), "expected nonempty final line");
    body.rfind('\n').map_or(0, |i| i + 1)..body.len()
}

fn is_marked_binding(node: &SyntaxNode, anchor: usize) -> bool {
    if node.kind() != K::BindingStatement {
        return false;
    }
    let headers: Vec<_> = node.children().filter(|n| n.kind() == K::BindingHeader).collect();
    let [header] = headers.as_slice() else { return false };
    let markers: Vec<_> = header
        .children_with_tokens()
        .filter_map(|e| e.into_token())
        .filter(|t| t.kind() == K::MyKw)
        .collect();
    matches!(markers.as_slice(), [my]
        if my.text() == "my" && usize::from(my.text_range().start()) == anchor)
}

fn owner_children(binding: &SyntaxNode, window: &Range<usize>) -> Option<[Range<usize>; 3]> {
    let bodies: Vec<_> = binding.children().filter(|n| n.kind() == K::BindingBody).collect();
    let [body] = bodies.as_slice() else { return None };
    let nodes: Vec<_> = body.children().collect();
    let [chain] = nodes.as_slice() else { return None };
    if chain.kind() != K::OperatorChain {
        return None;
    }
    let nodes: Vec<_> = chain.children().collect();
    let [rec, fld, arg] = nodes.as_slice() else { return None };
    if rec.kind() != K::ParenthesizedExpression
        || fld.kind() != K::FieldTail
        || arg.kind() != K::MlArgument
    {
        return None;
    }
    let nodes: Vec<_> = arg.children().collect();
    let [inside] = nodes.as_slice() else { return None };
    if inside.kind() != K::OperatorChain {
        return None;
    }
    let nodes: Vec<_> = inside.children().collect();
    let [group] = nodes.as_slice() else { return None };
    if group.kind() != K::ParenthesizedExpression || range(group) != range(arg) {
        return None;
    }
    let [r, f, a] = [range(rec), range(fld), range(arg)];
    if !(window.start < r.start && r.start < r.end && r.end == f.start
        && f.start < f.end && f.end < a.start && a.start < a.end && a.end == window.end)
    {
        return None;
    }
    Some([r, f, a])
}

fn observe(
    parsed: &ParsedFile,
    window: &Range<usize>,
) -> (Option<[Range<usize>; 3]>, Vec<StructuralRecovery>) {
    let r = parsed.source_root();
    // The production recovery walk numbers immediate root *nodes*, not
    // tokens or Lean lexical blocks. Retain that numbering before filtering.
    let hits: Vec<_> = r.children().enumerate()
        .filter(|(_, n)| is_marked_binding(n.syntax(), window.start)).collect();
    let (ord, spans) = match hits.as_slice() {
        [(i, node)] => {
            assert!(parsed.owns_source_key(&node.key()));
            (
                Some(u32::try_from(*i).expect("root ordinal must fit u32")),
                owner_children(node.syntax(), window),
            )
        }
        _ => (None, None),
    };
    let errors = parsed.try_structural_recoveries()
        .expect("projection failure must never count as recovery-free")
        .into_iter()
        .filter(|r| (ord.is_some() && r.direct_root_ordinal() == ord)
            || physical_interference(window, r.range()))
        .collect();
    (spans, errors)
}

fn physically_expected(source: &str, window: &Range<usize>) -> Option<[Range<usize>; 3]> {
    // A fixture-only expected-byte oracle derived directly from the
    // original, not from a CST and not for arbitrary grammar.
    let line = source.get(window.clone())?;
    let (r, _) = line.split_once("= (")?;
    let from = r.len() + "= ".len();
    let (receiver, end) = line.get(from..)?.split_once(").")?;
    let join = from + receiver.len() + 1;
    let (field, _) = end.split_once(" (")?;
    let field_end = join + 1 + field.len();
    let [l, h] = [window.start, window.end];
    Some([l + from..l + join, l + join..l + field_end, l + field_end + 1..h])
}

fn inspect(label: &str, source: String, syntax: Arc<SyntaxEnvironment>) -> ParsedFile {
    let source: Arc<str> = source.into();
    let header = Arc::new(scan_header(Arc::clone(&source)));
    let w = terminal_window(&source);
    let parsed = parse_file(source, header, syntax);
    let (spans, errors) = observe(&parsed, &w);
    let header = parsed.header();
    let names: Vec<_> = header.operators().iter().map(|op| op.name()).collect();
    println!(
        "{label}: preamble {:?}, imports {}, local {names:?}; effective plus {}, render {};          terminal {spans:?}; local recoveries {errors:?}",
         header.coverage().range(), header.imports().len(),
         parsed.operators().definition("+").is_some(),
         parsed.operators().definition("render").is_some(),
    );
    parsed
}

fn weak_c651_pair(parsed: &ParsedFile, window: &Range<usize>) -> bool {
    let root = parsed.source_root();
    let has = |kind| root.syntax().descendants().any(|n| {
        n.kind() == kind && window.contains(&usize::from(n.text_range().start()))
    });
    has(K::FieldTail) && has(K::MlArgument)
        && parsed.try_structural_recoveries().expect("structural projection")
            .iter().all(|r| !physical_interference(window, r.range()))
}

fn main() {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [fixtures, additions] = args.as_slice() else {
        panic!("pass C661 and C662 fixture directories");
    };
    let fixtures = Path::new(fixtures);
    let additions = Path::new(additions);
    let empty = Arc::new(SyntaxEnvironment::empty());

    for (name, expected) in [
        ("entry.yu", true), ("no-call.yu", false), ("utf8-prefix.yu", true),
        ("unselectable.yu", true), ("extra-space.yu", true), ("line-comment.yu", false),
        ("open-block-comment.yu", false), ("reserved-argument.yu", false),
        ("field-entry.yu", true), ("companion-entry.yu", true),
    ] {
        let source = fs::read_to_string(fixtures.join(name)).unwrap();
        assert!(source.starts_with("mod winner;\n"), "{name}: physical seal");
        let window = terminal_window(&source);
        let parsed = inspect(name, source.clone(), Arc::clone(&empty));
        assert_eq!(parsed.header().coverage().stop(), HeaderStop::FirstNonHeader, "{name}");
        assert_eq!(parsed.header().coverage().range(), &(0..0), "{name}");
        assert!(parsed.header().operators().is_empty() && parsed.header().imports().is_empty());
        let (spans, errors) = observe(&parsed, &window);
        assert_eq!(spans.is_some() && errors.is_empty(), expected, "{name}");
        if expected {
            assert_eq!(spans, physically_expected(&source, &window), "{name}");
        }
        let exact = match name {
            "entry.yu" => Some([1157..1180, 1180..1187, 1188..1202]),
            "extra-space.yu" => Some([1158..1181, 1181..1188, 1189..1203]),
            "utf8-prefix.yu" => Some([1160..1183, 1183..1190, 1191..1205]),
            "unselectable.yu" => Some([1157..1180, 1180..1196, 1197..1211]),
            _ => None,
        };
        if let Some(want) = exact {
            assert_eq!(spans, Some(want), "{name}: byte coordinates");
        }
        if name == "reserved-argument.yu" {
            for p in [1192, 1196] {
                assert!(errors.iter().any(|r| r.range() == &(p..p)), "{name}: recovery at {p}");
            }
        }
    }

    let base = fs::read_to_string(fixtures.join("entry.yu")).unwrap();
    let load = |name: &str| fs::read_to_string(additions.join(name)).unwrap();
    let early = inspect("operator before first root module",
        load("early-operator.yu"), Arc::clone(&empty));
    assert_eq!(early.header().operators().len(), 1);
    assert!(early.operators().definition("+").is_some());
    let late = inspect("same operator after first nonheader",
        load("late-operator.yu"), Arc::clone(&empty));
    assert_eq!(late.header().coverage().range(), &(0..0));
    assert!(late.header().operators().is_empty() && late.operators().definition("+").is_none());

    let split = load("distinct-owners.yu");
    let split_window = terminal_window(&split);
    let split = inspect("two separate bindings in one physical line", split, Arc::clone(&empty));
    assert!(weak_c651_pair(&split, &split_window), "old existential pair reaches both nodes");
    assert!(observe(&split, &split_window).0.is_none(), "one owner never borrows a second tree");

    let literal = load("quoted-punctuation.yu");
    let literal_window = terminal_window(&literal);
    let literal = inspect("punctuation inside UTF-8 string", literal, Arc::clone(&empty));
    let (spans, errors) = observe(&literal, &literal_window);
    assert_eq!(spans, Some([1157..1188, 1188..1195, 1196..1211]));
    assert!(errors.is_empty());

    // Retain detailed observations without guessing the answers of
    // these context-sensitive cases or changing the language policy.
    for (label, variant) in [
        ("modifier gap comment", load("comment-modifier.yu")),
        ("contextual field .if", load("field-if.yu")),
        ("same slot with malformed ordinary argument", load("field-if-with-reserved-argument.yu")),
        ("early named suffix render", format!("pub suffix (render) 70 = \\x -> x\n\n{base}")),
    ] {
        inspect(label, variant, Arc::clone(&empty));
    }

    // Deliberately injected external syntax tests the envelope boundary.
    // This is not a claim that the fixture's project loader imports it.
    let imported_header = scan_header(Arc::<str>::from(
        "pub infix (+) 5.0.0 5.0.1 = \\x -> \\y -> x",
    ));
    let slot = SyntaxDependencySlot::from_index(0).expect("first slot");
    let origin = SyntaxDependencyProvenance::new(
        Arc::from("control.yu"), SourceRevision::UNTRACKED,
    );
    let env = SyntaxEnvironment::from_imported_headers(
        SyntaxEnvironmentKey::from_fingerprint(662),
        [(slot, &imported_header)], Arc::from([origin]),
    ).expect("controlled imported header");
    let external = inspect("zero local header, nonempty imported syntax", base, Arc::new(env));
    assert!(external.header().operators().is_empty());
    assert!(external.operators().definition("+").is_some());
}
