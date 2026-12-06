// Focused recorder for the eight reviewed raw fixtures. Unrun in C672.
// This collects the full projection and same-owner native shape; it neither
// replaces Owner662 nor authenticates a transcript returned by an arbitrary source.
use std::{env, fs, io, ops::Range, path::Path, sync::Arc};
use yu_syntax::{
    HeaderStop, ParsedFile, SourceNode, SyntaxEnvironment, SyntaxKind as K,
    SyntaxNode, parse_file, scan_header,
};

fn extent(node: &SyntaxNode) -> Range<usize> {
    let range = node.text_range();
    usize::from(range.start())..usize::from(range.end())
}

fn terminal(source: &str) -> Result<Range<usize>, io::Error> {
    let no_lf = source
        .strip_suffix('\n')
        .ok_or_else(|| io::Error::other("the original must have a final LF"))?;
    if no_lf.is_empty() || no_lf.ends_with('\n') {
        return Err(io::Error::other("expected a nonempty final physical line"));
    }
    Ok(no_lf.rfind('\n').map_or(0, |p| p + 1)..no_lf.len())
}

fn anchor_is_my(n: &SourceNode, anchor: usize) -> bool {
    if n.syntax().kind() != K::BindingStatement {
        return false;
    }
    let headers: Vec<_> = n
        .children()
        .filter(|c| c.syntax().kind() == K::BindingHeader)
        .collect();
    let [header] = headers.as_slice() else { return false };
    let visible_my: Vec<_> = header
        .syntax()
        .children_with_tokens()
        .filter_map(|item| item.into_token())
        .filter(|t| t.kind() == K::MyKw)
        .collect();
    matches!(visible_my.as_slice(), [t]
        if t.text() == "my" && usize::from(t.text_range().start()) == anchor)
}

fn singleton_child(node: &SourceNode, kind: K) -> Option<SourceNode> {
    let mut children = node.children();
    let item = children.next()?;
    (children.next().is_none() && item.syntax().kind() == kind).then_some(item)
}

fn exact_child_extents(
    parsed: &ParsedFile,
    selected: &SourceNode,
    w: &Range<usize>,
) -> Option<[Range<usize>; 3]> {
    let bodies: Vec<_> = selected
        .children()
        .filter(|b| b.syntax().kind() == K::BindingBody)
        .collect();
    let [body] = bodies.as_slice() else { return None };
    let chain = singleton_child(body, K::OperatorChain)?;
    let children: Vec<_> = chain.children().collect();
    let [receiver, field, arg] = children.as_slice() else { return None };
    if (receiver.syntax().kind(), field.syntax().kind(), arg.syntax().kind())
        != (K::ParenthesizedExpression, K::FieldTail, K::MlArgument)
    {
        return None;
    }
    let inner = singleton_child(arg, K::OperatorChain)?;
    let group = singleton_child(&inner, K::ParenthesizedExpression)?;
    if [selected, body, &chain, receiver, field, arg, &inner, &group]
        .iter()
        .any(|n| !parsed.owns_source_key(&n.key()))
    {
        return None;
    }
    let [r, f, a] = [extent(receiver.syntax()), extent(field.syntax()), extent(arg.syntax())];
    if extent(group.syntax()) != a
        || !(w.start < r.start
            && r.start < r.end
            && r.end == f.start
            && f.start < f.end
            && f.end < a.start
            && a.start < a.end
            && a.end == w.end)
    {
        return None;
    }
    Some([r, f, a])
}

fn physical_touch(w: &Range<usize>, r: &Range<usize>) -> bool {
    if r.is_empty() {
        w.start <= r.start && r.start <= w.end
    } else {
        r.start < w.end && w.start < r.end
    }
}

fn observe(label: &str, file: &Path) -> Result<(), io::Error> {
    let source: Arc<str> = fs::read_to_string(file)?.into();
    let window = terminal(&source)?;
    let header = Arc::new(scan_header(source.clone()));
    // Only the fixed fixtures whose observed header is the init module line are
    // covered here. The injected-environment controls belong to the other probe.
    if !source.starts_with("mod winner;\n")
        || header.coverage().stop() != HeaderStop::FirstNonHeader
        || header.coverage().range() != &(0..0)
        || !header.imports().is_empty()
        || !header.operators().is_empty()
    {
        return Err(io::Error::other("fixture outside the sealed empty-header fragment"));
    }
    let env = Arc::new(SyntaxEnvironment::empty());
    let parsed = parse_file(source.clone(), header, env.clone());
    if !Arc::ptr_eq(parsed.selected_syntax_environment(), &env)
        || parsed.source().as_bytes() != source.as_bytes()
    {
        return Err(io::Error::other("source or selected environment did not round trip"));
    }
    let root = parsed.source_root();
    let children: Vec<_> = root.children().collect();
    println!("BEGIN\t{label}\t{}\t{}\t{}", source.len(), window.start, window.end);
    println!("ROOT-COUNT\t{}", children.len());
    let mut markers = Vec::new();
    for (i, child) in children.iter().enumerate() {
        let r = extent(child.syntax());
        assert!(parsed.owns_source_key(&child.key()));
        let marked = anchor_is_my(child, window.start);
        if marked {
            markers.push(i);
        }
        println!("ROOT\t{i}\t{:?}\t{}\t{}\t{marked}", child.syntax().kind(), r.start, r.end);
    }
    let (selected, spans) = match markers.as_slice() {
        [idx] => (
            u32::try_from(*idx).ok(),
            exact_child_extents(&parsed, &children[*idx], &window),
        ),
        _ => (None, None),
    };
    println!("SHAPE\t{selected:?}\t{spans:?}\t{}", markers.len());
    match parsed.try_structural_recoveries() {
        Err(error) => println!("UNKNOWN\t{error:?}"),
        Ok(facts) => {
            println!("RECOVERY-COUNT\t{}", facts.len());
            let mut blocked = false;
            for (i, r) in facts.iter().enumerate() {
                let owner = r.direct_root_ordinal();
                let touches = physical_touch(&window, r.range());
                blocked |= (selected.is_some() && selected == owner) || touches;
                println!("RECOVERY\t{i}\t{}\t{:?}\t{}\t{}\t{owner:?}\t{touches}\t{:?}",
                    r.ordinal(), r.kind(), r.range().start, r.range().end, r.path());
            }
            println!("CONDITIONS\t{}\t{}", selected.is_some() && spans.is_some(), !blocked);
        }
    }
    println!("END\t{label}");
    Ok(())
}

fn main() -> Result<(), io::Error> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [old, variants] = args.as_slice() else {
        return Err(io::Error::other("pass exact C650 and C651 fixture directories"));
    };
    observe("entry.yu", &Path::new(old).join("entry.yu"))?;
    for name in [
        "no-call.yu", "utf8-prefix.yu", "unselectable.yu", "extra-space.yu",
        "line-comment.yu", "open-block-comment.yu", "reserved-argument.yu",
    ] {
        observe(name, &Path::new(variants).join(name))?;
    }
    Ok(())
}
