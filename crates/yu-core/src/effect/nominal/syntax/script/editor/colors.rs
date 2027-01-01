use super::*;

pub(super) fn tokens(
    lib: Option<&Prelude>,
    root: &Node,
    first: usize,
    symbols: &[Symbol],
    text: &str,
    citations: &mut Vec<(usize, Range<usize>)>,
) -> (Vec<Token>, Vec<Heading>) {
    let mut declarations = HashMap::new();
    let mut by_name = HashMap::<&str, Vec<usize>>::new();
    for (id, s) in symbols.iter().enumerate() {
        declarations.insert(s.range.start, id);
        by_name.entry(&s.name).or_default().push(id);
    }
    let mut out = Vec::new();
    let mut headings = Vec::new();
    for t in root
        .descendants_with_tokens()
        .filter_map(|e| e.into_token())
    {
        if t.text().is_empty() {
            continue;
        }
        let range = span(t.text_range());
        let Some(parent) = t.parent() else { continue };
        let declaration = declarations.get(&range.start).copied();
        let mut symbol = declaration;
        let kind = if let Some(id) = declaration {
            symbols[id].kind
        } else if t
            .parent_ancestors()
            .any(|n| n.kind() == K::DocCommentDeclaration)
        {
            "comment"
        } else if let Some(lib) = lib
            && t.kind() == K::YmCodeFenceText
            && parent.children().any(|n| {
                n.kind() == K::YmCodeFenceInfo
                    && matches!(
                        n.text().to_string().split_whitespace().next(),
                        Some("yu" | "yuami" | "yulang")
                    )
            })
        {
            // An example has its own scope. Never resolve imports, evaluate
            // commands, or publish its bindings into the surrounding paper.
            out.extend(example(lib, t.text(), range.start));
            continue;
        } else if matches!(t.kind(), K::Identifier | K::SigilIdentifier) {
            // Use the parser's command boundary, not a text search through
            // code, comments, or prose. Keep an insertion site for bib("").
            if parent.kind() == K::YmInlineRef
                && t.text() == "bib"
                && let Some(key) = citation::literal(text, &span(parent.text_range()))
            {
                citations.push((out.len(), key));
            }
            let usage = usage(&t, &parent, &by_name, symbols, range.start);
            if !matches!(parent.kind(), K::PathTail | K::PatternPathTail)
                && !matches!(usage, "property" | "method" | "enumMember" | "event")
            {
                symbol = by_name
                    .get(t.text())
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(|&i| {
                        let s = &symbols[i];
                        s.scope.contains(&range.start)
                            && match usage {
                                "type" => {
                                    matches!(s.kind, "type" | "enum" | "typeParameter" | "event")
                                }
                                "typeParameter" => s.kind == usage,
                                "namespace" => {
                                    matches!(s.kind, "namespace" | "enum" | "event" | "type")
                                }
                                _ => !matches!(s.kind, "namespace" | "typeParameter"),
                            }
                    })
                    .min_by_key(|&i| {
                        let s = &symbols[i];
                        (
                            s.scope.end,
                            std::cmp::Reverse(s.scope.start),
                            s.range.start > range.start,
                            s.range.start.abs_diff(range.start),
                        )
                    });
            }
            symbol.map_or(usage, |id| symbols[id].kind)
        } else if let Some(kind) = color(t.kind()) {
            // The parser emits the same marker in doc comments, which
            // were classified above. Keep the original quotation boundary.
            if t.kind() == K::YmHeadingMarker
                && parent.kind() == K::YmHeading
                && let Some(doc) = parent.parent().filter(|p| p.kind() == K::YmDoc)
            {
                let part = |key| {
                    super::tokens(&parent)
                        .find(|t| t.kind() == key)
                        .map(|t| span(t.text_range()))
                };
                headings.push(Heading {
                    start: parent.text_range().start().into(),
                    marker: range.clone(),
                    key: part(K::Identifier),
                    title: part(K::YmText),
                    document: span(doc.text_range()),
                });
            }
            kind
        } else {
            continue;
        };
        out.push(Token {
            range,
            kind,
            declaration: declaration.is_some(),
            symbol: symbol.map(|i| first + i),
            sigil: kind != "comment"
                && t.kind() == K::SigilIdentifier
                && t.text().starts_with(['$', '&'])
                && t.text().len() > 1,
        });
    }
    (out, headings)
}

fn usage(
    t: &SyntaxToken,
    parent: &Node,
    by_name: &HashMap<&str, Vec<usize>>,
    symbols: &[Symbol],
    start: usize,
) -> &'static str {
    let next = parent.next_sibling().map(|n| n.kind());
    let called = matches!(
        next,
        Some(K::CallTail | K::MlArgument | K::ColonApplicationTail)
    );
    match parent.kind() {
        K::FieldTail if called => "method",
        K::PatternFieldTail => "method",
        K::FieldTail | K::StructField | K::TypeRecordField | K::RecordPatternField => "property",
        K::EnumVariant => "enumMember",
        K::PathTail | K::PatternPathTail => {
            let owner = parent
                .prev_sibling()
                .and_then(|n| syntax::identifier(&n).ok());
            let declaration = owner
                .as_ref()
                .and_then(|name| by_name.get(name.as_str()))
                .and_then(|ids| {
                    ids.iter().map(|&i| &symbols[i]).find(|s| {
                        s.scope.contains(&start) && matches!(s.kind, "enum" | "event" | "namespace")
                    })
                });
            match declaration {
                Some(s) if s.kind == "enum" => "enumMember",
                Some(s)
                    if s.kind == "event"
                        && by_name.get(t.text()).is_some_and(|ids| {
                            ids.iter().map(|&id| &symbols[id]).any(|op| {
                                op.kind == "event" && op.local && op.scope.contains(&s.range.start)
                            })
                        }) =>
                {
                    "event"
                }
                _ if next == Some(K::PathTail) => "namespace",
                _ if called => "function",
                _ => "variable",
            }
        }
        K::TypeExpression | K::TypePathTail | K::BracketRow if t.text().starts_with('\'') => {
            "typeParameter"
        }
        K::TypeExpression | K::TypePathTail | K::BracketRow => "type",
        K::UsePath => "namespace",
        K::YmInlineRef | K::YmInlineApplyHead => "function",
        _ if matches!(next, Some(K::PathTail | K::PatternPathTail)) => "namespace",
        K::IdentifierPattern
            if matches!(next, Some(K::PatternCallTail | K::PatternMlApplicationTail)) =>
        {
            if parent
                .ancestors()
                .nth(2)
                .is_some_and(|n| n.kind() == K::CatchArm)
            {
                "event"
            } else {
                "enumMember"
            }
        }
        K::IdentifierExpression
            if next == Some(K::ColonApplicationTail) && record_label(parent) =>
        {
            "property"
        }
        _ if matches!(t.text(), "true" | "false") => "keyword",
        _ if called => "function",
        _ => "variable",
    }
}

fn record_label(head: &Node) -> bool {
    let Some(block) = head
        .ancestors()
        .nth(3)
        .filter(|n| n.kind() == K::BracedStatementBlockExpression)
    else {
        return false;
    };
    if super::super::product::record_literal(&block) {
        return true;
    }
    // A single field in a constructor argument can omit the trailing comma.
    block.parent().is_some_and(|chain| {
        chain
            .parent()
            .is_some_and(|arg| matches!(arg.kind(), K::MlArgument | K::CallTail))
            && super::super::product::argument_record(&chain).is_some()
    })
}

pub(super) fn example(lib: &Prelude, source: &str, offset: usize) -> impl Iterator<Item = Token> {
    let text: Arc<str> = source.into();
    let header = Arc::new(scan_header(text.clone()));
    let parsed = parse_file(text, header, lib.syntax.clone());
    let root = Node::new_root(parsed.green().clone());
    let mut symbols = Vec::new();
    bindings::collect(&mut symbols, 0, &root, None);
    let (tokens, _) = tokens(None, &root, 0, &symbols, source, &mut Vec::new());
    tokens.into_iter().map(move |mut t| {
        t.range = t.range.start + offset..t.range.end + offset;
        t.symbol = None;
        t
    })
}

fn color(kind: K) -> Option<&'static str> {
    Some(match kind {
        k if (K::UseKw..=K::ElseKw).contains(&k) => "keyword",
        K::RuleKw
        | K::YmBackslash
        | K::ManuscriptMarker
        | K::YmHeadingMarker
        | K::YmListMarker
        | K::YmQuotePrefix
        | K::YmStrongMarker
        | K::YmEmphasisMarker
        | K::YmFenceMarker => "keyword",
        K::LineComment | K::BlockComment => "comment",
        K::StringStart
        | K::StringText
        | K::StringEnd
        | K::RuleLiteralText
        | K::YmCodeFenceText
        | K::YmInlineCode => "string",
        K::StringEscapeLead
        | K::StringEscapeSimple
        | K::StringEscapeUnicodeStart
        | K::StringEscapeUnicodeHex
        | K::StringEscapeUnicodeEnd
        | K::StringInterpolationFormatText => "escape",
        K::Integer | K::Float => "number",
        K::Equals
        | K::Operator
        | K::Backslash
        | K::Arrow
        | K::Colon
        | K::ColonColon
        | K::Pipe
        | K::MathDelimiter
        | K::StringInterpolationOpenBrace
        | K::StringInterpolationCloseBrace
        | K::StringInterpolationPercent => "operator",
        K::MathSymbol => "regexp",
        _ => return None,
    })
}
