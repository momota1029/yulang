use super::*;

pub(super) fn tokens(
    root: &Node,
    first: usize,
    symbols: &[Symbol],
    text: &str,
    citations: &mut Vec<(usize, Range<usize>)>,
) -> Vec<Token> {
    let mut declarations = HashMap::new();
    let mut by_name = HashMap::<&str, Vec<usize>>::new();
    for (id, s) in symbols.iter().enumerate() {
        declarations.insert(s.range.start, id);
        by_name.entry(&s.name).or_default().push(id);
    }
    let mut out = Vec::new();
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
        } else if matches!(t.kind(), K::Identifier | K::SigilIdentifier) {
            // Use the parser's command boundary, not a text search through
            // code, comments, or prose. Keep an insertion site for bib("").
            if parent.kind() == K::YmInlineRef
                && t.text() == "bib"
                && let Some(key) = literal_citation(text, span(parent.text_range()))
            {
                citations.push((out.len(), key));
            }
            let usage = match parent.kind() {
                K::FieldTail | K::PatternFieldTail | K::StructField | K::TypeRecordField => {
                    "property"
                }
                K::PathTail => "variable",
                K::TypeExpression | K::TypePathTail | K::BracketRow => "type",
                K::UsePath => "namespace",
                K::YmInlineRef | K::YmInlineApplyHead => "function",
                _ if parent
                    .next_sibling()
                    .is_some_and(|n| n.kind() == K::PathTail) =>
                {
                    "namespace"
                }
                _ if parent
                    .next_sibling()
                    .is_some_and(|n| matches!(n.kind(), K::CallTail | K::MlArgument)) =>
                {
                    "function"
                }
                _ => "variable",
            };
            if parent.kind() != K::PathTail && usage != "property" {
                symbol = by_name
                    .get(t.text())
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(|&i| {
                        let s = &symbols[i];
                        s.scope.contains(&range.start)
                            && match usage {
                                "type" | "namespace" => s.kind == usage,
                                _ => !matches!(s.kind, "type" | "namespace"),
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
            kind
        } else {
            continue;
        };
        out.push(Token {
            range,
            kind,
            declaration: declaration.is_some(),
            symbol: symbol.map(|i| first + i),
        });
    }
    out
}

fn literal_citation(text: &str, site: Range<usize>) -> Option<Range<usize>> {
    let command = text.get(site.clone())?;
    let command = command.strip_suffix(';').unwrap_or(command);
    let key = command.strip_prefix("\\bib(\"")?.strip_suffix("\")")?;
    if key.contains(['"', '\\', '%', '\n', '\r']) {
        return None;
    }
    let start = site.start + "\\bib(\"".len();
    Some(start..start + key.len())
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
        | K::StringEscapeLead
        | K::StringEscapeSimple
        | K::StringEscapeUnicodeStart
        | K::StringEscapeUnicodeHex
        | K::StringEscapeUnicodeEnd => "string",
        K::Integer | K::Float => "number",
        K::Equals
        | K::Operator
        | K::Backslash
        | K::Arrow
        | K::Colon
        | K::ColonColon
        | K::Pipe
        | K::MathDelimiter
        | K::StringInterpolationPercent => "operator",
        K::MathSymbol => "regexp",
        _ => return None,
    })
}
