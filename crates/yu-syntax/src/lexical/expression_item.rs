//! Total expression and pattern-opener lexical scans shared with sealed Error runs.
use reborrow_generic::short::Rb;

use crate::{
    cursor::{LexIn, SyntaxIn},
    lexical::{
        current_item::{
            AcceptedPayload, CurrentPayload, LineEntry, current_item_with_trivia_policy,
        },
        item::{Item, LeadingView, OperatorToken, OperatorUse},
        lexer::{scan_expression_payload_with_symbols, scan_operator_shaped_unknown},
        observation::implicit_delimited_newline,
        operator_scan::OperatorSite,
        stops::Stops,
        yumark::FenceBoundary,
    },
    literal::{
        quote_run, scan_expression_rule_literal_opener_token, scan_pattern_literal_opener_token,
        scan_string_opener_token,
    },
    operator_table::BindingPower,
    sequence::{SequenceContext, SequenceOwner},
};

pub(crate) fn expression_item(
    i: SyntaxIn,
    site: OperatorSite,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    baseline: usize,
    stops: Stops,
) -> (Item, usize, LineEntry) {
    expression_item_with_doc_boundary(
        i,
        site,
        item_origin,
        line_entry,
        fence,
        baseline,
        stops,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn expression_item_with_doc_boundary(
    mut i: SyntaxIn,
    site: OperatorSite,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    baseline: usize,
    stops: Stops,
    sequence: SequenceContext,
) -> (Item, usize, LineEntry) {
    i.token_with_statement_bases(|lex, statement_bases| {
        Some(scan_expression_item_lexical_with_doc_boundary(
            lex,
            site,
            item_origin,
            line_entry,
            fence,
            baseline,
            stops,
            sequence,
            statement_bases,
        ))
    })
    .expect("expression payload scanning is total")
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn scan_expression_item_lexical(
    i: LexIn,
    site: OperatorSite,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    baseline: usize,
    stops: Stops,
) -> (Item, usize, LineEntry) {
    scan_expression_item_lexical_with_doc_boundary(
        i,
        site,
        item_origin,
        line_entry,
        fence,
        baseline,
        stops,
        None,
        &[],
    )
}

#[allow(clippy::too_many_arguments)]
fn scan_expression_item_lexical_with_doc_boundary(
    i: LexIn,
    site: OperatorSite,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    baseline: usize,
    stops: Stops,
    sequence: SequenceContext,
    statement_bases: &[usize],
) -> (Item, usize, LineEntry) {
    let doc_boundary = crate::sequence::admits_doc_comment(sequence);
    let declaration_doc = sequence.and_then(SequenceOwner::declaration_doc);
    let statement_boundary = matches!(
        sequence.map(SequenceOwner::without_declaration_doc),
        Some(
            SequenceOwner::RootStatement
                | SequenceOwner::VirtualStatement
                | SequenceOwner::IndentedStatement
                | SequenceOwner::BracedStatement
                | SequenceOwner::ImplMember
        )
    );
    let is_leading_doc = |source: &str, leading: LeadingView<'_>| {
        if !source.starts_with("--") {
            return false;
        }
        let Some(indent) = leading.indentation_after_newline() else {
            return false;
        };
        // The last expression in a block or arm scans across the
        // dedent. Preserve an outer statement's marker for handoff
        // before the trivia scanner can consume it as a comment.
        let outer = matches!(site, OperatorSite::Led)
            && indent < baseline
            && statement_bases.contains(&indent);
        (outer || doc_boundary && indent == baseline)
            && crate::yumark::judge::judge_document_marker(
                source,
                0,
                crate::yumark::judge::StatementPosition::CanonicalLineStart { base_col: indent },
            )
            .is_some()
    };
    let is_doc_marker = |source: &str, leading: LeadingView<'_>, origin: usize| {
        (matches!(site, OperatorSite::Led)
            && declaration_doc.is_some_and(|doc| origin <= doc.start_line_end)
            && source.starts_with("--")
            && !source.starts_with("---"))
            || (matches!(site, OperatorSite::Led)
                && (doc_boundary
                    || matches!(
                        sequence,
                        Some(SequenceOwner::CaseIndented | SequenceOwner::CatchIndented)
                    ))
                && leading.indentation_after_newline() == Some(0)
                && crate::yumark::judge::manuscript_marker(source))
            || is_leading_doc(source, leading)
    };
    let (current, consumed) = i.with_str(|lex| {
        current_item_with_trivia_policy(
            lex,
            item_origin,
            line_entry,
            fence,
            |source, leading, origin| !is_doc_marker(source, leading, origin),
            |mut lex, leading, origin, fence, _| {
                // Only at the start of an index. In a list the same dots
                // introduce a spread, and in a tail they are infix or suffix.
                if matches!(sequence, Some(SequenceOwner::Index))
                    && matches!(site, OperatorSite::Nud)
                    && let Some(rest) = lex.remainder().strip_prefix("..")
                    && !rest.starts_with('.')
                {
                    let op = if rest.starts_with('<') { "..<" } else { ".." };
                    for _ in op.bytes() {
                        lex.next()?;
                    }
                    return Some(AcceptedPayload {
                        payload: CurrentPayload::Operator(OperatorToken {
                            text: op.into(),
                            use_: OperatorUse::Prefix(BindingPower::new(4, [])),
                        }),
                        next_line_entry: LineEntry::InLine,
                    });
                }
                if is_doc_marker(lex.remainder(), leading, origin) {
                    return lex
                        .token(scan_operator_shaped_unknown)
                        .map(|token| AcceptedPayload {
                            payload: CurrentPayload::Token(token),
                            next_line_entry: LineEntry::InLine,
                        });
                }
                if matches!(site, OperatorSite::Led)
                    && statement_boundary
                    && implicit_delimited_newline(baseline, leading)
                    && let Some(payload) = scan_short_rule_literal_payload(lex.rb())
                {
                    return Some(payload);
                }
                scan_expression_payload_with_literals(
                    lex,
                    site,
                    leading.has_ordinary_trivia(),
                    origin,
                    fence,
                    baseline,
                    stops,
                )
            },
        )
        .expect("expression payload scanning is total")
    });
    (
        current.item,
        item_origin
            .checked_add(consumed.len())
            .expect("a direct expression coordinate must fit usize"),
        current.next_line_entry,
    )
}

pub(crate) fn scan_expression_payload_with_literals(
    mut i: LexIn,
    site: OperatorSite,
    has_leading_trivia: bool,
    payload_origin: usize,
    fence: Option<&FenceBoundary>,
    baseline: usize,
    stops: Stops,
) -> Option<AcceptedPayload> {
    if let Some(literal) = i.token(|lex| scan_expression_literal_payload(lex, site)) {
        return Some(literal);
    }
    scan_expression_payload_with_symbols(
        i,
        site,
        has_leading_trivia,
        payload_origin,
        fence,
        baseline,
        stops,
    )
}

pub(crate) fn scan_expression_literal_payload(
    mut i: LexIn,
    site: OperatorSite,
) -> Option<AcceptedPayload> {
    if matches!(site, OperatorSite::Nud)
        && let Some(payload) = scan_short_rule_literal_payload(i.rb())
    {
        return Some(payload);
    }
    if let Some(token) = i.token(crate::lexical::lexer::scan_document_apostrophe) {
        return Some(literal_payload(token));
    }
    i.token(scan_string_opener_token)
        .map(|(token, _)| literal_payload(token))
}

pub(crate) fn scan_short_rule_literal_payload(mut i: LexIn) -> Option<AcceptedPayload> {
    i.token(scan_expression_rule_literal_opener_token)
        .map(literal_payload)
}

pub(crate) fn scan_pattern_literal_payload(mut i: LexIn) -> Option<AcceptedPayload> {
    i.token(scan_pattern_literal_opener_token)
        .map(literal_payload)
}

pub(crate) fn scan_pattern_quote_literal_payload(i: LexIn) -> Option<AcceptedPayload> {
    (quote_run(i.remainder()) != 0).then_some(())?;
    scan_pattern_literal_payload(i)
}

fn literal_payload(token: crate::lexical::item::Token) -> AcceptedPayload {
    AcceptedPayload {
        payload: CurrentPayload::Token(token),
        next_line_entry: LineEntry::InLine,
    }
}
