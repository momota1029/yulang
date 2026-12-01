//! One fence-aware lexical current-Item constructor.

use reborrow_generic::short::Rb;

use crate::{
    cursor::LexIn,
    lexical::{
        item::{ForeignSplit, Item, LeadingView, Payload, PendingFragments, PhysicalLeadingTrivia},
        lexer::{
            FencedBlockComment, scan_block_comment_fenced, scan_dash_line_comment, scan_trivia_part,
        },
        yumark::{FenceBoundary, FenceLineDecision, judge_fence_line},
    },
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LineEntry {
    PhysicalStart,
    InLine,
}

pub(crate) enum CurrentPayload {
    Token(crate::lexical::item::Token),
    Operator(crate::lexical::item::OperatorToken),
}

pub(crate) struct AcceptedPayload {
    pub(crate) payload: CurrentPayload,
    pub(crate) next_line_entry: LineEntry,
}

pub(crate) struct CurrentItem {
    pub(crate) item: Item,
    pub(crate) next_line_entry: LineEntry,
}

/// Constructs exactly one current Item in one lexical transaction.
///
/// `None` is an optional lexical non-match: input and recoverable state roll
/// back with the transaction, while local leading parts and split storage are
/// dropped.  A returned boundary is instead an accepted leading-only Item.
pub(crate) fn current_item<P>(
    mut i: LexIn,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    payload: P,
) -> Option<CurrentItem>
where
    P: FnOnce(
        LexIn,
        bool,
        usize,
        Option<&FenceBoundary>,
        &mut Option<Vec<ForeignSplit>>,
    ) -> Option<AcceptedPayload>,
{
    current_item_with_leading(
        i.rb(),
        item_origin,
        line_entry,
        fence,
        |lex, leading, origin, fence, foreign| {
            payload(lex, leading.has_ordinary_trivia(), origin, fence, foreign)
        },
    )
}

pub(crate) fn current_item_with_leading<P>(
    i: LexIn,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    payload: P,
) -> Option<CurrentItem>
where
    P: FnOnce(
        LexIn,
        LeadingView<'_>,
        usize,
        Option<&FenceBoundary>,
        &mut Option<Vec<ForeignSplit>>,
    ) -> Option<AcceptedPayload>,
{
    current_item_with_trivia_policy(i, item_origin, line_entry, fence, |_, _, _| false, payload)
}

/// A caller can consume dash comments while leaving its declaration markers visible.
pub(crate) fn current_item_with_trivia_policy<P>(
    mut i: LexIn,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    dash_comment: impl Fn(&str, LeadingView<'_>, usize) -> bool,
    payload: P,
) -> Option<CurrentItem>
where
    P: FnOnce(
        LexIn,
        LeadingView<'_>,
        usize,
        Option<&FenceBoundary>,
        &mut Option<Vec<ForeignSplit>>,
    ) -> Option<AcceptedPayload>,
{
    i.token(|lex| scan_current_item(lex, item_origin, line_entry, fence, dash_comment, payload))
}

fn scan_current_item<P>(
    mut i: LexIn,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    dash_comment: impl Fn(&str, LeadingView<'_>, usize) -> bool,
    payload: P,
) -> Option<CurrentItem>
where
    P: FnOnce(
        LexIn,
        LeadingView<'_>,
        usize,
        Option<&FenceBoundary>,
        &mut Option<Vec<ForeignSplit>>,
    ) -> Option<AcceptedPayload>,
{
    let source = i.remainder();
    let mut leading = PhysicalLeadingTrivia::default();
    let mut foreign = None;

    if let Some(fence) = fence
        && line_entry == LineEntry::PhysicalStart
        && let Some(boundary) = classify_line(
            i.rb(),
            source,
            item_origin,
            fence,
            &mut leading,
            &mut foreign,
        )
    {
        return Some(boundary_item(leading, foreign, item_origin, boundary));
    }

    loop {
        if let Some(fence) = fence
            && i.remainder().starts_with("/*")
        {
            let part_origin = suffix_coordinate(source, item_origin, i.remainder());
            let comment = i.token(|comment| {
                scan_block_comment_fenced(comment, part_origin, fence, &mut foreign)
            })?;
            match comment {
                FencedBlockComment::Complete(comment) => {
                    leading.push_ordinary(comment);
                    continue;
                }
                FencedBlockComment::Boundary { accepted, pending } => {
                    leading.push_ordinary(accepted);
                    return Some(boundary_item(leading, foreign, item_origin, pending));
                }
            }
        }

        if i.remainder().starts_with("--")
            && dash_comment(
                i.remainder(),
                leading.view(),
                suffix_coordinate(source, item_origin, i.remainder()),
            )
        {
            leading.push_ordinary(
                i.token(scan_dash_line_comment)
                    .expect("dash comment opener"),
            );
            continue;
        }
        let Some(trivia) = i.token(scan_trivia_part) else {
            break;
        };
        let starts_next_physical_line = trivia.has_line_feed();
        leading.push_ordinary(trivia);
        if starts_next_physical_line {
            if let Some(fence) = fence
                && let Some(boundary) = classify_line(
                    i.rb(),
                    source,
                    item_origin,
                    fence,
                    &mut leading,
                    &mut foreign,
                )
            {
                return Some(boundary_item(leading, foreign, item_origin, boundary));
            }
        }
    }

    if let Some(fence) = fence
        && i.remainder().is_empty()
    {
        let coordinate = suffix_coordinate(source, item_origin, i.remainder());
        let FenceLineDecision::Boundary(boundary) =
            judge_fence_line(i.remainder(), coordinate, fence)
        else {
            unreachable!("physical EOF is always a fence boundary");
        };
        return Some(boundary_item(leading, foreign, item_origin, boundary));
    }

    if fence.is_none() && i.remainder().is_empty() {
        return Some(CurrentItem {
            item: Item::plain(leading.into_ordinary(), Payload::Eof),
            next_line_entry: LineEntry::InLine,
        });
    }

    let unmatched_baseline = i.recovery().unmatched_baseline;
    let payload_origin = suffix_coordinate(source, item_origin, i.remainder());
    let AcceptedPayload {
        payload,
        next_line_entry,
    } = payload(i.rb(), leading.view(), payload_origin, fence, &mut foreign)?;
    let payload = match payload {
        CurrentPayload::Token(token) => Payload::Token(token),
        CurrentPayload::Operator(operator) => Payload::Operator(operator),
    };
    let mut item = match fence {
        None => Item::plain(leading.into_ordinary(), payload),
        Some(_) => Item::finish(leading, payload, foreign, item_origin)
            .expect("one current Item owns ordered in-range foreign splits"),
    };
    if unmatched_baseline.is_some() {
        let successor = payload_origin + item.payload_view().spelling().map_or(0, str::len);
        let colon_head = is_colon_statement_head(&item, i.remainder());
        item.mark_unmatched_boundary(unmatched_baseline, successor, colon_head);
    }
    Some(CurrentItem {
        item,
        next_line_entry,
    })
}

// A colon application such as `say:` can end an unmatched delimiter.
pub(crate) fn is_colon_statement_head(item: &Item, remainder: &str) -> bool {
    let suffix = remainder.trim_start_matches([' ', '\t']);
    item.payload_view().token_kind() == Some(super::item::TokenKind::Identifier)
        && suffix.starts_with(':')
        && !suffix.starts_with("::")
}

fn boundary_item(
    leading: PhysicalLeadingTrivia,
    foreign: Option<Vec<ForeignSplit>>,
    item_origin: usize,
    boundary: crate::lexical::item::PendingBoundary,
) -> CurrentItem {
    let next_line_entry = if matches!(
        boundary.kind(),
        crate::lexical::item::Boundary::EofAfterTrivia
    ) {
        LineEntry::InLine
    } else {
        LineEntry::PhysicalStart
    };
    CurrentItem {
        item: Item::finish(leading, Payload::Boundary(boundary), foreign, item_origin)
            .expect("a pending boundary retains only accepted current-Item parts"),
        next_line_entry,
    }
}

fn classify_line(
    mut i: LexIn,
    source: &str,
    item_origin: usize,
    fence: &FenceBoundary,
    leading: &mut PhysicalLeadingTrivia,
    foreign: &mut Option<Vec<ForeignSplit>>,
) -> Option<crate::lexical::item::PendingBoundary> {
    let coordinate = suffix_coordinate(source, item_origin, i.remainder());
    match judge_fence_line(i.remainder(), coordinate, fence) {
        FenceLineDecision::Boundary(boundary) => Some(boundary),
        FenceLineDecision::Body { prefix: None, .. } => None,
        FenceLineDecision::Body {
            prefix: Some(prefix),
            content,
        } => {
            let length = content
                .checked_sub(coordinate)
                .expect("accepted prefix stays on its physical line");
            let (_, text) = i.rb().with_str(|prefix| consume_bytes(prefix, length));
            PendingFragments::record(
                foreign,
                ForeignSplit::quote_prefix(prefix.facts.extent.start, length),
            )
            .expect("a judged quote prefix is one ordered in-range split");
            leading.push_quote_prefix(text.into());
            None
        }
    }
}

fn consume_bytes(mut i: LexIn, length: usize) -> Option<()> {
    let mut consumed = 0usize;
    while consumed < length {
        consumed = consumed.checked_add(i.next()?.len_utf8())?;
    }
    (consumed == length).then_some(())
}

fn suffix_coordinate(source: &str, item_origin: usize, suffix: &str) -> usize {
    let consumed = source
        .len()
        .checked_sub(suffix.len())
        .expect("a current Item cannot extend its entry suffix");
    assert_eq!(source.as_ptr().wrapping_add(consumed), suffix.as_ptr());
    item_origin
        .checked_add(consumed)
        .expect("a current-Item source coordinate must fit usize")
}

#[cfg(test)]
pub(crate) fn scan_identifier_item_witness(
    i: LexIn,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
) -> Option<CurrentItem> {
    current_item(i, item_origin, line_entry, fence, |mut i, _, _, _, _| {
        let token = i.token(crate::lexical::lexer::scan_identifier)?;
        Some(AcceptedPayload {
            payload: CurrentPayload::Token(token),
            next_line_entry: LineEntry::InLine,
        })
    })
}
