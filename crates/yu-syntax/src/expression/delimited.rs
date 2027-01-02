//! Shared direct-delimited owner and local item recovery.

use crate::{
    lexical::operator_scan::OperatorSite, operator_table::BindingPower, syntax_kind::SyntaxKind,
};

use crate::{
    ambient_claim::AmbientClaimContext,
    cursor::SyntaxIn,
    cursor::recovery::emit::{
        emit_recovery_error_item, emit_recovery_error_run, emit_recovery_missing, emit_token_item,
    },
    expression::{continue_normalized_tail, expr_from_nud_normalized, is_nud_item},
    handoff::{Either, MlMode, NormalizedExit, complete, handoff},
    lexical::{
        current_item::LineEntry,
        expression_item::{
            expression_item, expression_item_with_doc_boundary, scan_expression_item_lexical,
        },
        item::{Item, LeadingTrivia, Payload, TokenKind},
        lexer::{is_operator_shaped_unknown, scan_operator_shaped_unknown},
        observation::{implicit_delimited_newline, is_close, is_separator, token_kind},
        position::{advanced_origin, suffix_marker},
        stops::{
            STOP_CLOSES, STOP_RECORD_SPREAD, STOP_RECORD_SPREAD_AFTER_OPERATOR, Stops,
            active_stop_item, stops_for,
        },
        trivia::newline_indentation_after_fenced_trivia,
        yumark::FenceBoundary,
    },
    statement::StatementLineHandoff,
};

#[derive(Clone, Copy)]
pub(crate) enum DelimitedOwner {
    Parenthesized,
    List,
    Call,
    Index,
    ProjectionTuple,
    ProjectionRecord,
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn list_nud_normalized(
    mut i: SyntaxIn,
    open: Item,
    threshold: Option<&BindingPower>,
    baseline: usize,
    stops: Stops,
    ml_mode: MlMode,
    line_handoff: StatementLineHandoff,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
    sequence: crate::sequence::SequenceContext,
) -> NormalizedExit {
    i.state.start_node(SyntaxKind::ListExpression.into());
    emit_token_item(&mut i, open);
    let entry = suffix_marker(i.rb());
    let exit = delimited_items_normalized(
        i.rb(),
        DelimitedOwner::List,
        stops,
        baseline,
        MlMode::All,
        line_handoff,
        item_origin,
        line_entry,
        fence,
        ambient,
    );
    let item_origin = advanced_origin(item_origin, entry, i.rb());
    i.state.finish_node();
    continue_normalized_tail(
        i,
        threshold,
        baseline,
        stops,
        ml_mode,
        line_handoff,
        exit,
        item_origin,
        fence,
        ambient,
        sequence,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn parenthesized_nud_normalized(
    mut i: SyntaxIn,
    open: Item,
    threshold: Option<&BindingPower>,
    baseline: usize,
    stops: Stops,
    ml_mode: MlMode,
    line_handoff: StatementLineHandoff,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
    sequence: crate::sequence::SequenceContext,
) -> NormalizedExit {
    i.state
        .start_node(SyntaxKind::ParenthesizedExpression.into());
    emit_token_item(&mut i, open);
    let entry = suffix_marker(i.rb());
    let exit = delimited_items_normalized(
        i.rb(),
        DelimitedOwner::Parenthesized,
        stops,
        baseline,
        MlMode::All,
        line_handoff,
        item_origin,
        line_entry,
        fence,
        ambient,
    );
    let item_origin = advanced_origin(item_origin, entry, i.rb());
    i.state.finish_node();
    continue_normalized_tail(
        i,
        threshold,
        baseline,
        stops,
        ml_mode,
        line_handoff,
        exit,
        item_origin,
        fence,
        ambient,
        sequence,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn delimited_items_normalized(
    i: SyntaxIn,
    owner: DelimitedOwner,
    inherited_stops: Stops,
    incoming_baseline: usize,
    item_ml_mode: MlMode,
    line_handoff: StatementLineHandoff,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    i.with_delimiter(item_origin, |i, _| {
        delimited_items_normalized_contents(
            i,
            owner,
            inherited_stops,
            incoming_baseline,
            item_ml_mode,
            line_handoff,
            item_origin,
            line_entry,
            fence,
            ambient,
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn delimited_items_normalized_contents(
    mut i: SyntaxIn,
    owner: DelimitedOwner,
    inherited_stops: Stops,
    incoming_baseline: usize,
    item_ml_mode: MlMode,
    line_handoff: StatementLineHandoff,
    mut item_origin: usize,
    mut line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    let inherited_closes = inherited_stops & STOP_CLOSES;
    let sequence = Some(match owner {
        DelimitedOwner::Parenthesized => crate::sequence::SequenceOwner::Parenthesized,
        DelimitedOwner::List => crate::sequence::SequenceOwner::List,
        DelimitedOwner::Call => crate::sequence::SequenceOwner::Call,
        DelimitedOwner::Index => crate::sequence::SequenceOwner::Index,
        DelimitedOwner::ProjectionTuple => crate::sequence::SequenceOwner::ProjectionTuple,
        DelimitedOwner::ProjectionRecord => crate::sequence::SequenceOwner::ProjectionRecord,
    });
    // Nested delimiters shield contextual and separator stops, but retain every
    // enclosing close capability and rebase inherited recovery activation onto
    // the local baseline. The local close is checked first below.
    let stops = stops_for(owner.close())
        | inherited_closes
        | (inherited_stops & crate::lexical::stops::LAMBDA_RECOVERY_BOUNDARY)
        | if owner.allows_spread() {
            STOP_RECORD_SPREAD
        } else {
            0
        };
    let baseline =
        delimited_baseline_from_source(i.rb(), incoming_baseline, item_origin, line_entry, fence);
    let (mut item, next_origin, next_line) = expression_item_with_doc_boundary(
        i.rb(),
        OperatorSite::Nud,
        item_origin,
        line_entry,
        fence,
        baseline,
        stops,
        sequence,
    );
    item_origin = next_origin;
    line_entry = next_line;
    let mut phase = Phase::Item;
    loop {
        if item.payload_view().is_boundary() || item.payload_view().is_eof() {
            return missing_close(i, item, item_origin, line_entry);
        }
        if token_kind(&item) == Some(owner.close()) {
            emit_token_item(&mut i, item);
            return complete(Ok(()), line_entry);
        }
        if is_close(&item) {
            if active_stop_item(token_kind(&item).unwrap(), inherited_closes) {
                return missing_close(i, item, item_origin, line_entry);
            }
            i.state
                .start_node(SyntaxKind::ExpressionDelimitedForeignClose.into());
            error_item(i.rb(), item, item_origin);
            i.state.finish_node();
            // The wrong closer already records this opener's close failure.
            // When no matching closer exists, seal the group here instead of
            // adding a second missing-close failure at the next statement.
            if i.delimiter_is_unmatched() {
                return complete(Ok(()), line_entry);
            }
            (item, item_origin, line_entry) = expression_item(
                i.rb(),
                OperatorSite::Nud,
                item_origin,
                line_entry,
                fence,
                baseline,
                stops,
            );
            continue;
        }
        if matches!(owner, DelimitedOwner::Parenthesized)
            && token_kind(&item) == Some(TokenKind::Semicolon)
        {
            i.state
                .start_node(SyntaxKind::ExpressionDelimitedSeparator.into());
            error_item(i.rb(), item, item_origin);
            i.state.finish_node();
            phase = Phase::Item;
            (item, item_origin, line_entry) = expression_item(
                i.rb(),
                OperatorSite::Nud,
                item_origin,
                line_entry,
                fence,
                baseline,
                stops,
            );
            continue;
        }
        if is_separator(&item) {
            if matches!(phase, Phase::Item) {
                emit_missing(i.rb(), &mut item, item_origin, false);
            }
            emit_token_item(&mut i, item);
            phase = Phase::Item;
            (item, item_origin, line_entry) = expression_item(
                i.rb(),
                OperatorSite::Nud,
                item_origin,
                line_entry,
                fence,
                baseline,
                stops,
            );
            continue;
        }
        // A returned newline-bearing malformed Item must change phase once;
        // the fresh Item phase consumes it, preventing a same-Item retry loop.
        if !matches!(phase, Phase::Item)
            && implicit_delimited_newline(baseline, item.leading_view())
        {
            phase = Phase::Item;
        }
        let spread = owner.allows_spread() && is_spread_item(&item);
        if !is_nud_item(&item) && !spread {
            item.emit_all_remaining_leading(&mut *i.state);
            if matches!(phase, Phase::Separator) {
                i.state
                    .start_node(SyntaxKind::ExpressionDelimitedSeparator.into());
            }
            (item, item_origin, line_entry) = error_run(
                i.rb(),
                item,
                baseline,
                stops,
                item_origin,
                line_entry,
                fence,
                owner.allows_spread(),
            );
            if matches!(phase, Phase::Separator) {
                i.state.finish_node();
            }
            phase = Phase::Recovered;
            continue;
        }
        if matches!(phase, Phase::Separator) {
            emit_missing(i.rb(), &mut item, item_origin, false);
        }
        let entry = suffix_marker(i.rb());
        let exit = if spread {
            spread_item_normalized(
                i.rb(),
                item,
                owner.spread_kind(),
                baseline,
                stops,
                line_handoff,
                item_origin,
                line_entry,
                fence,
                ambient,
                sequence,
            )
        } else {
            if matches!(owner, DelimitedOwner::Index) {
                i.state.start_node(SyntaxKind::IndexItem.into());
            }
            let checkpoint = i.state.checkpoint();
            let exit = expr_from_nud_normalized(
                i.rb(),
                item,
                None,
                baseline,
                stops,
                item_ml_mode,
                line_handoff,
                item_origin,
                line_entry,
                fence,
                ambient,
                sequence,
            );
            let origin = advanced_origin(item_origin, entry, i.rb());
            let exit = crate::expression::postfix_if::finish_postfix_if(
                i.rb(),
                checkpoint,
                exit,
                baseline,
                stops,
                line_handoff,
                origin,
                fence,
                ambient,
                sequence,
            );
            if matches!(owner, DelimitedOwner::Index) {
                i.state.finish_node();
            }
            exit
        };
        item_origin = advanced_origin(item_origin, entry, i.rb());
        phase = Phase::Separator;
        match exit {
            NormalizedExit::Complete(Err(Either::Left(next)), line) => {
                item = next;
                line_entry = line;
            }
            NormalizedExit::Complete(Err(Either::Right(end)), line) => {
                item = end.item;
                line_entry = line;
            }
            NormalizedExit::Complete(Ok(()), line) => {
                (item, item_origin, line_entry) = expression_item(
                    i.rb(),
                    OperatorSite::Nud,
                    item_origin,
                    line,
                    fence,
                    baseline,
                    stops,
                );
            }
            exit @ NormalizedExit::Deferred(_, _) => return exit,
        }
    }
}

#[derive(Clone, Copy)]
enum Phase {
    Item,
    Separator,
    Recovered,
}

impl DelimitedOwner {
    fn close(self) -> TokenKind {
        match self {
            Self::List | Self::Index => TokenKind::RBracket,
            Self::ProjectionRecord => TokenKind::RBrace,
            _ => TokenKind::RParen,
        }
    }
    fn allows_spread(self) -> bool {
        matches!(self, Self::List | Self::ProjectionRecord)
    }
    fn spread_kind(self) -> Spread {
        match self {
            Self::List => Spread::List,
            Self::ProjectionRecord => Spread::ProjectionRecord,
            _ => unreachable!("only spread-owning delimiters request a spread kind"),
        }
    }
}

pub(crate) enum Spread {
    List,
    ProjectionRecord,
    Record { repeated: bool },
}

impl Spread {
    pub(crate) fn record(seen: &mut bool) -> Self {
        Self::Record {
            repeated: std::mem::replace(seen, true),
        }
    }
}

fn delimited_baseline_from_source(
    mut i: SyntaxIn,
    incoming: usize,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
) -> usize {
    i.token(|lex| {
        Some(newline_indentation_after_fenced_trivia(
            lex.remainder(),
            item_origin,
            line_entry,
            fence,
        ))
    })
    .expect("the direct delimiter layout probe is total")
    .filter(|&indentation| indentation > incoming)
    .unwrap_or(incoming)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn spread_item_normalized(
    mut i: SyntaxIn,
    mut marker: Item,
    spread: Spread,
    baseline: usize,
    stops: Stops,
    line_handoff: StatementLineHandoff,
    mut item_origin: usize,
    mut line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
    sequence: crate::sequence::SequenceContext,
) -> NormalizedExit {
    let node = match spread {
        Spread::List => SyntaxKind::ListExpressionSpreadItem,
        Spread::ProjectionRecord => SyntaxKind::ProjectionRecordSpreadItem,
        Spread::Record { .. } => SyntaxKind::RecordExpressionSpreadItem,
    };
    i.state.start_node(node.into());
    if matches!(spread, Spread::Record { repeated: true }) {
        marker.emit_all_remaining_leading(&mut *i.state);
        emit_recovery_error_item(i.rb(), marker, item_origin);
    } else {
        emit_token_item(&mut i, marker);
    }
    let rhs_stops = (stops & !STOP_RECORD_SPREAD) | STOP_RECORD_SPREAD_AFTER_OPERATOR;
    let (mut rhs, origin, line) = expression_item(
        i.rb(),
        OperatorSite::Nud,
        item_origin,
        line_entry,
        fence,
        baseline,
        rhs_stops,
    );
    item_origin = origin;
    line_entry = line;
    let mut recovered = false;
    if !is_run_boundary(&rhs, baseline, true, false) && !is_nud_item(&rhs) {
        rhs.emit_all_remaining_leading(&mut *i.state);
        (rhs, item_origin, line_entry) = error_run(
            i.rb(),
            rhs,
            baseline,
            rhs_stops,
            item_origin,
            line_entry,
            fence,
            true,
        );
        recovered = true;
    }
    let exit = if !rhs.payload_view().is_boundary() && is_nud_item(&rhs) {
        expr_from_nud_normalized(
            i.rb(),
            rhs,
            None,
            baseline,
            stops,
            MlMode::All,
            line_handoff,
            item_origin,
            line_entry,
            fence,
            ambient,
            sequence,
        )
    } else {
        if !recovered {
            emit_missing(i.rb(), &mut rhs, item_origin, true);
        }
        complete(handoff(rhs), line_entry)
    };
    i.state.finish_node();
    exit
}

fn missing_close(
    mut i: SyntaxIn,
    mut item: Item,
    item_origin: usize,
    line_entry: LineEntry,
) -> NormalizedExit {
    emit_missing(i.rb(), &mut item, item_origin, true);
    complete(handoff(item), line_entry)
}

fn emit_missing(i: SyntaxIn, item: &mut Item, item_origin: usize, eof_leading: bool) {
    let at = if item.payload_view().is_boundary() {
        item.payload_view()
            .pending_boundary()
            .expect("a boundary retains its coordinate")
            .coordinate()
    } else {
        if eof_leading && item.payload_view().is_eof() {
            item.emit_eof_leading(&mut *i.state);
        }
        item.extent(item_origin).recovery_range().start
    };
    emit_recovery_missing(i, LeadingTrivia::default(), at);
}

fn error_item(i: SyntaxIn, item: Item, item_origin: usize) {
    emit_recovery_error_item(i, item, item_origin);
}

#[allow(clippy::too_many_arguments)]
fn error_run(
    i: SyntaxIn,
    mut item: Item,
    baseline: usize,
    stops: Stops,
    mut item_origin: usize,
    mut line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    spread: bool,
) -> (Item, usize, LineEntry) {
    emit_recovery_error_run(i, |run| {
        loop {
            let continues_operator_spelling = spread && is_operator_shaped_unknown(&item);
            run.emit_item_as(item, item_origin);
            if continues_operator_spelling {
                while let Some(token) =
                    run.lexical(|mut lex| lex.token(scan_operator_shaped_unknown))
                {
                    item_origin = item_origin
                        .checked_add(token.text.len())
                        .expect("a lexical successor coordinate fits usize");
                    run.emit_item_as(
                        Item::plain(LeadingTrivia::default(), Payload::Token(token)),
                        item_origin,
                    );
                }
            }
            (item, item_origin, line_entry) = run.lexical(|lex| {
                scan_expression_item_lexical(
                    lex,
                    OperatorSite::Nud,
                    item_origin,
                    line_entry,
                    fence,
                    baseline,
                    stops,
                )
            });
            if is_run_boundary(&item, baseline, spread, true) || is_nud_item(&item) {
                return (item, item_origin, line_entry);
            }
        }
    })
}

fn is_run_boundary(item: &Item, baseline: usize, spread: bool, newline: bool) -> bool {
    item.payload_view().is_boundary()
        || item.payload_view().is_eof()
        || is_separator(item)
        || is_close(item)
        || (spread && is_spread_item(item))
        || (newline && implicit_delimited_newline(baseline, item.leading_view()))
}

fn is_spread_item(item: &Item) -> bool {
    token_kind(item) == Some(TokenKind::DotDot)
}
