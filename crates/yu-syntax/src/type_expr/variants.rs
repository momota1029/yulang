//! Effect-row and polymorphic-variant type primaries.

use crate::ambient_claim::AmbientClaimContext;

use crate::syntax_kind::SyntaxKind;

use crate::type_expr::{
    TypeApplyBoundary, TypeDelimitedOwner, TypeMlContext, TypeOuterBoundary,
    continue_type_tail_normalized, indentation_after_newline, is_type_caller_boundary,
    is_type_mismatched_close, is_type_nud, is_type_outer_boundary, is_type_outer_close,
    is_type_payload_boundary, is_type_polymorphic_variant_tag_name, type_delimited_baseline,
    type_delimited_normalized, type_expr_from_nud_normalized,
    type_nud_item_with_pipe_lexical_normalized,
    type_nud_item_with_pipe_lexical_normalized_in_error_run, with_type_outer_close,
};
use crate::{
    cursor::SyntaxIn,
    cursor::recovery::{
        emit::{
            emit_recovery_error_item, emit_recovery_error_run, emit_recovery_missing,
            emit_token_item,
        },
        emit_structured_recovery_error_from_item,
    },
    handoff::{Either, NormalizedExit, complete, handoff},
    lexical::{
        current_item::LineEntry,
        item::{Item, LeadingTrivia, TokenKind},
        observation::token_kind,
        position::{advanced_origin, suffix_marker},
        stops::Stops,
        yumark::FenceBoundary,
    },
};

#[allow(clippy::too_many_arguments)]
pub(super) fn type_effect_row_normalized(
    mut i: SyntaxIn,
    apostrophe: Item,
    baseline: usize,
    type_ml: TypeMlContext,
    apply_boundary: Option<TypeApplyBoundary>,
    outer_separators: bool,
    outer_closes: u8,
    caller_stops: Stops,
    outer_boundary: TypeOuterBoundary,
    pipe_lexical: bool,
    mut item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    i.state.start_node(SyntaxKind::EffectRowType.into());
    emit_token_item(&mut i, apostrophe);
    let (open, next_origin, next_line_entry) = type_nud_item_with_pipe_lexical_normalized(
        i.rb(),
        item_origin,
        line_entry,
        fence,
        pipe_lexical,
        ambient,
    );
    item_origin = next_origin;
    debug_assert_eq!(token_kind(&open), Some(TokenKind::LBracket));
    debug_assert!(open.leading_view().is_grammar_empty());
    emit_token_item(&mut i, open);
    let entry = suffix_marker(i.rb());
    let exit = type_delimited_normalized(
        i.rb(),
        TokenKind::RBracket,
        baseline,
        TypeDelimitedOwner::EffectRow,
        false,
        type_ml,
        outer_closes,
        caller_stops,
        pipe_lexical,
        item_origin,
        next_line_entry,
        fence,
        ambient,
    );
    item_origin = advanced_origin(item_origin, entry, i.rb());
    i.state.finish_node();
    continue_type_tail_normalized(
        i,
        baseline,
        type_ml,
        apply_boundary,
        outer_separators,
        outer_closes,
        caller_stops,
        outer_boundary,
        pipe_lexical,
        exit,
        item_origin,
        fence,
        ambient,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn type_polymorphic_variant_normalized(
    mut i: SyntaxIn,
    colon: Item,
    baseline: usize,
    type_ml: TypeMlContext,
    apply_boundary: Option<TypeApplyBoundary>,
    outer_separators: bool,
    outer_closes: u8,
    caller_stops: Stops,
    outer_boundary: TypeOuterBoundary,
    pipe_lexical: bool,
    mut item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    #[cfg(test)]
    ambient.observe(crate::ambient_claim::ProofSite::PolymorphicVariant);
    i.state
        .start_node(SyntaxKind::PolymorphicVariantType.into());
    emit_token_item(&mut i, colon);

    let (open, next_origin, next_line_entry) = type_nud_item_with_pipe_lexical_normalized(
        i.rb(),
        item_origin,
        line_entry,
        fence,
        pipe_lexical,
        ambient,
    );
    item_origin = next_origin;
    if token_kind(&open) != Some(TokenKind::LBrace) {
        return type_polymorphic_variant_unbraced_normalized(
            i,
            open,
            baseline,
            type_ml,
            apply_boundary,
            outer_separators,
            outer_closes,
            caller_stops,
            outer_boundary,
            pipe_lexical,
            item_origin,
            next_line_entry,
            fence,
            ambient,
        );
    }
    debug_assert!(open.leading_view().is_grammar_empty());
    emit_token_item(&mut i, open);

    let entry = suffix_marker(i.rb());
    let exit = type_polymorphic_variant_tags_normalized(
        i.rb(),
        baseline,
        type_ml.dormant(),
        outer_separators,
        with_type_outer_close(outer_closes, TokenKind::RBrace),
        caller_stops,
        pipe_lexical,
        item_origin,
        next_line_entry,
        fence,
        ambient,
    );
    item_origin = advanced_origin(item_origin, entry, i.rb());
    i.state.finish_node();
    if !matches!(exit, NormalizedExit::Complete(Ok(()), _)) {
        return exit;
    }
    continue_type_tail_normalized(
        i,
        baseline,
        type_ml,
        apply_boundary,
        outer_separators,
        outer_closes,
        caller_stops,
        outer_boundary,
        pipe_lexical,
        exit,
        item_origin,
        fence,
        ambient,
    )
}

#[allow(clippy::too_many_arguments)]
fn type_polymorphic_variant_unbraced_normalized(
    mut i: SyntaxIn,
    mut item: Item,
    baseline: usize,
    type_ml: TypeMlContext,
    apply_boundary: Option<TypeApplyBoundary>,
    outer_separators: bool,
    outer_closes: u8,
    caller_stops: Stops,
    outer_boundary: TypeOuterBoundary,
    pipe_lexical: bool,
    mut item_origin: usize,
    mut line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    loop {
        if item.payload_view().is_boundary() || item.payload_view().is_eof() {
            // A committed bar's tag slot is unfilled. A boundary or EOF
            // belongs to the surrounding owner and supplies no Error bytes.
            emit_polymorphic_variant_missing(i.rb(), &item, item_origin);
            i.state.finish_node();
            return complete(handoff(item), line_entry);
        }
        if !is_type_polymorphic_variant_tag_name(&item) {
            emit_polymorphic_variant_token_error(i.rb(), item, item_origin);
            let (next, next_origin, next_line_entry) = type_nud_item_with_pipe_lexical_normalized(
                i.rb(),
                item_origin,
                line_entry,
                fence,
                pipe_lexical,
                ambient,
            );
            item_origin = next_origin;
            line_entry = next_line_entry;
            i.state.finish_node();
            return continue_type_tail_normalized(
                i,
                baseline,
                type_ml,
                apply_boundary,
                outer_separators,
                outer_closes,
                caller_stops,
                outer_boundary,
                pipe_lexical,
                complete(handoff(next), line_entry),
                item_origin,
                fence,
                ambient,
            );
        }
        item.emit_all_remaining_leading(&mut *i.state);
        let entry = suffix_marker(i.rb());
        let exit = type_polymorphic_variant_tag_normalized(
            i.rb(),
            item,
            baseline,
            type_ml.dormant(),
            outer_closes,
            caller_stops,
            if outer_boundary.contains(TypeOuterBoundary::EQUALS) {
                TypeOuterBoundary::EQUALS
            } else {
                TypeOuterBoundary::NONE
            },
            true,
            item_origin,
            line_entry,
            fence,
            ambient,
        );
        item_origin = advanced_origin(item_origin, entry, i.rb());
        let NormalizedExit::Complete(tag_exit, next_line_entry) = exit else {
            unreachable!("normalized Type owners do not defer")
        };
        line_entry = next_line_entry;
        let (mut next, next_origin, next_line_entry) = match tag_exit {
            Ok(()) => type_nud_item_with_pipe_lexical_normalized(
                i.rb(),
                item_origin,
                line_entry,
                fence,
                true,
                ambient,
            ),
            Err(Either::Left(next)) => (next, item_origin, line_entry),
            Err(Either::Right(end)) => {
                i.state.finish_node();
                return complete(handoff(end.item), line_entry);
            }
        };
        item_origin = next_origin;
        line_entry = next_line_entry;
        if next.payload_view().is_boundary() || token_kind(&next) != Some(TokenKind::Pipe) {
            i.state.finish_node();
            return continue_type_tail_normalized(
                i,
                baseline,
                type_ml,
                apply_boundary,
                outer_separators,
                outer_closes,
                caller_stops,
                outer_boundary,
                pipe_lexical,
                complete(handoff(next), line_entry),
                item_origin,
                fence,
                ambient,
            );
        }
        next.emit_all_remaining_leading(&mut *i.state);
        emit_token_item(&mut i, next);
        let (mut colon, colon_origin, colon_line_entry) =
            type_nud_item_with_pipe_lexical_normalized(
                i.rb(),
                item_origin,
                line_entry,
                fence,
                pipe_lexical,
                ambient,
            );
        item_origin = colon_origin;
        line_entry = colon_line_entry;
        if colon.payload_view().is_boundary() || colon.payload_view().is_eof() {
            emit_polymorphic_variant_missing(i.rb(), &colon, item_origin);
            i.state.finish_node();
            return complete(handoff(colon), line_entry);
        }
        if !matches!(
            token_kind(&colon),
            Some(TokenKind::PolymorphicVariantColon | TokenKind::Colon)
        ) {
            emit_polymorphic_variant_token_error(i.rb(), colon, item_origin);
            let (next, next_origin, next_line_entry) = type_nud_item_with_pipe_lexical_normalized(
                i.rb(),
                item_origin,
                line_entry,
                fence,
                pipe_lexical,
                ambient,
            );
            item_origin = next_origin;
            line_entry = next_line_entry;
            i.state.finish_node();
            return continue_type_tail_normalized(
                i,
                baseline,
                type_ml,
                apply_boundary,
                outer_separators,
                outer_closes,
                caller_stops,
                outer_boundary,
                pipe_lexical,
                complete(handoff(next), line_entry),
                item_origin,
                fence,
                ambient,
            );
        }
        colon.emit_all_remaining_leading(&mut *i.state);
        emit_token_item(&mut i, colon);
        (item, item_origin, line_entry) = type_nud_item_with_pipe_lexical_normalized(
            i.rb(),
            item_origin,
            line_entry,
            fence,
            pipe_lexical,
            ambient,
        );
    }
}

#[derive(Clone, Copy)]
enum TagPosition {
    Open,
    AfterTag,
    Unfilled,
    Filled,
}

#[allow(clippy::too_many_arguments)]
fn type_polymorphic_variant_tags_normalized(
    mut i: SyntaxIn,
    incoming_baseline: usize,
    type_ml: TypeMlContext,
    outer_separators: bool,
    outer_closes: u8,
    caller_stops: Stops,
    pipe_lexical: bool,
    mut item_origin: usize,
    mut line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    let (mut item, next_origin, next_line_entry) = type_nud_item_with_pipe_lexical_normalized(
        i.rb(),
        item_origin,
        line_entry,
        fence,
        pipe_lexical,
        ambient,
    );
    item_origin = next_origin;
    line_entry = next_line_entry;
    let baseline = type_delimited_baseline(incoming_baseline, item.leading_view());
    let mut position = TagPosition::Open;

    if item.payload_view().is_boundary() {
        return type_polymorphic_variant_boundary(i, item, position, item_origin, line_entry);
    }
    item.emit_all_remaining_leading(&mut *i.state);

    loop {
        if item.payload_view().is_boundary() {
            return type_polymorphic_variant_boundary(i, item, position, item_origin, line_entry);
        }
        if let Some(indentation) = indentation_after_newline(item.leading_view()) {
            if indentation > baseline {
                return type_polymorphic_variant_boundary(
                    i,
                    item,
                    position,
                    item_origin,
                    line_entry,
                );
            }
            item.emit_all_remaining_leading(&mut *i.state);
            if matches!(position, TagPosition::AfterTag) {
                position = TagPosition::Unfilled;
            }
            continue;
        }
        if token_kind(&item) == Some(TokenKind::RBrace) {
            item.emit_all_remaining_leading(&mut *i.state);
            emit_token_item(&mut i, item);
            return complete(Ok(()), line_entry);
        }
        if is_type_caller_boundary(&item, caller_stops)
            && !is_type_polymorphic_variant_tag_name(&item)
        {
            return type_polymorphic_variant_boundary(i, item, position, item_origin, line_entry);
        }
        if is_type_mismatched_close(&item, TokenKind::RBrace) {
            if is_type_outer_close(&item, outer_closes) {
                return type_polymorphic_variant_boundary(
                    i,
                    item,
                    position,
                    item_origin,
                    line_entry,
                );
            }
            item.emit_all_remaining_leading(&mut *i.state);
            i.state
                .start_node(SyntaxKind::PolymorphicVariantForeignClose.into());
            emit_polymorphic_variant_token_error(i.rb(), item, item_origin);
            i.state.finish_node();
            (item, item_origin, line_entry) = type_nud_item_with_pipe_lexical_normalized(
                i.rb(),
                item_origin,
                line_entry,
                fence,
                pipe_lexical,
                ambient,
            );
            continue;
        }
        if token_kind(&item) == Some(TokenKind::Comma) {
            item.emit_all_remaining_leading(&mut *i.state);
            if !matches!(position, TagPosition::AfterTag) {
                emit_polymorphic_variant_missing(i.rb(), &item, item_origin);
                position = TagPosition::Filled;
            } else {
                position = TagPosition::Unfilled;
            }
            emit_token_item(&mut i, item);
            (item, item_origin, line_entry) = type_nud_item_with_pipe_lexical_normalized(
                i.rb(),
                item_origin,
                line_entry,
                fence,
                pipe_lexical,
                ambient,
            );
            continue;
        }
        if token_kind(&item) == Some(TokenKind::Semicolon) {
            if outer_separators {
                return type_polymorphic_variant_boundary(
                    i,
                    item,
                    position,
                    item_origin,
                    line_entry,
                );
            }
            item.emit_all_remaining_leading(&mut *i.state);
            emit_polymorphic_variant_token_error(i.rb(), item, item_origin);
            (item, item_origin, line_entry) = type_nud_item_with_pipe_lexical_normalized(
                i.rb(),
                item_origin,
                line_entry,
                fence,
                pipe_lexical,
                ambient,
            );
            continue;
        }
        if item.payload_view().is_eof() {
            return type_polymorphic_variant_boundary(i, item, position, item_origin, line_entry);
        }

        item.emit_all_remaining_leading(&mut *i.state);
        let entry = suffix_marker(i.rb());
        let exit = if is_type_polymorphic_variant_tag_name(&item) {
            type_polymorphic_variant_tag_normalized(
                i.rb(),
                item,
                baseline,
                type_ml,
                outer_closes,
                caller_stops,
                TypeOuterBoundary::NONE,
                pipe_lexical,
                item_origin,
                line_entry,
                fence,
                ambient,
            )
        } else if is_type_nud(&item) {
            type_polymorphic_variant_wrong_kind_tag_normalized(
                i.rb(),
                item,
                baseline,
                type_ml,
                outer_closes,
                caller_stops,
                pipe_lexical,
                item_origin,
                line_entry,
                fence,
                ambient,
            )
        } else {
            type_polymorphic_variant_malformed_tag_normalized(
                i.rb(),
                item,
                baseline,
                type_ml,
                outer_closes,
                caller_stops,
                pipe_lexical,
                item_origin,
                line_entry,
                fence,
                ambient,
            )
        };
        item_origin = advanced_origin(item_origin, entry, i.rb());
        position = TagPosition::AfterTag;
        let NormalizedExit::Complete(exit, next_line_entry) = exit else {
            unreachable!("normalized Type owners do not defer")
        };
        line_entry = next_line_entry;
        item = match exit {
            Ok(()) => {
                let (next, next_origin, next_line_entry) =
                    type_nud_item_with_pipe_lexical_normalized(
                        i.rb(),
                        item_origin,
                        line_entry,
                        fence,
                        pipe_lexical,
                        ambient,
                    );
                item_origin = next_origin;
                line_entry = next_line_entry;
                next
            }
            Err(Either::Left(next)) if next.payload_view().is_boundary() => {
                return type_polymorphic_variant_boundary(
                    i,
                    next,
                    position,
                    item_origin,
                    line_entry,
                );
            }
            Err(Either::Left(next)) if is_type_caller_boundary(&next, caller_stops) => {
                return type_polymorphic_variant_boundary(
                    i,
                    next,
                    position,
                    item_origin,
                    line_entry,
                );
            }
            Err(Either::Left(next)) => next,
            Err(Either::Right(end)) => end.item,
        };
    }
}

fn type_polymorphic_variant_boundary(
    mut i: SyntaxIn,
    item: Item,
    position: TagPosition,
    item_origin: usize,
    line_entry: LineEntry,
) -> NormalizedExit {
    if matches!(position, TagPosition::Unfilled) {
        emit_polymorphic_variant_missing(i.rb(), &item, item_origin);
    }
    emit_polymorphic_variant_missing(i.rb(), &item, item_origin);
    complete(handoff(item), line_entry)
}

fn emit_polymorphic_variant_missing(i: SyntaxIn, item: &Item, item_origin: usize) {
    let at = item.payload_view().pending_boundary().map_or_else(
        || item.extent(item_origin).recovery_range().start,
        |boundary| boundary.coordinate(),
    );
    emit_recovery_missing(i, LeadingTrivia::default(), at);
}

fn emit_polymorphic_variant_token_error(i: SyntaxIn, item: Item, item_origin: usize) {
    emit_recovery_error_item(i, item, item_origin);
}

#[allow(clippy::too_many_arguments)]
fn type_polymorphic_variant_tag_normalized(
    mut i: SyntaxIn,
    name: Item,
    baseline: usize,
    type_ml: TypeMlContext,
    outer_closes: u8,
    caller_stops: Stops,
    outer_boundary: TypeOuterBoundary,
    pipe_lexical: bool,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    i.state.start_node(SyntaxKind::PolymorphicVariantTag.into());
    let exit = type_polymorphic_variant_tag_after_name_normalized(
        i.rb(),
        item_origin,
        line_entry,
        fence,
        name,
        baseline,
        type_ml,
        outer_closes,
        caller_stops,
        outer_boundary,
        pipe_lexical,
        ambient,
    );
    i.state.finish_node();
    exit
}

#[allow(clippy::too_many_arguments)]
fn type_polymorphic_variant_wrong_kind_tag_normalized(
    mut i: SyntaxIn,
    primary: Item,
    baseline: usize,
    type_ml: TypeMlContext,
    outer_closes: u8,
    caller_stops: Stops,
    pipe_lexical: bool,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    i.state.start_node(SyntaxKind::PolymorphicVariantTag.into());
    let exit = type_polymorphic_variant_tag_after_wrong_kind_normalized(
        i.rb(),
        primary,
        baseline,
        type_ml,
        outer_closes,
        caller_stops,
        pipe_lexical,
        item_origin,
        line_entry,
        fence,
        ambient,
    );
    i.state.finish_node();
    exit
}

#[allow(clippy::too_many_arguments)]
fn type_polymorphic_variant_tag_after_name_normalized(
    mut i: SyntaxIn,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    name: Item,
    baseline: usize,
    type_ml: TypeMlContext,
    outer_closes: u8,
    caller_stops: Stops,
    outer_boundary: TypeOuterBoundary,
    pipe_lexical: bool,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    emit_token_item(&mut i, name);
    let (item, item_origin, line_entry) = type_nud_item_with_pipe_lexical_normalized(
        i.rb(),
        item_origin,
        line_entry,
        fence,
        pipe_lexical,
        ambient,
    );
    type_polymorphic_variant_tag_payloads_normalized(
        i,
        item,
        baseline,
        type_ml,
        outer_closes,
        caller_stops,
        outer_boundary,
        pipe_lexical,
        false,
        item_origin,
        line_entry,
        fence,
        ambient,
    )
}

#[allow(clippy::too_many_arguments)]
fn type_polymorphic_variant_tag_after_wrong_kind_normalized(
    mut i: SyntaxIn,
    primary: Item,
    baseline: usize,
    type_ml: TypeMlContext,
    outer_closes: u8,
    caller_stops: Stops,
    pipe_lexical: bool,
    mut item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    let successor_origin = item_origin;
    let exit = emit_structured_recovery_error_from_item(i.rb(), primary, |mut nested, primary| {
        let entry = suffix_marker(nested.rb());
        let exit = type_expr_from_nud_normalized(
            nested.rb(),
            primary,
            baseline,
            type_ml.enter_non_type_apply(),
            None,
            true,
            outer_closes,
            caller_stops,
            TypeOuterBoundary::NONE,
            pipe_lexical,
            successor_origin,
            line_entry,
            fence,
            ambient,
        );
        let post_origin = advanced_origin(successor_origin, entry, nested.rb());
        let end = structured_tag_name_end(&exit, post_origin);
        ((exit, post_origin), end)
    });
    let (exit, next_origin) = exit;
    item_origin = next_origin;
    type_polymorphic_variant_tag_payloads_after_head_normalized(
        i,
        exit,
        baseline,
        type_ml,
        outer_closes,
        caller_stops,
        pipe_lexical,
        item_origin,
        fence,
        ambient,
    )
}

#[allow(clippy::too_many_arguments)]
fn type_polymorphic_variant_malformed_tag_normalized(
    mut i: SyntaxIn,
    mut item: Item,
    baseline: usize,
    type_ml: TypeMlContext,
    outer_closes: u8,
    caller_stops: Stops,
    pipe_lexical: bool,
    mut item_origin: usize,
    mut line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    i.state.start_node(SyntaxKind::PolymorphicVariantTag.into());
    let (next, next_origin, next_line_entry) = recover_polymorphic_variant_run(
        i.rb(),
        item,
        caller_stops,
        TypeOuterBoundary::NONE,
        pipe_lexical,
        item_origin,
        line_entry,
        fence,
        ambient,
    );
    item = next;
    item_origin = next_origin;
    line_entry = next_line_entry;
    let exit = if is_polymorphic_variant_retry_boundary(&item, caller_stops) {
        complete(handoff(item), line_entry)
    } else {
        item.emit_all_remaining_leading(&mut *i.state);
        if is_type_polymorphic_variant_tag_name(&item) {
            type_polymorphic_variant_tag_after_name_normalized(
                i.rb(),
                item_origin,
                line_entry,
                fence,
                item,
                baseline,
                type_ml,
                outer_closes,
                caller_stops,
                TypeOuterBoundary::NONE,
                pipe_lexical,
                ambient,
            )
        } else {
            type_polymorphic_variant_tag_after_wrong_kind_normalized(
                i.rb(),
                item,
                baseline,
                type_ml,
                outer_closes,
                caller_stops,
                pipe_lexical,
                item_origin,
                line_entry,
                fence,
                ambient,
            )
        }
    };
    i.state.finish_node();
    exit
}

fn structured_tag_name_end(exit: &NormalizedExit, post_origin: usize) -> usize {
    let NormalizedExit::Complete(exit, _) = exit else {
        unreachable!("normalized Type owners do not defer")
    };
    match exit {
        Ok(()) => post_origin,
        Err(Either::Left(item)) => pending_structured_end(item, post_origin),
        Err(Either::Right(end)) => pending_structured_end(&end.item, post_origin),
    }
}

fn pending_structured_end(item: &Item, post_origin: usize) -> usize {
    let pending = item.extent(post_origin).recovery_range();
    if pending.start < pending.end {
        pending.start
    } else {
        post_origin
    }
}

/// A malformed prefix is consumed once, up to a retry NUD or owner boundary.
/// The caller owns both the initial gap and the returned Item's leading.
#[allow(clippy::too_many_arguments)]
fn recover_polymorphic_variant_run(
    i: SyntaxIn,
    mut item: Item,
    caller_stops: Stops,
    outer_boundary: TypeOuterBoundary,
    pipe_lexical: bool,
    mut item_origin: usize,
    mut line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> (Item, usize, LineEntry) {
    emit_recovery_error_run(i, |run| {
        loop {
            run.emit_item_as(item, item_origin);
            (item, item_origin, line_entry) =
                type_nud_item_with_pipe_lexical_normalized_in_error_run(
                    run,
                    item_origin,
                    line_entry,
                    fence,
                    pipe_lexical,
                    ambient,
                );
            if is_polymorphic_variant_retry_boundary(&item, caller_stops)
                || is_type_outer_boundary(&item, outer_boundary)
                || is_type_nud(&item)
            {
                return (item, item_origin, line_entry);
            }
        }
    })
}

#[allow(clippy::too_many_arguments)]
fn type_polymorphic_variant_tag_payloads_after_head_normalized(
    mut i: SyntaxIn,
    exit: NormalizedExit,
    baseline: usize,
    type_ml: TypeMlContext,
    outer_closes: u8,
    caller_stops: Stops,
    pipe_lexical: bool,
    item_origin: usize,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    let NormalizedExit::Complete(exit, line_entry) = exit else {
        unreachable!("normalized Type owners do not defer")
    };
    let (item, item_origin, line_entry) = match exit {
        Ok(()) => type_nud_item_with_pipe_lexical_normalized(
            i.rb(),
            item_origin,
            line_entry,
            fence,
            pipe_lexical,
            ambient,
        ),
        Err(Either::Left(item)) if item.payload_view().is_boundary() => {
            return complete(handoff(item), line_entry);
        }
        Err(Either::Left(item)) if is_type_caller_boundary(&item, caller_stops) => {
            return complete(handoff(item), line_entry);
        }
        Err(Either::Left(item)) => (item, item_origin, line_entry),
        Err(Either::Right(end)) => return complete(handoff(end.item), line_entry),
    };
    type_polymorphic_variant_tag_payloads_normalized(
        i,
        item,
        baseline,
        type_ml,
        outer_closes,
        caller_stops,
        TypeOuterBoundary::NONE,
        pipe_lexical,
        true,
        item_origin,
        line_entry,
        fence,
        ambient,
    )
}

#[allow(clippy::too_many_arguments)]
fn type_polymorphic_variant_tag_payloads_normalized(
    mut i: SyntaxIn,
    mut item: Item,
    baseline: usize,
    type_ml: TypeMlContext,
    outer_closes: u8,
    caller_stops: Stops,
    outer_boundary: TypeOuterBoundary,
    pipe_lexical: bool,
    mut completed_payload: bool,
    mut item_origin: usize,
    mut line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    loop {
        if item.payload_view().is_boundary() {
            return complete(handoff(item), line_entry);
        }
        if is_type_outer_boundary(&item, outer_boundary)
            || (completed_payload && is_type_caller_boundary(&item, caller_stops))
        {
            return complete(handoff(item), line_entry);
        }
        if is_type_polymorphic_variant_payload_boundary(&item) {
            return complete(handoff(item), line_entry);
        }
        if is_type_nud(&item) {
            let entry = suffix_marker(i.rb());
            let exit = type_polymorphic_variant_payload_normalized(
                i.rb(),
                item,
                baseline,
                type_ml,
                outer_closes,
                caller_stops,
                outer_boundary,
                pipe_lexical,
                item_origin,
                line_entry,
                fence,
                ambient,
            );
            item_origin = advanced_origin(item_origin, entry, i.rb());
            let NormalizedExit::Complete(exit, next_line_entry) = exit else {
                unreachable!("normalized Type owners do not defer")
            };
            line_entry = next_line_entry;
            item = match exit {
                Ok(()) => {
                    let (next, next_origin, next_line_entry) =
                        type_nud_item_with_pipe_lexical_normalized(
                            i.rb(),
                            item_origin,
                            line_entry,
                            fence,
                            pipe_lexical,
                            ambient,
                        );
                    item_origin = next_origin;
                    line_entry = next_line_entry;
                    next
                }
                Err(Either::Left(next)) => next,
                Err(Either::Right(end)) => return complete(handoff(end.item), line_entry),
            };
            completed_payload = true;
            continue;
        }
        if !is_type_payload_boundary(item.leading_view()) {
            return complete(handoff(item), line_entry);
        }
        let entry = suffix_marker(i.rb());
        let exit = type_polymorphic_variant_malformed_payload_normalized(
            i.rb(),
            item,
            baseline,
            type_ml,
            outer_closes,
            caller_stops,
            outer_boundary,
            pipe_lexical,
            item_origin,
            line_entry,
            fence,
            ambient,
        );
        item_origin = advanced_origin(item_origin, entry, i.rb());
        let NormalizedExit::Complete(exit, next_line_entry) = exit else {
            unreachable!("normalized Type owners do not defer")
        };
        line_entry = next_line_entry;
        item = match exit {
            Ok(()) => {
                let (next, next_origin, next_line_entry) =
                    type_nud_item_with_pipe_lexical_normalized(
                        i.rb(),
                        item_origin,
                        line_entry,
                        fence,
                        pipe_lexical,
                        ambient,
                    );
                item_origin = next_origin;
                line_entry = next_line_entry;
                next
            }
            Err(Either::Left(next)) if next.payload_view().is_boundary() => {
                return complete(handoff(next), line_entry);
            }
            Err(Either::Left(next)) if is_type_caller_boundary(&next, caller_stops) => {
                return complete(handoff(next), line_entry);
            }
            Err(Either::Left(next)) => next,
            Err(Either::Right(end)) => return complete(handoff(end.item), line_entry),
        };
    }
}

#[allow(clippy::too_many_arguments)]
fn type_polymorphic_variant_payload_normalized(
    mut i: SyntaxIn,
    mut primary: Item,
    baseline: usize,
    type_ml: TypeMlContext,
    outer_closes: u8,
    caller_stops: Stops,
    outer_boundary: TypeOuterBoundary,
    pipe_lexical: bool,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    i.state
        .start_node(SyntaxKind::PolymorphicVariantPayload.into());
    if primary.leading_view().is_grammar_empty() {
        emit_polymorphic_variant_missing(i.rb(), &primary, item_origin);
    } else {
        primary.emit_all_remaining_leading(&mut *i.state);
    }
    let exit = type_expr_from_nud_normalized(
        i.rb(),
        primary,
        baseline,
        type_ml.enter_non_type_apply(),
        None,
        true,
        outer_closes,
        caller_stops,
        outer_boundary,
        pipe_lexical,
        item_origin,
        line_entry,
        fence,
        ambient,
    );
    i.state.finish_node();
    exit
}

#[allow(clippy::too_many_arguments)]
fn type_polymorphic_variant_malformed_payload_normalized(
    mut i: SyntaxIn,
    mut item: Item,
    baseline: usize,
    type_ml: TypeMlContext,
    outer_closes: u8,
    caller_stops: Stops,
    outer_boundary: TypeOuterBoundary,
    pipe_lexical: bool,
    mut item_origin: usize,
    mut line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    i.state
        .start_node(SyntaxKind::PolymorphicVariantPayload.into());
    if item.payload_view().is_boundary() {
        i.state.finish_node();
        return complete(handoff(item), line_entry);
    }
    item.emit_all_remaining_leading(&mut *i.state);
    (item, item_origin, line_entry) = recover_polymorphic_variant_run(
        i.rb(),
        item,
        caller_stops,
        outer_boundary,
        pipe_lexical,
        item_origin,
        line_entry,
        fence,
        ambient,
    );
    let exit = if is_polymorphic_variant_retry_boundary(&item, caller_stops)
        || is_type_outer_boundary(&item, outer_boundary)
    {
        complete(handoff(item), line_entry)
    } else {
        item.emit_all_remaining_leading(&mut *i.state);
        type_expr_from_nud_normalized(
            i.rb(),
            item,
            baseline,
            type_ml.enter_non_type_apply(),
            None,
            true,
            outer_closes,
            caller_stops,
            outer_boundary,
            pipe_lexical,
            item_origin,
            line_entry,
            fence,
            ambient,
        )
    };
    i.state.finish_node();
    exit
}

fn is_type_polymorphic_variant_payload_boundary(item: &Item) -> bool {
    indentation_after_newline(item.leading_view()).is_some()
        || matches!(
            token_kind(item),
            Some(
                TokenKind::Comma
                    | TokenKind::Semicolon
                    | TokenKind::Pipe
                    | TokenKind::RParen
                    | TokenKind::RBracket
                    | TokenKind::RBrace
            )
        )
        || item.payload_view().is_eof()
}

fn is_polymorphic_variant_retry_boundary(item: &Item, caller_stops: Stops) -> bool {
    item.payload_view().is_boundary()
        || is_type_polymorphic_variant_payload_boundary(item)
        || is_type_caller_boundary(item, caller_stops)
}
