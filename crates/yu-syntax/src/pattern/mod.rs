//! Source-free direct Pattern construction.

use crate::ambient_claim::AmbientClaimContext;
#[cfg(test)]
use crate::ambient_claim::AmbientClaimView;
use reborrow_generic::Reborrow as _;

use crate::syntax_kind::SyntaxKind;

mod delimited;
#[cfg(test)]
use crate::handoff::{TailExit, ordinary_exit};

use crate::{
    cursor::recovery::emit::{emit_recovery_error_run, emit_recovery_missing, emit_token_item},
    cursor::{LexIn, SyntaxIn},
    handoff::{Either, NormalizedExit, complete, handoff},
    lexical::{
        current_item::{LineEntry, current_item_with_leading},
        expression_item::{scan_pattern_quote_literal_payload, scan_short_rule_literal_payload},
        item::{Item, LeadingTrivia, Payload, TokenKind},
        lexer::{scan_identifier, scan_pattern_nud_payload, scan_pattern_payload},
        observation::{
            delimited_baseline, implicit_delimited_newline, is_contextual_word, token_kind,
        },
        position::{advanced_origin, suffix_marker},
        stops::{STOP_ARROW, STOP_COMMA, STOP_IN, STOP_SEMICOLON, Stops, stops_for},
        yumark::FenceBoundary,
    },
    literal::{
        NormalizedRuleLiteralExit, NormalizedStringLiteralExit, rule_literal_normalized,
        string_literal_with_virtual_statements_normalized, string_mode_from_opener,
    },
    statement::StatementLineHandoff,
    type_expr::{
        TypeOuterBoundary,
        required_type_expr_with_caller_stops_and_outer_boundary_normalized_with_ambient,
        type_nud_item_normalized_with_ambient,
    },
};

use crate::pattern::delimited::{list_pattern, parenthesized_pattern, record_pattern};

/// Caller-owned Pattern grammar boundaries. Nested delimiters replace its
/// non-close bits with their local comma/close mask; only the separate,
/// explicitly filtered caller-close capability is carried inward.
pub(super) type PatternStops = u32;

pub(super) const PATTERN_STOP_COLON: PatternStops = 1 << 0;
pub(super) const PATTERN_STOP_ARROW: PatternStops = 1 << 1;
pub(super) const PATTERN_STOP_ARM_GUARD_IF: PatternStops = 1 << 2;
pub(super) const PATTERN_STOP_ARM_GUARD_WHERE: PatternStops = 1 << 3;
pub(super) const PATTERN_STOP_COMMA: PatternStops = 1 << 4;
pub(super) const PATTERN_STOP_SEMICOLON: PatternStops = 1 << 5;
pub(super) const PATTERN_STOP_RPAREN: PatternStops = 1 << 6;
pub(super) const PATTERN_STOP_RBRACKET: PatternStops = 1 << 7;
pub(super) const PATTERN_STOP_RBRACE: PatternStops = 1 << 8;
pub(super) const PATTERN_STOP_EQUALS: PatternStops = 1 << 9;
/// An arm owner may preserve a comma only while recovering a missing or
/// malformed first Pattern. It is deliberately not a completed-Pattern tail
/// boundary, so it cannot change ordinary case-arm grammar.
pub(super) const PATTERN_STOP_ARM_RECOVERY_SEPARATOR: PatternStops = 1 << 10;
pub(super) const PATTERN_STOP_IN: PatternStops = 1 << 11;
pub(super) const PATTERN_STOP_LBRACE: PatternStops = 1 << 12;
pub(super) const PATTERN_STOP_PRIMARY_COLON: PatternStops = 1 << 13;
/// The caller owns the next ordinary item rather than allowing it to begin a
/// Pattern ML-application argument.
pub(super) const PATTERN_STOP_ITEM: PatternStops = 1 << 14;
const PATTERN_STOP_RECOVERED_PRIMARY: PatternStops = 1 << 15;
/// Only an act's immediate member signature admits a deeper where clause.
/// Nested pattern delimiters replace this caller boundary with their own stops.
pub(super) const PATTERN_STOP_OPERATION_WHERE: PatternStops = 1 << 16;
pub(crate) const PATTERN_ARM_APPLICATION_STOPS: PatternStops = PATTERN_STOP_ITEM
    | PATTERN_STOP_ARROW
    | PATTERN_STOP_ARM_GUARD_IF
    | PATTERN_STOP_ARM_GUARD_WHERE;

#[cfg(test)]
pub(super) const PATTERN_DEFAULT_STOPS: PatternStops = PATTERN_STOP_COMMA
    | PATTERN_STOP_SEMICOLON
    | PATTERN_STOP_RPAREN
    | PATTERN_STOP_RBRACKET
    | PATTERN_STOP_RBRACE
    | PATTERN_STOP_EQUALS;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct PatternMandatorySlotPolicy {
    pub(super) fresh_primary_recovery_stops: PatternStops,
    pub(super) recovered_primary_tail_stops: PatternStops,
}

/// Explicit right-close authority for one mandatory Pattern call. The sealed
/// representation cannot carry general Pattern stop bits.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct PatternCallerCloses(u8);

impl PatternCallerCloses {
    pub(super) const NONE: Self = Self(0);
    pub(super) const RPAREN: Self = Self(1 << 0);
    pub(super) const RBRACKET: Self = Self(1 << 1);
    pub(super) const RBRACE: Self = Self(1 << 2);

    pub(super) const fn union(self, additional: Self) -> Self {
        Self(self.0 | additional.0)
    }

    fn with_close(self, close: TokenKind) -> Self {
        let close = match close {
            TokenKind::RParen => Self::RPAREN,
            TokenKind::RBracket => Self::RBRACKET,
            TokenKind::RBrace => Self::RBRACE,
            _ => unreachable!("Pattern caller-close capability contains only right closes"),
        };
        self.union(close)
    }

    fn contains(self, kind: TokenKind) -> bool {
        self.0 & Self::from_close(kind).0 != 0
    }

    fn from_close(kind: TokenKind) -> Self {
        match kind {
            TokenKind::RParen => Self::RPAREN,
            TokenKind::RBracket => Self::RBRACKET,
            TokenKind::RBrace => Self::RBRACE,
            _ => Self::NONE,
        }
    }

    fn pattern_stops(self) -> PatternStops {
        [
            (Self::RPAREN, PATTERN_STOP_RPAREN),
            (Self::RBRACKET, PATTERN_STOP_RBRACKET),
            (Self::RBRACE, PATTERN_STOP_RBRACE),
        ]
        .into_iter()
        .filter_map(|(close, stop)| self.contains_capability(close).then_some(stop))
        .fold(0, |stops, close| stops | close)
    }

    fn type_stops(self) -> Stops {
        [
            (TokenKind::RParen, Self::RPAREN),
            (TokenKind::RBracket, Self::RBRACKET),
            (TokenKind::RBrace, Self::RBRACE),
        ]
        .into_iter()
        .filter_map(|(kind, close)| self.contains_capability(close).then_some(stops_for(kind)))
        .fold(0, |stops, close| stops | close)
            & !(STOP_COMMA | STOP_SEMICOLON)
    }

    fn contains_capability(self, close: Self) -> bool {
        self.0 & close.0 != 0
    }
}

pub(super) fn pattern_stops_from_owner(stops: Stops) -> PatternStops {
    [
        (TokenKind::Colon, PATTERN_STOP_COLON),
        (TokenKind::Comma, PATTERN_STOP_COMMA),
        (TokenKind::Semicolon, PATTERN_STOP_SEMICOLON),
        (TokenKind::RParen, PATTERN_STOP_RPAREN),
        (TokenKind::RBracket, PATTERN_STOP_RBRACKET),
        (TokenKind::RBrace, PATTERN_STOP_RBRACE),
        (TokenKind::Arrow, PATTERN_STOP_ARROW),
    ]
    .into_iter()
    .filter_map(|(kind, stop)| crate::lexical::stops::active_stop_item(kind, stops).then_some(stop))
    .fold(0, |stops, stop| stops | stop)
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum PatternPrecedence {
    Lowest,
    TypeAnnotation,
    Alias,
    Alternation,
    MlApplication,
}

#[cfg(test)]
pub(super) fn pattern_with_stops(i: SyntaxIn, stops: PatternStops) -> TailExit {
    ordinary_exit(pattern_normalized(
        i,
        0,
        LineEntry::InLine,
        None,
        stops,
        Some(AmbientClaimView::root_statement(0)).into(),
    ))
}

pub(super) fn pattern_normalized(
    mut i: SyntaxIn,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    stops: PatternStops,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    let (item, item_origin, line_entry) =
        pattern_nud_item_normalized(i.rb(), item_origin, line_entry, fence, stops);
    pattern_from_item_normalized(
        i,
        item,
        PatternPrecedence::Lowest,
        0,
        stops,
        StatementLineHandoff::OrdinaryLayout,
        item_origin,
        line_entry,
        fence,
        ambient,
    )
}

#[allow(clippy::too_many_arguments)]
fn pattern_from_item_normalized(
    i: SyntaxIn,
    item: Item,
    minimum: PatternPrecedence,
    baseline: usize,
    stops: PatternStops,
    line_handoff: StatementLineHandoff,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    pattern_from_item_with_completion_normalized(
        i,
        item,
        minimum,
        baseline,
        stops,
        line_handoff,
        item_origin,
        line_entry,
        fence,
        ambient,
    )
    .0
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum PatternCompletion {
    Complete,
    Incomplete,
}

/// Native recovery readiness and unresolved path obligations are independent.
/// A later native retry may complete its slot; it cannot discharge a path
/// member that an earlier constructor left unresolved.
#[derive(Clone, Copy)]
struct PatternState {
    native: PatternCompletion,
    unresolved_path_member: bool,
    identifier_receiver: bool,
    explicit_constructor: bool,
    bare_identifier_head: bool,
    signature_type_found: bool,
}

impl PatternState {
    // WP-9. Lex the same inline argument openers that the arm
    // application rule can consume. Other bare names stay binders.
    fn accepts_payload(&self, stops: PatternStops) -> bool {
        self.explicit_constructor
            || (self.bare_identifier_head
                && stops & PATTERN_ARM_APPLICATION_STOPS == PATTERN_ARM_APPLICATION_STOPS)
    }

    fn new(native: PatternCompletion) -> Self {
        Self {
            native,
            unresolved_path_member: false,
            identifier_receiver: false,
            explicit_constructor: false,
            bare_identifier_head: false,
            signature_type_found: false,
        }
    }

    fn reported(self) -> PatternCompletion {
        if self.unresolved_path_member {
            PatternCompletion::Incomplete
        } else {
            self.native
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn pattern_from_item_with_completion_normalized(
    i: SyntaxIn,
    item: Item,
    minimum: PatternPrecedence,
    baseline: usize,
    stops: PatternStops,
    line_handoff: StatementLineHandoff,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> (NormalizedExit, PatternCompletion) {
    let mut completion = PatternCompletion::Incomplete;
    let exit = pattern_from_item_recording_normalized(
        i,
        item,
        minimum,
        baseline,
        stops,
        line_handoff,
        &mut completion,
        item_origin,
        line_entry,
        fence,
        ambient,
    );
    (exit, completion)
}

#[allow(clippy::too_many_arguments)]
fn pattern_from_item_recording_normalized(
    i: SyntaxIn,
    item: Item,
    minimum: PatternPrecedence,
    baseline: usize,
    stops: PatternStops,
    line_handoff: StatementLineHandoff,
    completion: &mut PatternCompletion,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    let mut state = PatternState::new(*completion);
    let exit = pattern_from_item_recording_with_policy_normalized(
        i,
        item,
        minimum,
        baseline,
        stops,
        line_handoff,
        PatternMandatorySlotPolicy::default(),
        PatternCallerCloses::NONE,
        &mut state,
        item_origin,
        line_entry,
        fence,
        ambient,
    );
    *completion = state.reported();
    exit
}

#[allow(clippy::too_many_arguments)]
fn pattern_from_item_recording_with_policy_normalized(
    mut i: SyntaxIn,
    item: Item,
    minimum: PatternPrecedence,
    baseline: usize,
    stops: PatternStops,
    line_handoff: StatementLineHandoff,
    policy: PatternMandatorySlotPolicy,
    caller_closes: PatternCallerCloses,
    completion: &mut PatternState,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    let baseline = delimited_baseline(baseline, item.leading_view());
    i.state.start_node(SyntaxKind::Pattern.into());
    let exit = pattern_from_item_core_normalized(
        i.rb(),
        item,
        minimum,
        baseline,
        stops,
        line_handoff,
        policy,
        caller_closes,
        completion,
        item_origin,
        line_entry,
        fence,
        ambient,
    );
    i.state.finish_node();
    exit
}

#[allow(clippy::too_many_arguments)]
fn pattern_from_item_core_normalized(
    mut i: SyntaxIn,
    item: Item,
    minimum: PatternPrecedence,
    baseline: usize,
    stops: PatternStops,
    line_handoff: StatementLineHandoff,
    policy: PatternMandatorySlotPolicy,
    caller_closes: PatternCallerCloses,
    completion: &mut PatternState,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    if item.payload_view().is_boundary()
        || is_mandatory_slot_fresh_primary_stop(&item, policy.fresh_primary_recovery_stops)
    {
        completion.native = PatternCompletion::Incomplete;
        emit_initial_pattern_missing(&mut i, &item, item_origin);
        return complete(handoff(item), line_entry);
    }
    if is_pattern_nud(&item, stops) {
        completion.native = PatternCompletion::Complete;
        pattern_from_primary_with_recovered_tail_stops_normalized(
            i,
            item,
            minimum,
            baseline,
            stops,
            line_handoff,
            policy.recovered_primary_tail_stops,
            caller_closes,
            completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        )
    } else {
        recover_pattern_primary_normalized(
            i,
            item,
            minimum,
            baseline,
            stops,
            line_handoff,
            policy,
            caller_closes,
            completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        )
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn pattern_from_entry_item_normalized(
    i: SyntaxIn,
    item: Item,
    baseline: usize,
    stops: PatternStops,
    line_handoff: StatementLineHandoff,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    let mut completion = PatternState::new(PatternCompletion::Incomplete);
    pattern_from_item_recording_with_policy_normalized(
        i,
        item,
        PatternPrecedence::Lowest,
        baseline,
        stops,
        line_handoff,
        PatternMandatorySlotPolicy::default(),
        PatternCallerCloses::NONE,
        &mut completion,
        item_origin,
        line_entry,
        fence,
        ambient,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn pattern_from_entry_item_with_completion_normalized(
    i: SyntaxIn,
    item: Item,
    baseline: usize,
    stops: PatternStops,
    line_handoff: StatementLineHandoff,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> (NormalizedExit, PatternCompletion) {
    let stops = stops
        | PATTERN_STOP_RPAREN
        | PATTERN_STOP_RBRACKET
        | PATTERN_STOP_RBRACE
        | PATTERN_STOP_COMMA
        | PATTERN_STOP_SEMICOLON;
    let mut completion = PatternState::new(PatternCompletion::Incomplete);
    let exit = pattern_from_item_recording_with_policy_normalized(
        i,
        item,
        PatternPrecedence::Lowest,
        baseline,
        stops,
        line_handoff,
        PatternMandatorySlotPolicy::default(),
        PatternCallerCloses::NONE,
        &mut completion,
        item_origin,
        line_entry,
        fence,
        ambient,
    );
    (exit, completion.reported())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn required_pattern_from_entry_item_with_policy_normalized(
    i: SyntaxIn,
    item: Item,
    baseline: usize,
    stops: PatternStops,
    line_handoff: StatementLineHandoff,
    policy: PatternMandatorySlotPolicy,
    caller_closes: PatternCallerCloses,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> (NormalizedExit, PatternCompletion) {
    let stops = stops | caller_closes.pattern_stops();
    let mut completion = PatternState::new(PatternCompletion::Incomplete);
    let exit = pattern_from_item_recording_with_policy_normalized(
        i,
        item,
        PatternPrecedence::Lowest,
        baseline,
        stops,
        line_handoff,
        policy,
        caller_closes,
        &mut completion,
        item_origin,
        line_entry,
        fence,
        ambient,
    );
    (exit, completion.reported())
}

#[allow(clippy::too_many_arguments)]
fn recover_pattern_primary_normalized(
    mut i: SyntaxIn,
    mut item: Item,
    minimum: PatternPrecedence,
    baseline: usize,
    stops: PatternStops,
    line_handoff: StatementLineHandoff,
    policy: PatternMandatorySlotPolicy,
    caller_closes: PatternCallerCloses,
    completion: &mut PatternState,
    mut item_origin: usize,
    mut line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    completion.native = PatternCompletion::Incomplete;
    let boundary = |item: &Item| {
        item.payload_view().is_boundary()
            || is_mandatory_slot_fresh_primary_stop(item, policy.fresh_primary_recovery_stops)
            || is_pattern_primary_boundary(item, baseline, stops)
    };
    if boundary(&item) {
        emit_initial_pattern_missing(&mut i, &item, item_origin);
        return complete(handoff(item), line_entry);
    }
    if is_current_pattern_tail(&item, stops) {
        emit_initial_pattern_missing(&mut i, &item, item_origin);
        return pattern_tail_normalized(
            i,
            item,
            minimum,
            baseline,
            stops | PATTERN_STOP_RECOVERED_PRIMARY,
            line_handoff,
            caller_closes,
            completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        );
    }

    (item, item_origin, line_entry) = emit_recovery_error_run(i.rb(), |run| {
        loop {
            run.emit_item_as(item, item_origin);
            (item, item_origin, line_entry) = run.lexical(|lex| {
                scan_pattern_item_lexical(
                    lex,
                    item_origin,
                    line_entry,
                    fence,
                    stops,
                    PatternScan::Nud,
                )
            });
            if boundary(&item)
                || is_current_pattern_tail(&item, stops)
                || is_pattern_nud(&item, stops)
            {
                return (item, item_origin, line_entry);
            }
        }
    });
    if boundary(&item) {
        return complete(handoff(item), line_entry);
    }
    if is_current_pattern_tail(&item, stops) {
        return pattern_tail_normalized(
            i,
            item,
            minimum,
            baseline,
            stops | PATTERN_STOP_RECOVERED_PRIMARY,
            line_handoff,
            caller_closes,
            completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        );
    }
    debug_assert!(is_pattern_nud(&item, stops));
    item.emit_all_remaining_leading(&mut *i.state);
    completion.native = PatternCompletion::Complete;
    pattern_from_primary_with_recovered_tail_stops_normalized(
        i,
        item,
        minimum,
        baseline,
        stops | PATTERN_STOP_RECOVERED_PRIMARY,
        line_handoff,
        policy.recovered_primary_tail_stops,
        caller_closes,
        completion,
        item_origin,
        line_entry,
        fence,
        ambient,
    )
}

#[allow(clippy::too_many_arguments)]
fn pattern_from_primary_with_recovered_tail_stops_normalized(
    mut i: SyntaxIn,
    item: Item,
    minimum: PatternPrecedence,
    baseline: usize,
    stops: PatternStops,
    line_handoff: StatementLineHandoff,
    recovered_primary_tail_stops: PatternStops,
    caller_closes: PatternCallerCloses,
    completion: &mut PatternState,
    mut item_origin: usize,
    mut line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    let nesting = crate::nesting::Guard::enter();
    if nesting.exhausted() && crate::nesting::may_descend(&item) {
        return i.recover_nesting(item, item_origin, line_entry, fence);
    }

    completion.identifier_receiver = false;
    completion.bare_identifier_head = false;
    if token_kind(&item) == Some(TokenKind::Identifier)
        && item.payload_view().spelling() == Some("rule")
    {
        let (successor, origin, line) =
            pattern_item_normalized(i.rb(), item_origin, line_entry, fence, stops);
        if successor.payload_view().token_kind() == Some(TokenKind::LBrace) {
            let entry = suffix_marker(i.rb());
            let exit = crate::rule::rule_expression_normalized(
                i.rb(),
                item,
                successor,
                origin,
                line,
                fence,
                ambient,
            );
            let origin = advanced_origin(origin, entry, i.rb());
            return match exit {
                crate::rule::RuleExpressionExit::Complete(line) => scan_pattern_tail_normalized(
                    i,
                    minimum,
                    baseline,
                    stops,
                    line_handoff,
                    caller_closes,
                    completion,
                    origin,
                    line,
                    fence,
                    ambient,
                ),
                crate::rule::RuleExpressionExit::Boundary(item, line) => {
                    completion.native = PatternCompletion::Incomplete;
                    complete(handoff(item), line)
                }
            };
        }
        i.state.start_node(SyntaxKind::IdentifierPattern.into());
        emit_token_item(&mut i, item);
        i.state.finish_node();
        completion.identifier_receiver = true;
        completion.bare_identifier_head = true;
        return pattern_tail_normalized(
            i,
            successor,
            minimum,
            baseline,
            stops,
            line_handoff,
            caller_closes,
            completion,
            origin,
            line,
            fence,
            ambient,
        );
    }
    if is_pattern_rule_literal_opener(&item) {
        let entry = suffix_marker(i.rb());
        let exit = rule_literal_normalized(i.rb(), item, item_origin, line_entry, fence, ambient);
        item_origin = advanced_origin(item_origin, entry, i.rb());
        return match exit {
            NormalizedRuleLiteralExit::Complete(line_entry) => scan_pattern_tail_normalized(
                i,
                minimum,
                baseline,
                stops,
                line_handoff,
                caller_closes,
                completion,
                item_origin,
                line_entry,
                fence,
                ambient,
            ),
            NormalizedRuleLiteralExit::Boundary(item, line_entry) => {
                completion.native = PatternCompletion::Incomplete;
                complete(handoff(item), line_entry)
            }
        };
    }
    if let Some(mode) = string_mode_from_opener(&item) {
        let entry = suffix_marker(i.rb());
        let exit = string_literal_with_virtual_statements_normalized(
            i.rb(),
            item,
            mode,
            item_origin,
            fence,
            ambient,
        );
        item_origin = advanced_origin(item_origin, entry, i.rb());
        return match exit {
            NormalizedStringLiteralExit::Complete(line_entry) => scan_pattern_tail_normalized(
                i,
                minimum,
                baseline,
                stops,
                line_handoff,
                caller_closes,
                completion,
                item_origin,
                line_entry,
                fence,
                ambient,
            ),
            NormalizedStringLiteralExit::Boundary(item, line_entry) => {
                completion.native = PatternCompletion::Incomplete;
                complete(handoff(item), line_entry)
            }
        };
    }
    match token_kind(&item) {
        Some(TokenKind::Identifier | TokenKind::SigilIdentifier) => {
            let identifier_receiver = token_kind(&item) == Some(TokenKind::Identifier);
            i.state.start_node(SyntaxKind::IdentifierPattern.into());
            emit_token_item(&mut i, item);
            i.state.finish_node();
            completion.identifier_receiver = identifier_receiver;
            completion.bare_identifier_head = identifier_receiver;
            scan_pattern_tail_normalized(
                i,
                minimum,
                baseline,
                stops,
                line_handoff,
                caller_closes,
                completion,
                item_origin,
                line_entry,
                fence,
                ambient,
            )
        }
        Some(TokenKind::Integer) => {
            completion.identifier_receiver = false;
            completion.bare_identifier_head = false;
            let (next, next_origin, next_line_entry) =
                pattern_item_normalized(i.rb(), item_origin, line_entry, fence, stops);
            let is_range = !next.payload_view().is_boundary()
                && token_kind(&next) == Some(TokenKind::DotDot)
                && !implicit_delimited_newline(baseline, next.leading_view());
            if is_range {
                i.state.start_node(SyntaxKind::RangePattern.into());
            }
            i.state.start_node(SyntaxKind::IntegerPattern.into());
            emit_token_item(&mut i, item);
            i.state.finish_node();
            let (item, item_origin, line_entry) = if is_range {
                let next =
                    range_pattern_suffix(i.rb(), next, next_origin, next_line_entry, fence, stops);
                i.state.finish_node();
                next
            } else {
                (next, next_origin, next_line_entry)
            };
            pattern_tail_normalized(
                i,
                item,
                minimum,
                baseline,
                stops,
                line_handoff,
                caller_closes,
                completion,
                item_origin,
                line_entry,
                fence,
                ambient,
            )
        }
        Some(TokenKind::PatternRangeStart) => {
            completion.identifier_receiver = false;
            completion.bare_identifier_head = false;
            i.state.start_node(SyntaxKind::RangePattern.into());
            let (item, item_origin, line_entry) =
                range_pattern_suffix(i.rb(), item, item_origin, line_entry, fence, stops);
            i.state.finish_node();
            pattern_tail_normalized(
                i,
                item,
                minimum,
                baseline,
                stops,
                line_handoff,
                caller_closes,
                completion,
                item_origin,
                line_entry,
                fence,
                ambient,
            )
        }
        Some(
            TokenKind::Colon | TokenKind::PatternSymbolColon | TokenKind::ExpressionSymbolColon,
        ) => {
            completion.identifier_receiver = false;
            completion.bare_identifier_head = false;
            i.state.start_node(SyntaxKind::SymbolPattern.into());
            emit_token_item(&mut i, item);
            let entry = suffix_marker(i.rb());
            let mut tail_stops = stops;
            if let Some(name) = i.token(scan_identifier) {
                completion.explicit_constructor = true;
                emit_token_item(
                    &mut i,
                    Item::plain(LeadingTrivia::default(), Payload::Token(name)),
                );
                item_origin = advanced_origin(item_origin, entry, i.rb());
                line_entry = LineEntry::InLine;
            } else {
                emit_pattern_missing_at(&mut i, item_origin);
                completion.native = PatternCompletion::Incomplete;
                tail_stops |= PATTERN_STOP_RECOVERED_PRIMARY;
            }
            i.state.finish_node();
            scan_pattern_tail_normalized(
                i,
                minimum,
                baseline,
                tail_stops,
                line_handoff,
                caller_closes,
                completion,
                item_origin,
                line_entry,
                fence,
                ambient,
            )
        }
        Some(TokenKind::LParen) => parenthesized_pattern(
            i,
            item,
            minimum,
            baseline,
            stops,
            line_handoff,
            recovered_primary_tail_stops,
            caller_closes,
            completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        ),
        Some(TokenKind::LBracket) => list_pattern(
            i,
            item,
            minimum,
            baseline,
            stops,
            line_handoff,
            caller_closes,
            completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        ),
        Some(TokenKind::LBrace) => record_pattern(
            i,
            item,
            minimum,
            baseline,
            stops,
            line_handoff,
            caller_closes,
            completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        ),
        _ => unreachable!("the Pattern NUD judge accepted only Pattern primaries"),
    }
}

fn range_pattern_suffix(
    mut i: SyntaxIn,
    marker: Item,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    stops: PatternStops,
) -> (Item, usize, LineEntry) {
    emit_token_item(&mut i, marker);
    let (mut item, item_origin, line_entry) =
        pattern_item_normalized(i.rb(), item_origin, line_entry, fence, stops);
    if token_kind(&item) != Some(TokenKind::Integer) || item.leading_view().has_ordinary_newline() {
        return (item, item_origin, line_entry);
    }
    item.emit_all_remaining_leading(&mut *i.state);
    i.state.start_node(SyntaxKind::IntegerPattern.into());
    emit_token_item(&mut i, item);
    i.state.finish_node();
    pattern_item_normalized(i, item_origin, line_entry, fence, stops)
}

fn pattern_item_normalized(
    i: SyntaxIn,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    stops: PatternStops,
) -> (Item, usize, LineEntry) {
    pattern_tail_item_normalized(i, item_origin, line_entry, fence, stops, false)
}

fn pattern_tail_item_normalized(
    mut i: SyntaxIn,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    stops: PatternStops,
    constructor_payload: bool,
) -> (Item, usize, LineEntry) {
    i.token(|lex| {
        Some(scan_pattern_item_lexical(
            lex,
            item_origin,
            line_entry,
            fence,
            stops,
            if constructor_payload {
                PatternScan::ConstructorTail
            } else {
                PatternScan::Tail
            },
        ))
    })
    .expect("Pattern payload scanning is total")
}

fn pattern_nud_item_normalized(
    mut i: SyntaxIn,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    stops: PatternStops,
) -> (Item, usize, LineEntry) {
    i.token(|lex| {
        Some(scan_pattern_item_lexical(
            lex,
            item_origin,
            line_entry,
            fence,
            stops,
            PatternScan::Nud,
        ))
    })
    .expect("Pattern NUD payload scanning is total")
}

#[derive(Clone, Copy)]
enum PatternScan {
    Nud,
    Tail,
    ConstructorTail,
}

/// One total lexical operation shared by ordinary and sealed Error-run paths.
fn scan_pattern_item_lexical(
    i: LexIn,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    stops: PatternStops,
    mode: PatternScan,
) -> (Item, usize, LineEntry) {
    let (current, consumed) = i.with_str(|lex| {
        current_item_with_leading(
            lex,
            item_origin,
            line_entry,
            fence,
            |mut lex, leading, origin, fence, _| match mode {
                PatternScan::Nud => scan_pattern_nud_payload(
                    lex,
                    leading.has_ordinary_trivia(),
                    origin,
                    fence,
                    stops,
                ),
                PatternScan::Tail | PatternScan::ConstructorTail => {
                    if matches!(mode, PatternScan::ConstructorTail)
                        && leading.has_ordinary_trivia()
                        && !leading.has_ordinary_newline()
                        && let Some(opener) = scan_short_rule_literal_payload(lex.rb())
                    {
                        return Some(opener);
                    }
                    scan_pattern_quote_literal_payload(lex.rb()).or_else(|| {
                        scan_pattern_payload(
                            lex,
                            leading.has_ordinary_trivia(),
                            origin,
                            fence,
                            stops,
                        )
                    })
                }
            },
        )
        .expect("Pattern payload scanning is total")
    });
    (
        current.item,
        item_origin
            .checked_add(consumed.len())
            .expect("Pattern successor coordinate fits usize"),
        current.next_line_entry,
    )
}

#[allow(clippy::too_many_arguments)]
fn scan_pattern_tail_normalized(
    mut i: SyntaxIn,
    minimum: PatternPrecedence,
    baseline: usize,
    stops: PatternStops,
    line_handoff: StatementLineHandoff,
    caller_closes: PatternCallerCloses,
    completion: &mut PatternState,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    let (item, item_origin, line_entry) = pattern_tail_item_normalized(
        i.rb(),
        item_origin,
        line_entry,
        fence,
        stops,
        completion.accepts_payload(stops),
    );
    pattern_tail_normalized(
        i,
        item,
        minimum,
        baseline,
        stops,
        line_handoff,
        caller_closes,
        completion,
        item_origin,
        line_entry,
        fence,
        ambient,
    )
}

#[allow(clippy::too_many_arguments)]
fn pattern_tail_normalized(
    mut i: SyntaxIn,
    mut item: Item,
    minimum: PatternPrecedence,
    baseline: usize,
    stops: PatternStops,
    line_handoff: StatementLineHandoff,
    caller_closes: PatternCallerCloses,
    completion: &mut PatternState,
    mut item_origin: usize,
    mut line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    if item.payload_view().is_boundary() {
        return complete(handoff(item), line_entry);
    }
    if is_pattern_tail_boundary(i.rb(), &item, stops) {
        return complete(handoff(item), line_entry);
    }
    if implicit_delimited_newline(baseline, item.leading_view()) {
        return complete(handoff(item), line_entry);
    }
    let nesting = crate::nesting::Guard::enter();
    if nesting.exhausted() && crate::nesting::may_descend(&item) {
        return i.recover_nesting(item, item_origin, line_entry, fence);
    }
    if token_kind(&item) == Some(TokenKind::PathSeparator) {
        item.emit_all_remaining_leading(&mut *i.state);
        i.state.start_node(SyntaxKind::PatternPathTail.into());
        emit_token_item(&mut i, item);
        (item, item_origin, line_entry) =
            pattern_item_normalized(i.rb(), item_origin, line_entry, fence, stops);
        let mut member_completion = PatternState::new(PatternCompletion::Incomplete);
        if !pattern_path_member_frontier(&item, baseline, stops, caller_closes)
            && !is_pattern_tail_boundary(i.rb(), &item, stops)
            && token_kind(&item) == Some(TokenKind::Identifier)
        {
            emit_token_item(&mut i, item);
            member_completion.native = PatternCompletion::Complete;
            (item, item_origin, line_entry) =
                pattern_tail_item_normalized(i.rb(), item_origin, line_entry, fence, stops, true);
        } else {
            (item, item_origin, line_entry) = recover_pattern_path_member_normalized(
                i.rb(),
                item,
                baseline,
                stops,
                caller_closes,
                &mut member_completion,
                item_origin,
                line_entry,
                fence,
            );
        }
        completion.unresolved_path_member |=
            member_completion.native == PatternCompletion::Incomplete;
        completion.native = member_completion.native;
        completion.identifier_receiver = member_completion.native == PatternCompletion::Complete;
        completion.explicit_constructor = member_completion.native == PatternCompletion::Complete;
        completion.bare_identifier_head = false;
        i.state.finish_node();
        return pattern_tail_normalized(
            i,
            item,
            minimum,
            baseline,
            stops,
            line_handoff,
            caller_closes,
            completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        );
    }
    if token_kind(&item) == Some(TokenKind::Dot)
        && !item.leading_view().has_ordinary_trivia()
        && completion.identifier_receiver
    {
        completion.explicit_constructor = false;
        completion.bare_identifier_head = false;
        item.emit_all_remaining_leading(&mut *i.state);
        i.state.start_node(SyntaxKind::PatternFieldTail.into());
        emit_token_item(&mut i, item);
        (item, item_origin, line_entry) =
            pattern_item_normalized(i.rb(), item_origin, line_entry, fence, stops);
        let valid_member = !item.payload_view().is_boundary()
            && !is_pattern_tail_boundary(i.rb(), &item, stops)
            && !token_kind(&item).is_some_and(|kind| caller_closes.contains(kind))
            && token_kind(&item) == Some(TokenKind::Identifier)
            && !item.leading_view().has_ordinary_trivia();
        if valid_member {
            emit_token_item(&mut i, item);
            completion.native = PatternCompletion::Complete;
            completion.identifier_receiver = true;
            completion.explicit_constructor = false;
            (item, item_origin, line_entry) =
                pattern_item_normalized(i.rb(), item_origin, line_entry, fence, stops);
        } else {
            emit_pattern_missing(&mut i, &item, item_origin);
            completion.native = PatternCompletion::Incomplete;
            completion.identifier_receiver = false;
        }
        i.state.finish_node();
        return pattern_tail_normalized(
            i,
            item,
            minimum,
            baseline,
            stops,
            line_handoff,
            caller_closes,
            completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        );
    }
    if token_kind(&item) == Some(TokenKind::LParen) && !item.leading_view().has_ordinary_trivia() {
        completion.identifier_receiver = false;
        completion.explicit_constructor = false;
        completion.bare_identifier_head = false;
        let mut call_completion = PatternState::new(PatternCompletion::Complete);
        let exit = delimited::call_pattern(
            i,
            item,
            minimum,
            baseline,
            stops,
            line_handoff,
            caller_closes,
            &mut call_completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        );
        completion.native = call_completion.native;
        completion.unresolved_path_member |= call_completion.unresolved_path_member;
        return exit;
    }
    if is_pattern_alias(&item) && minimum <= PatternPrecedence::Alias {
        completion.identifier_receiver = false;
        completion.explicit_constructor = false;
        completion.bare_identifier_head = false;
        completion.native = PatternCompletion::Incomplete;
        item.emit_all_remaining_leading(&mut *i.state);
        i.state.start_node(SyntaxKind::PatternAliasTail.into());
        emit_pattern_alias_keyword(&mut i, item);
        (item, item_origin, line_entry) =
            pattern_item_normalized(i.rb(), item_origin, line_entry, fence, stops);
        if !item.payload_view().is_boundary()
            && token_kind(&item) == Some(TokenKind::Identifier)
            && !is_pattern_word_stop(&item, stops)
        {
            emit_token_item(&mut i, item);
            completion.native = PatternCompletion::Complete;
            (item, item_origin, line_entry) =
                pattern_item_normalized(i.rb(), item_origin, line_entry, fence, stops);
        } else {
            (item, item_origin, line_entry) = recover_pattern_alias_binding_normalized(
                i.rb(),
                item,
                baseline,
                stops,
                completion,
                item_origin,
                line_entry,
                fence,
            );
        }
        i.state.finish_node();
        return pattern_tail_normalized(
            i,
            item,
            minimum,
            baseline,
            stops,
            line_handoff,
            caller_closes,
            completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        );
    }
    if token_kind(&item) == Some(TokenKind::Pipe) && minimum <= PatternPrecedence::Alternation {
        completion.identifier_receiver = false;
        completion.bare_identifier_head = false;
        item.emit_all_remaining_leading(&mut *i.state);
        i.state
            .start_node(SyntaxKind::PatternAlternationTail.into());
        emit_token_item(&mut i, item);
        completion.native = PatternCompletion::Incomplete;
        let (mut rhs, rhs_origin, rhs_line_entry) =
            pattern_nud_item_normalized(i.rb(), item_origin, line_entry, fence, stops);
        let rhs_baseline = delimited_baseline(baseline, rhs.leading_view());
        if !rhs.payload_view().is_boundary()
            && !token_kind(&rhs).is_some_and(|kind| caller_closes.contains(kind))
        {
            rhs.emit_all_remaining_leading(&mut *i.state);
        }
        let entry = suffix_marker(i.rb());
        let exit = pattern_from_item_recording_with_policy_normalized(
            i.rb(),
            rhs,
            PatternPrecedence::Alternation,
            rhs_baseline,
            stops,
            line_handoff,
            PatternMandatorySlotPolicy::default(),
            caller_closes,
            completion,
            rhs_origin,
            rhs_line_entry,
            fence,
            ambient,
        );
        item_origin = advanced_origin(rhs_origin, entry, i.rb());
        i.state.finish_node();
        return continue_pattern_tail_normalized(
            i,
            exit,
            minimum,
            baseline,
            stops,
            line_handoff,
            caller_closes,
            completion,
            item_origin,
            fence,
            ambient,
        );
    }
    let constructor_payload = completion.accepts_payload(stops);
    if matches!(
        token_kind(&item),
        Some(TokenKind::Colon | TokenKind::PatternSymbolColon)
    ) && !(token_kind(&item) == Some(TokenKind::PatternSymbolColon)
        && constructor_payload
        && !item.leading_view().has_ordinary_newline())
        && stops & PATTERN_STOP_COLON == 0
        && minimum <= PatternPrecedence::TypeAnnotation
    {
        completion.identifier_receiver = false;
        completion.explicit_constructor = false;
        completion.bare_identifier_head = false;
        item.emit_all_remaining_leading(&mut *i.state);
        i.state.start_node(SyntaxKind::PatternTypeAnnotation.into());
        emit_token_item(&mut i, item);
        completion.native = PatternCompletion::Incomplete;
        let exit = pattern_type_annotation_rhs_normalized(
            i.rb(),
            baseline,
            stops,
            caller_closes,
            completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        );
        i.state.finish_node();
        return exit;
    }
    if minimum < PatternPrecedence::MlApplication
        && item.leading_view().has_ordinary_trivia()
        && ((stops & (PATTERN_STOP_ITEM | PATTERN_STOP_RECOVERED_PRIMARY) == 0
            && item.leading_view().gml_continues_deeper_than(baseline))
            || (constructor_payload && !item.leading_view().has_ordinary_newline()))
        && !is_current_pattern_tail(&item, stops)
        && !is_contextual_word(i.rb(), &item, "in")
        && is_pattern_nud(&item, stops)
    {
        let outer_constructor = completion.explicit_constructor;
        let outer_bare_identifier = completion.bare_identifier_head;
        completion.identifier_receiver = false;
        completion.explicit_constructor = false;
        completion.bare_identifier_head = false;
        item.emit_all_remaining_leading(&mut *i.state);
        i.state
            .start_node(SyntaxKind::PatternMlApplicationTail.into());
        completion.native = PatternCompletion::Incomplete;
        let entry = suffix_marker(i.rb());
        let exit = pattern_from_item_recording_with_policy_normalized(
            i.rb(),
            item,
            PatternPrecedence::MlApplication,
            baseline,
            stops,
            line_handoff,
            PatternMandatorySlotPolicy::default(),
            caller_closes,
            completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        );
        // The payload's head cannot replace the outer constructor's permission.
        completion.explicit_constructor =
            outer_constructor && completion.reported() == PatternCompletion::Complete;
        completion.bare_identifier_head =
            outer_bare_identifier && completion.reported() == PatternCompletion::Complete;
        completion.identifier_receiver = false;
        item_origin = advanced_origin(item_origin, entry, i.rb());
        i.state.finish_node();
        return continue_pattern_tail_normalized(
            i,
            exit,
            minimum,
            baseline,
            stops,
            line_handoff,
            caller_closes,
            completion,
            item_origin,
            fence,
            ambient,
        );
    }
    complete(handoff(item), line_entry)
}

// A member retry preserves complete pending Items at every protected frontier.
fn pattern_path_member_frontier(
    item: &Item,
    baseline: usize,
    stops: PatternStops,
    caller_closes: PatternCallerCloses,
) -> bool {
    item.payload_view().is_boundary()
        || is_pattern_primary_boundary(item, baseline, stops)
        || token_kind(item).is_some_and(|kind| caller_closes.contains(kind))
        || (token_kind(item) != Some(TokenKind::Identifier) && is_current_pattern_tail(item, stops))
        || token_kind(item) == Some(TokenKind::PathSeparator)
        || (token_kind(item) == Some(TokenKind::LParen)
            && !item.leading_view().has_ordinary_trivia())
}

#[allow(clippy::too_many_arguments)]
fn recover_pattern_path_member_normalized(
    mut i: SyntaxIn,
    mut item: Item,
    baseline: usize,
    stops: PatternStops,
    caller_closes: PatternCallerCloses,
    completion: &mut PatternState,
    mut item_origin: usize,
    mut line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
) -> (Item, usize, LineEntry) {
    let frontier = |item: &Item| pattern_path_member_frontier(item, baseline, stops, caller_closes);
    if frontier(&item) || is_pattern_tail_boundary(i.rb(), &item, stops) {
        emit_pattern_missing(&mut i, &item, item_origin);
        return (item, item_origin, line_entry);
    }
    item.emit_all_remaining_leading(&mut *i.state);
    (item, item_origin, line_entry) = emit_recovery_error_run(i.rb(), |run| {
        loop {
            run.emit_item_as(item, item_origin);
            (item, item_origin, line_entry) = run.lexical(|lex| {
                scan_pattern_item_lexical(
                    lex,
                    item_origin,
                    line_entry,
                    fence,
                    stops,
                    PatternScan::Tail,
                )
            });
            // Contextual guards are identifiers: stop here, then consult the
            // native contextual boundary before admitting the retry below.
            if frontier(&item) || token_kind(&item) == Some(TokenKind::Identifier) {
                return (item, item_origin, line_entry);
            }
        }
    });
    if frontier(&item)
        || is_pattern_tail_boundary(i.rb(), &item, stops)
        || token_kind(&item) != Some(TokenKind::Identifier)
    {
        return (item, item_origin, line_entry);
    }
    item.emit_all_remaining_leading(&mut *i.state);
    emit_token_item(&mut i, item);
    completion.native = PatternCompletion::Complete;
    pattern_item_normalized(i, item_origin, line_entry, fence, stops)
}

#[allow(clippy::too_many_arguments)]
fn recover_pattern_alias_binding_normalized(
    mut i: SyntaxIn,
    mut item: Item,
    baseline: usize,
    stops: PatternStops,
    completion: &mut PatternState,
    mut item_origin: usize,
    mut line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
) -> (Item, usize, LineEntry) {
    let boundary = |item: &Item| {
        item.payload_view().is_boundary() || is_pattern_primary_boundary(item, baseline, stops)
    };
    if boundary(&item) || is_current_pattern_tail(&item, stops) {
        emit_pattern_missing(&mut i, &item, item_origin);
        return (item, item_origin, line_entry);
    }

    item.emit_all_remaining_leading(&mut *i.state);
    (item, item_origin, line_entry) = emit_recovery_error_run(i.rb(), |run| {
        loop {
            run.emit_item_as(item, item_origin);
            (item, item_origin, line_entry) = run.lexical(|lex| {
                scan_pattern_item_lexical(
                    lex,
                    item_origin,
                    line_entry,
                    fence,
                    stops,
                    PatternScan::Tail,
                )
            });
            if boundary(&item)
                || token_kind(&item) == Some(TokenKind::Identifier)
                || is_current_pattern_tail(&item, stops)
            {
                return (item, item_origin, line_entry);
            }
        }
    });
    if boundary(&item) || token_kind(&item) != Some(TokenKind::Identifier) {
        return (item, item_origin, line_entry);
    }
    item.emit_all_remaining_leading(&mut *i.state);
    emit_token_item(&mut i, item);
    completion.native = PatternCompletion::Complete;
    pattern_item_normalized(i, item_origin, line_entry, fence, stops)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn binding_target_from_entry_item_normalized(
    i: SyntaxIn,
    item: Item,
    baseline: usize,
    stops: PatternStops,
    line_handoff: StatementLineHandoff,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> (NormalizedExit, bool) {
    let mut completion = PatternState::new(PatternCompletion::Incomplete);
    let exit = pattern_from_item_recording_with_policy_normalized(
        i,
        item,
        PatternPrecedence::Lowest,
        baseline,
        stops,
        line_handoff,
        PatternMandatorySlotPolicy::default(),
        PatternCallerCloses::NONE,
        &mut completion,
        item_origin,
        line_entry,
        fence,
        ambient,
    );
    (exit, completion.signature_type_found)
}

fn emit_initial_pattern_missing(i: &mut SyntaxIn, item: &Item, item_origin: usize) {
    let at = item.payload_view().pending_boundary().map_or_else(
        || item.extent(item_origin).recovery_range().start,
        |boundary| boundary.coordinate(),
    );
    emit_recovery_missing(i.rb(), LeadingTrivia::default(), at);
}

fn emit_pattern_missing(i: &mut SyntaxIn, item: &Item, item_origin: usize) {
    let at = item.payload_view().pending_boundary().map_or_else(
        || item.extent(item_origin).recovery_range().start,
        |boundary| boundary.coordinate(),
    );
    emit_pattern_missing_at(i, at);
}

fn emit_pattern_missing_at(i: &mut SyntaxIn, at: usize) {
    emit_recovery_missing(i.rb(), LeadingTrivia::default(), at);
}

#[allow(clippy::too_many_arguments)]
fn continue_pattern_tail_normalized(
    i: SyntaxIn,
    exit: NormalizedExit,
    minimum: PatternPrecedence,
    baseline: usize,
    stops: PatternStops,
    line_handoff: StatementLineHandoff,
    caller_closes: PatternCallerCloses,
    completion: &mut PatternState,
    item_origin: usize,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    match exit {
        NormalizedExit::Complete(Ok(()), line_entry) => scan_pattern_tail_normalized(
            i,
            minimum,
            baseline,
            stops,
            line_handoff,
            caller_closes,
            completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        ),
        NormalizedExit::Complete(Err(Either::Left(item)), line_entry) => pattern_tail_normalized(
            i,
            item,
            minimum,
            baseline,
            stops,
            line_handoff,
            caller_closes,
            completion,
            item_origin,
            line_entry,
            fence,
            ambient,
        ),
        NormalizedExit::Complete(Err(Either::Right(end)), line_entry) => {
            complete(Err(Either::Right(end)), line_entry)
        }
        deferred @ NormalizedExit::Deferred(_, _) => deferred,
    }
}

#[allow(clippy::too_many_arguments)]
fn pattern_type_annotation_rhs_normalized(
    mut i: SyntaxIn,
    baseline: usize,
    stops: PatternStops,
    caller_closes: PatternCallerCloses,
    completion: &mut PatternState,
    item_origin: usize,
    line_entry: LineEntry,
    fence: Option<&FenceBoundary>,
    ambient: AmbientClaimContext<'_>,
) -> NormalizedExit {
    let (mut primary, item_origin, line_entry) =
        type_nud_item_normalized_with_ambient(i.rb(), item_origin, line_entry, fence, ambient);
    if !primary.payload_view().is_boundary()
        && !implicit_delimited_newline(baseline, primary.leading_view())
        && !token_kind(&primary).is_some_and(|kind| caller_closes.contains(kind))
    {
        primary.emit_all_remaining_leading(&mut *i.state);
    }
    let mut caller_stops = caller_closes.type_stops();
    if stops & PATTERN_STOP_ARROW != 0 {
        caller_stops |= STOP_ARROW;
    }
    if stops & PATTERN_STOP_IN != 0 {
        caller_stops |= STOP_IN;
    }
    let mut outer_boundary = if stops & PATTERN_STOP_EQUALS != 0 {
        TypeOuterBoundary::EQUALS
    } else {
        TypeOuterBoundary::NONE
    };
    if stops & PATTERN_STOP_ARM_GUARD_IF != 0 {
        outer_boundary = outer_boundary.with(TypeOuterBoundary::ARM_GUARD_IF);
    }
    if stops & PATTERN_STOP_ARM_GUARD_WHERE != 0 {
        outer_boundary = outer_boundary.with(TypeOuterBoundary::ARM_GUARD_WHERE);
    }
    if stops & PATTERN_STOP_OPERATION_WHERE != 0 {
        outer_boundary = outer_boundary.with(TypeOuterBoundary::OPERATION_WHERE);
    }
    let (exit, primary_found) =
        required_type_expr_with_caller_stops_and_outer_boundary_normalized_with_ambient(
            i,
            primary,
            baseline,
            caller_stops,
            outer_boundary,
            item_origin,
            line_entry,
            fence,
            ambient,
        );
    if stops & PATTERN_STOP_IN == 0 || primary_found {
        completion.native = PatternCompletion::Complete;
    }
    completion.signature_type_found = primary_found;
    exit
}

fn is_pattern_primary(item: &Item) -> bool {
    matches!(
        token_kind(item),
        Some(
            TokenKind::Identifier
                | TokenKind::SigilIdentifier
                | TokenKind::Integer
                | TokenKind::PatternRangeStart
                | TokenKind::LParen
                | TokenKind::LBracket
                | TokenKind::LBrace
        )
    )
}

pub(super) fn is_pattern_nud(item: &Item, stops: PatternStops) -> bool {
    (!is_pattern_word_stop(item, stops)
        && is_pattern_primary(item)
        && !(stops & PATTERN_STOP_LBRACE != 0 && token_kind(item) == Some(TokenKind::LBrace)))
        || matches!(
            token_kind(item),
            Some(TokenKind::PatternSymbolColon | TokenKind::ExpressionSymbolColon)
        )
        || (token_kind(item) == Some(TokenKind::Colon)
            && stops & (PATTERN_STOP_COLON | PATTERN_STOP_PRIMARY_COLON) == 0)
        || is_pattern_rule_literal_opener(item)
        || string_mode_from_opener(item).is_some()
}

fn is_pattern_rule_literal_opener(item: &Item) -> bool {
    item.payload_view().spelling() == Some("~\"")
}

fn is_pattern_primary_boundary(item: &Item, baseline: usize, stops: PatternStops) -> bool {
    implicit_delimited_newline(baseline, item.leading_view())
        || item.payload_view().is_eof()
        || is_pattern_word_stop(item, stops)
        || token_kind(item).is_some_and(|kind| pattern_primary_stop_token(kind, stops))
}

fn is_pattern_tail_boundary(mut i: SyntaxIn, item: &Item, stops: PatternStops) -> bool {
    token_kind(item).is_some_and(|kind| pattern_tail_stop_token(kind, stops))
        || (stops & PATTERN_STOP_ARM_GUARD_IF != 0
            && crate::lexical::observation::is_contextual_word(i.rb(), item, "if"))
        || (stops & PATTERN_STOP_ARM_GUARD_WHERE != 0
            && crate::lexical::observation::is_contextual_word(i, item, "where"))
        || is_pattern_word_stop(item, stops)
}

fn is_pattern_word_stop(item: &Item, stops: PatternStops) -> bool {
    stops & PATTERN_STOP_IN != 0
        && item.payload_view().token_kind() == Some(TokenKind::Identifier)
        && item.payload_view().spelling() == Some("in")
}

fn pattern_primary_stop_token(kind: TokenKind, stops: PatternStops) -> bool {
    match kind {
        TokenKind::Colon => stops & (PATTERN_STOP_COLON | PATTERN_STOP_PRIMARY_COLON) != 0,
        TokenKind::Arrow => stops & PATTERN_STOP_ARROW != 0,
        TokenKind::Comma => stops & (PATTERN_STOP_COMMA | PATTERN_STOP_ARM_RECOVERY_SEPARATOR) != 0,
        TokenKind::Semicolon => stops & PATTERN_STOP_SEMICOLON != 0,
        TokenKind::RParen => stops & PATTERN_STOP_RPAREN != 0,
        TokenKind::RBracket => stops & PATTERN_STOP_RBRACKET != 0,
        TokenKind::RBrace => stops & PATTERN_STOP_RBRACE != 0,
        TokenKind::Equals => stops & PATTERN_STOP_EQUALS != 0,
        TokenKind::LBrace => stops & PATTERN_STOP_LBRACE != 0,
        _ => false,
    }
}

fn is_mandatory_slot_fresh_primary_stop(item: &Item, stops: PatternStops) -> bool {
    token_kind(item).is_some_and(|kind| pattern_primary_stop_token(kind, stops))
}

fn pattern_tail_stop_token(kind: TokenKind, stops: PatternStops) -> bool {
    match kind {
        TokenKind::Colon => stops & PATTERN_STOP_COLON != 0,
        TokenKind::Comma => stops & PATTERN_STOP_COMMA != 0,
        _ => pattern_primary_stop_token(kind, stops),
    }
}

fn is_current_pattern_tail(item: &Item, stops: PatternStops) -> bool {
    is_pattern_alias(item)
        || token_kind(item) == Some(TokenKind::Pipe)
        || (stops & PATTERN_STOP_COLON == 0 && token_kind(item) == Some(TokenKind::Colon))
}

fn is_pattern_alias(item: &Item) -> bool {
    item.payload_view().token_kind() == Some(TokenKind::Identifier)
        && item.payload_view().spelling() == Some("as")
}

fn emit_pattern_alias_keyword(i: &mut SyntaxIn, item: Item) {
    debug_assert_eq!(item.payload_view().spelling(), Some("as"));
    item.emit_payload(&mut *i.state, SyntaxKind::AsKw);
}

#[cfg(test)]
mod operation_tail_tests {
    use super::*;
    use crate::{SyntaxNode, cursor::Recover, operator_table::OperatorTable};
    use rowan::GreenNodeBuilder;

    fn run(
        source: &str,
        stops: PatternStops,
        caller_closes: PatternCallerCloses,
    ) -> (SyntaxNode, NormalizedExit, PatternCompletion) {
        let operators = OperatorTable::empty();
        let mut recover = Recover::new_for_test(&operators);
        let mut remainder = source;
        let mut builder = GreenNodeBuilder::new();
        builder.start_node(SyntaxKind::Root.into());
        let mut i = SyntaxIn::new(&mut remainder, &mut recover, &mut builder);
        let (item, origin, line) =
            pattern_nud_item_normalized(i.rb(), 0, LineEntry::InLine, None, stops);
        let result = required_pattern_from_entry_item_with_policy_normalized(
            i,
            item,
            0,
            stops,
            StatementLineHandoff::OrdinaryLayout,
            PatternMandatorySlotPolicy::default(),
            caller_closes,
            origin,
            line,
            None,
            Some(AmbientClaimView::root_statement(0)).into(),
        );
        builder.finish_node();
        (SyntaxNode::new_root(builder.finish()), result.0, result.1)
    }

    fn pending(exit: NormalizedExit) -> Item {
        match exit {
            NormalizedExit::Complete(Err(Either::Left(item)), _)
            | NormalizedExit::Deferred(item, _) => item,
            NormalizedExit::Complete(Err(Either::Right(end)), _) => end.item,
            NormalizedExit::Complete(Ok(()), _) => panic!("expected a complete pending Item"),
        }
    }

    fn missing_count(root: &SyntaxNode) -> usize {
        root.descendants()
            .filter(|node| node.kind() == SyntaxKind::Missing)
            .count()
    }

    fn field_tail_nodes(root: &SyntaxNode) -> Vec<SyntaxNode> {
        root.descendants()
            .filter(|node| node.kind() == SyntaxKind::PatternFieldTail)
            .collect()
    }

    #[test]
    fn adjacent_identifier_fields_form_ordered_pattern_field_tails() {
        for (source, field_count) in [("a.show", 1), ("a.show.note", 2)] {
            let (root, _, completion) =
                run(source, PATTERN_DEFAULT_STOPS, PatternCallerCloses::NONE);
            assert_eq!(root.to_string(), source);
            assert_eq!(completion, PatternCompletion::Complete);
            let fields = field_tail_nodes(&root);
            assert_eq!(fields.len(), field_count, "{source}: {root:#?}");
            for field in &fields {
                assert_eq!(field.parent().unwrap().kind(), SyntaxKind::Pattern);
                let children = field.children_with_tokens().collect::<Vec<_>>();
                assert_eq!(children.len(), 2, "{source}: {field:#?}");
                assert_eq!(children[0].kind(), SyntaxKind::Dot);
                assert_eq!(children[1].kind(), SyntaxKind::Identifier);
            }
            assert_eq!(
                fields.iter().map(ToString::to_string).collect::<String>(),
                source.strip_prefix('a').unwrap()
            );
        }
    }

    #[test]
    fn dotted_pattern_recovery_keeps_member_frontiers_and_rejects_nonidentifiers() {
        let (root, exit, completion) = run("a.", PATTERN_DEFAULT_STOPS, PatternCallerCloses::NONE);
        assert_eq!(root.to_string(), "a.");
        let fields = field_tail_nodes(&root);
        assert_eq!(fields.len(), 1);
        assert_eq!(missing_count(&root), 1);
        assert_eq!(completion, PatternCompletion::Incomplete);
        assert_eq!(pending(exit).payload_view().token_kind(), None);

        let (root, exit, completion) =
            run("a. : int", PATTERN_STOP_COLON, PatternCallerCloses::NONE);
        assert_eq!(root.to_string(), "a.");
        assert_eq!(field_tail_nodes(&root).len(), 1);
        assert_eq!(missing_count(&root), 1);
        assert_eq!(completion, PatternCompletion::Incomplete);
        assert_eq!(
            pending(exit).payload_view().token_kind(),
            Some(TokenKind::Colon)
        );

        for (source, pending_kind) in [
            ("a .show", TokenKind::Dot),
            ("a..show", TokenKind::DotDot),
            ("1.show", TokenKind::Dot),
        ] {
            let (root, exit, _) = run(source, PATTERN_DEFAULT_STOPS, PatternCallerCloses::NONE);
            assert_eq!(field_tail_nodes(&root).len(), 0, "{source}: {root:#?}");
            assert_eq!(
                pending(exit).payload_view().token_kind(),
                Some(pending_kind),
                "{source}"
            );
        }
    }

    #[test]
    fn path_member_frontiers_preserve_whole_item_and_leading() {
        for (source, spelling, stops) in [
            ("A::  , tail", ",", PATTERN_STOP_COMMA),
            ("A::  if condition", "if", PATTERN_STOP_ARM_GUARD_IF),
            (
                "A::  where condition",
                "where",
                PATTERN_STOP_ARM_GUARD_WHERE,
            ),
            ("A::\nB", "B", 0),
            ("A::  ]", "]", PATTERN_STOP_RBRACKET),
        ] {
            let (root, exit, completion) = run(source, stops, PatternCallerCloses::NONE);
            assert_eq!(root.text().to_string(), "A::", "{source}");
            assert_eq!(missing_count(&root), 1, "{source}");
            assert_eq!(completion, PatternCompletion::Incomplete);
            let item = pending(exit);
            assert_eq!(item.payload_view().spelling(), Some(spelling));
            assert!(item.leading_view().has_ordinary_trivia());
        }
        let (root, exit, completion) = run("A::", 0, PatternCallerCloses::NONE);
        assert_eq!(missing_count(&root), 1);
        assert!(pending(exit).payload_view().is_eof());
        assert_eq!(completion, PatternCompletion::Incomplete);
    }

    #[test]
    fn path_error_frontier_does_not_add_same_slot_missing() {
        for (source, spelling, stops) in [
            ("A::@  , tail", ",", PATTERN_STOP_COMMA),
            ("A::@  if condition", "if", PATTERN_STOP_ARM_GUARD_IF),
            (
                "A::@  where condition",
                "where",
                PATTERN_STOP_ARM_GUARD_WHERE,
            ),
            ("A::@\nB", "B", 0),
        ] {
            let (root, exit, completion) = run(source, stops, PatternCallerCloses::NONE);
            assert_eq!(root.text().to_string(), "A::@", "{source}");
            assert_eq!(missing_count(&root), 0);
            assert_eq!(completion, PatternCompletion::Incomplete);
            let item = pending(exit);
            assert_eq!(item.payload_view().spelling(), Some(spelling));
            assert!(item.leading_view().has_ordinary_trivia());
        }
    }

    #[test]
    fn path_deeper_member_and_retry_complete_only_their_slot() {
        for source in ["A::\n  B", "A::@ B", "A::$bad B"] {
            let (root, _, completion) = run(source, 0, PatternCallerCloses::NONE);
            assert_eq!(root.text().to_string(), source);
            assert_eq!(missing_count(&root), 0);
            assert_eq!(completion, PatternCompletion::Complete);
        }
        for source in ["A::::@ B()", "A::::@ B() as c"] {
            let (root, _, completion) = run(source, 0, PatternCallerCloses::NONE);
            assert_eq!(root.text().to_string(), source);
            assert_eq!(missing_count(&root), 1);
            assert_eq!(completion, PatternCompletion::Incomplete);
        }
    }

    #[test]
    fn call_matching_close_wins_and_carried_foreign_close_keeps_leading() {
        let (root, exit, completion) = run(
            "A(x)  ]",
            PATTERN_STOP_RBRACKET,
            PatternCallerCloses::RBRACKET.union(PatternCallerCloses::RPAREN),
        );
        assert_eq!(root.text().to_string(), "A(x)");
        assert_eq!(missing_count(&root), 0);
        assert_eq!(completion, PatternCompletion::Complete);
        let item = pending(exit);
        assert_eq!(token_kind(&item), Some(TokenKind::RBracket));
        assert!(item.leading_view().has_ordinary_trivia());

        let (root, exit, completion) = run(
            "A(x  ]",
            PATTERN_STOP_RBRACKET,
            PatternCallerCloses::RBRACKET,
        );
        assert_eq!(root.text().to_string(), "A(x");
        assert_eq!(missing_count(&root), 1);
        assert_eq!(completion, PatternCompletion::Incomplete);
        let missing = root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::Missing)
            .unwrap();
        assert_eq!(
            missing.parent().unwrap().kind(),
            SyntaxKind::PatternCallTail
        );
        let item = pending(exit);
        assert_eq!(token_kind(&item), Some(TokenKind::RBracket));
        assert!(item.leading_view().has_ordinary_trivia());
    }

    #[test]
    fn ml_and_alternation_accumulate_incomplete_prefix_argument_and_following_tails() {
        for source in [
            "f A::::B as z",
            "f A::::B C",
            "A::::B | C",
            "f | A::::B as z",
            "f A::::B | C",
            "f A::::B C | D as z",
        ] {
            let (root, _, completion) = run(source, 0, PatternCallerCloses::NONE);
            assert_eq!(root.text().to_string(), source, "{source}");
            assert_eq!(missing_count(&root), 1, "{source}");
            let missing = root
                .descendants()
                .find(|node| node.kind() == SyntaxKind::Missing)
                .unwrap();
            assert_eq!(
                missing.parent().unwrap().kind(),
                SyntaxKind::PatternPathTail
            );
            assert_eq!(completion, PatternCompletion::Incomplete, "{source}");
        }
        for source in ["f A::@ B as z", "f A::@ B C", "f | A::@ B as z"] {
            let (root, _, completion) = run(source, 0, PatternCallerCloses::NONE);
            assert_eq!(root.text().to_string(), source);
            assert_eq!(missing_count(&root), 0);
            assert_eq!(completion, PatternCompletion::Complete, "{source}");
        }
    }

    #[test]
    fn absent_primary_alternation_derives_completion_from_admitted_rhs() {
        for (source, missing) in [("A | | B", 1), ("A | @ | B", 0)] {
            let (root, _, completion) = run(source, 0, PatternCallerCloses::NONE);
            assert_eq!(root.text().to_string(), source);
            assert_eq!(missing_count(&root), missing);
            assert_eq!(completion, PatternCompletion::Complete, "{source}");
        }
        let source = "@ A::::B | C";
        let (root, _, completion) = run(source, 0, PatternCallerCloses::NONE);
        assert_eq!(root.text().to_string(), source);
        assert_eq!(missing_count(&root), 1);
        assert_eq!(completion, PatternCompletion::Incomplete);
    }

    #[test]
    fn unresolved_path_members_survive_annotation_and_nested_delimiters() {
        for source in [
            "A | B::::C: T",
            "(A::::B) as z",
            "[A::::B, C] as z",
            "{field: A::::B, next} as z",
            "A(A::::B, C) as z",
            "f A([B::::C], D) as z",
        ] {
            let (root, _, completion) = run(source, 0, PatternCallerCloses::NONE);
            assert_eq!(root.text().to_string(), source, "{source}");
            assert_eq!(missing_count(&root), 1, "{source}");
            assert_eq!(completion, PatternCompletion::Incomplete, "{source}");
        }
        for source in ["(A::@ B) as z", "A([B::@ C], D) as z"] {
            let (root, _, completion) = run(source, 0, PatternCallerCloses::NONE);
            assert_eq!(root.text().to_string(), source);
            assert_eq!(missing_count(&root), 0);
            assert_eq!(completion, PatternCompletion::Complete, "{source}");
        }
    }

    #[test]
    fn native_recovery_readiness_table_remains_independent_of_path_obligations() {
        for (source, emitted, expected) in [
            ("", "", PatternCompletion::Incomplete),
            (" ", "", PatternCompletion::Incomplete),
            ("A as", "A as", PatternCompletion::Incomplete),
            (":", ":", PatternCompletion::Incomplete),
            (": x", ":", PatternCompletion::Incomplete),
            ("A |", "A |", PatternCompletion::Incomplete),
            ("A | | B", "A | | B", PatternCompletion::Complete),
            ("A | :", "A | :", PatternCompletion::Incomplete),
            ("A as | B", "A as | B", PatternCompletion::Complete),
            ("A | @ :", "A | @ :", PatternCompletion::Complete),
        ] {
            let (root, _, completion) = run(source, 0, PatternCallerCloses::NONE);
            assert_eq!(root.text().to_string(), emitted, "{source}");
            assert_eq!(completion, expected, "{source}");
        }
    }

    #[test]
    fn call_uncarried_foreign_close_retains_existing_error_consumption() {
        let (root, exit, _) = run("A(x ] )", 0, PatternCallerCloses::NONE);
        assert_eq!(root.text().to_string(), "A(x ] )");
        assert_eq!(missing_count(&root), 0);
        assert!(root.descendants_with_tokens().any(|child| {
            child
                .into_token()
                .is_some_and(|token| token.kind() == SyntaxKind::Error && token.text() == "]")
        }));
        assert!(pending(exit).payload_view().is_eof());
    }
}
