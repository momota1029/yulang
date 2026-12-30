//! Raw successor evidence and lexical dynamic-operator selection.

use unicode_ident::is_xid_start;

use crate::operator_table::{OperatorFixities, OperatorFixity, OperatorKindSet, OperatorTable};

use crate::cursor::LexIn;
use crate::lexical::{
    item::{OperatorToken, OperatorUse},
    lexer::source_identifier,
    stops::{STOP_ELSE, STOP_ELSIF, Stops, active_stop},
    trivia::{TriviaObservation, observe_expression_trivia},
    yumark::FenceBoundary,
};

#[cfg(test)]
pub(crate) fn scan_operator(
    i: LexIn,
    site: OperatorSite,
    has_leading_trivia: bool,
    baseline: usize,
    stops: Stops,
) -> Option<OperatorToken> {
    scan_operator_fenced(i, site, has_leading_trivia, baseline, stops, 0, None)
}

/// Selects one dynamic operator using only the visible suffix of its current
/// cell. The caller passes the immediate payload coordinate; nothing is
/// retained after this source-only lexical probe returns.
pub(crate) fn scan_operator_fenced(
    mut i: LexIn,
    site: OperatorSite,
    has_leading_trivia: bool,
    baseline: usize,
    stops: Stops,
    payload_origin: usize,
    fence: Option<&FenceBoundary>,
) -> Option<OperatorToken> {
    let table = i.recovery().operators();
    let source = i.remainder();
    let (use_, end) = select_operator_fenced(
        table,
        "",
        source,
        site,
        has_leading_trivia,
        baseline,
        stops,
        payload_origin,
        fence,
    )?;
    let character_count = source[..end].chars().count();
    let (accepted, text) = i.with_str(|mut operator| {
        for _ in 0..character_count {
            operator.next()?;
        }
        Some(())
    });
    accepted?;
    Some(OperatorToken {
        text: text.into(),
        use_,
    })
}

pub(super) fn compound_assignment(source: &str) -> bool {
    matches!(source.as_bytes(), [b'+' | b'-' | b'*' | b'/', b'=', ..])
}

/// Both fresh scans and statement handoffs judge candidates against the
/// same unconsumed suffix. `word` is empty for a fresh scan.
#[allow(clippy::too_many_arguments)]
pub(super) fn select_operator_fenced(
    table: &OperatorTable,
    word: &str,
    source: &str,
    site: OperatorSite,
    has_leading_trivia: bool,
    baseline: usize,
    stops: Stops,
    source_origin: usize,
    fence: Option<&FenceBoundary>,
) -> Option<(OperatorUse, usize)> {
    table.longest_source_match_after(word, source, |entry, end| {
        // A complete dynamic operator still wins over assignment.
        if site == OperatorSite::Led && word.is_empty() && end == 1 && compound_assignment(source) {
            return None;
        }
        let kinds = entry.fixities().kinds();
        let observation =
            observe_expression_trivia(&source[end..], source_origin.checked_add(end)?, fence);
        let post_whitespace = match &observation {
            TriviaObservation::Boundary => true,
            TriviaObservation::Visible(visible) => {
                // In a conditional arm the following companion is not a
                // value. A standalone prefix word can fall back to its
                // ordinary identifier reading before the arm hands it back.
                if site == OperatorSite::Nud
                    && kinds == OperatorKindSet::PREFIX
                    && if_companion_follows(table, visible.source, stops)
                    && source_identifier(entry.spelling()).is_some_and(|(_, rest)| rest.is_empty())
                {
                    return None;
                }
                if is_call_or_path_sensitive(kinds)
                    && !visible.present
                    && matches!(visible.source.chars().next(), Some('(' | ':'))
                {
                    return None;
                }
                visible.present || visible.source.is_empty() || active_stop(visible.source, stops)
            }
        };
        let with_value = judge_operator(site, kinds, has_leading_trivia, post_whitespace, true);
        let without_value = judge_operator(site, kinds, has_leading_trivia, post_whitespace, false);
        let sensitive = is_call_or_path_sensitive(kinds) && post_whitespace;
        let value_start = (sensitive || with_value != without_value)
            && match observation {
                TriviaObservation::Boundary => false,
                TriviaObservation::Visible(visible) => {
                    raw_value_start(table, visible.indentation, visible.source, baseline)
                        // The filtered probe intentionally excludes a prefix
                        // without nullfix. Before giving the first '=' to
                        // assignment, check whether the actual NUD scan
                        // accepts the next prefix. This LED-only fallback
                        // never recurses through a second prefix.
                        || (site == OperatorSite::Led
                            && word.is_empty()
                            && end > 1
                            && source.starts_with('=')
                            && with_value == Some(OperatorFixity::Infix)
                            && without_value.is_none()
                            && visible.indentation.is_none_or(|n| n > baseline)
                            && !active_stop(visible.source, stops)
                            && matches!(
                                select_operator_fenced(
                                    table,
                                    "",
                                    visible.source,
                                    OperatorSite::Nud,
                                    visible.present,
                                    baseline,
                                    stops,
                                    source_origin.checked_add(source.len() - visible.source.len())?,
                                    fence,
                                ),
                                Some((OperatorUse::Prefix(_), _))
                            ))
                }
            };
        let fixity = if sensitive && value_start {
            Some(OperatorFixity::Prefix)
        } else if with_value != without_value {
            if value_start {
                with_value
            } else {
                without_value
            }
        } else {
            with_value
        }?;
        selected_operator_use(entry.fixities(), fixity)
    })
}

/// Fence-aware counterpart of [`scan_dangling_operator`]. A fence boundary
/// is a local EOF fact for this one spelling; the pending boundary Item stays
/// for the next current-Item acquisition.
pub(crate) fn scan_dangling_operator_fenced(
    mut i: LexIn,
    site: OperatorSite,
    baseline: usize,
    stops: Stops,
    payload_origin: usize,
    fence: Option<&FenceBoundary>,
) -> Option<OperatorToken> {
    let table = i.recovery().operators();
    let source = i.remainder();
    let (use_, end) = table.longest_source_match_then(source, |entry, end| {
        let fixities = entry.fixities();
        let fixity = match site {
            OperatorSite::Nud if fixities.prefix().is_some() && !fixities.is_nullfix() => {
                OperatorFixity::Prefix
            }
            OperatorSite::Led if fixities.infix().is_some() && fixities.suffix().is_none() => {
                OperatorFixity::Infix
            }
            _ => return None,
        };
        dangling_follower_fenced(
            &source[end..],
            payload_origin.checked_add(end)?,
            baseline,
            stops,
            fence,
        )?;
        selected_operator_use(fixities, fixity)
    })?;
    let character_count = source[..end].chars().count();
    let (accepted, text) = i.with_str(|mut operator| {
        for _ in 0..character_count {
            operator.next()?;
        }
        Some(())
    });
    accepted?;
    Some(OperatorToken {
        text: text.into(),
        use_,
    })
}

/// A dangling role may be followed by a local boundary, EOF, or one invalid
/// region.  Structural starters stay for their future direct owners, and a
/// shallow newline stays with the outer statement owner.
fn dangling_follower_fenced(
    source: &str,
    source_origin: usize,
    baseline: usize,
    stops: Stops,
    fence: Option<&FenceBoundary>,
) -> Option<()> {
    match observe_expression_trivia(source, source_origin, fence) {
        TriviaObservation::Boundary => Some(()),
        TriviaObservation::Visible(visible) => {
            if visible
                .indentation
                .is_some_and(|indentation| indentation <= baseline)
            {
                return None;
            }
            if visible.source.is_empty() || active_stop(visible.source, stops) {
                return Some(());
            }
            (!matches!(
                visible.source.chars().next(),
                Some(':' | '=' | ',' | ';' | ')' | ']' | '}' | '{')
            ))
            .then_some(())
        }
    }
}

fn if_companion_follows(table: &OperatorTable, source: &str, stops: Stops) -> bool {
    if stops & (STOP_ELSE | STOP_ELSIF) == 0 || !source.starts_with("els") {
        return false;
    }
    let Some((word, _)) = source_identifier(source) else {
        return false;
    };
    let active = match word {
        "else" => stops & STOP_ELSE != 0,
        "elsif" => stops & STOP_ELSIF != 0,
        _ => false,
    };
    // A registered longer spelling (e.g. `else+`) is not the companion.
    active
        && table
            .longest_source_match_then(source, |_, end| (end > word.len()).then_some(()))
            .is_none()
}

fn raw_value_start(
    table: &OperatorTable,
    indentation: Option<usize>,
    source: &str,
    baseline: usize,
) -> bool {
    if indentation.is_some_and(|indentation| indentation <= baseline) {
        return false;
    }

    match source.chars().next() {
        Some('"' | '(' | '[' | '{' | '$' | '\\' | '%' | '_' | '\'') => true,
        Some(':')
            if source[1..]
                .chars()
                .next()
                .is_some_and(|ch| ch == '_' || is_xid_start(ch)) =>
        {
            true
        }
        Some(character)
            if is_xid_start(character) || character.is_ascii_digit() || character == '.' =>
        {
            true
        }
        _ => table.value_start_source_len(source).is_some(),
    }
}

fn selected_operator_use(
    fixities: &OperatorFixities,
    fixity: OperatorFixity,
) -> Option<OperatorUse> {
    match fixity {
        OperatorFixity::Prefix => Some(OperatorUse::Prefix(
            fixities.prefix()?.right_binding_power().clone(),
        )),
        OperatorFixity::Infix => {
            let infix = fixities.infix()?;
            Some(OperatorUse::Infix {
                left: infix.left_binding_power().clone(),
                right: infix.right_binding_power().clone(),
            })
        }
        OperatorFixity::Suffix => Some(OperatorUse::Suffix(
            fixities.suffix()?.left_binding_power().clone(),
        )),
        OperatorFixity::Nullfix => fixities.is_nullfix().then_some(OperatorUse::Nullfix),
    }
}

/// Which side of a Pratt operand is requesting an operator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum OperatorSite {
    Nud,
    Led,
}

pub(crate) fn is_call_or_path_sensitive(kinds: OperatorKindSet) -> bool {
    kinds.contains(OperatorKindSet::PREFIX | OperatorKindSet::NULLFIX)
        && !kinds.contains(OperatorKindSet::INFIX)
        && !kinds.contains(OperatorKindSet::SUFFIX)
}

pub(crate) fn judge_operator(
    site: OperatorSite,
    kinds: OperatorKindSet,
    pre_whitespace: bool,
    post_whitespace: bool,
    probe_value_start: bool,
) -> Option<OperatorFixity> {
    match site {
        OperatorSite::Nud => judge_nud(
            kind_bits(kinds),
            pre_whitespace,
            post_whitespace,
            probe_value_start,
        ),
        OperatorSite::Led => judge_led(
            kind_bits(kinds),
            pre_whitespace,
            post_whitespace,
            probe_value_start,
        ),
    }
}

const PREFIX: u8 = 1 << 0;
const INFIX: u8 = 1 << 1;
const SUFFIX: u8 = 1 << 2;
const NULLFIX: u8 = 1 << 3;

fn kind_bits(kinds: OperatorKindSet) -> u8 {
    let mut bits = 0;
    for (kind, bit) in [
        (OperatorKindSet::PREFIX, PREFIX),
        (OperatorKindSet::INFIX, INFIX),
        (OperatorKindSet::SUFFIX, SUFFIX),
        (OperatorKindSet::NULLFIX, NULLFIX),
    ] {
        if kinds.contains(kind) {
            bits |= bit;
        }
    }
    bits
}

fn judge_nud(
    mut kinds: u8,
    pre_whitespace: bool,
    post_whitespace: bool,
    probe_value_start: bool,
) -> Option<OperatorFixity> {
    kinds &= !(INFIX | SUFFIX);
    if !probe_value_start {
        kinds &= !PREFIX;
    }
    judge_table(kinds, pre_whitespace, post_whitespace)
}

fn judge_led(
    mut kinds: u8,
    pre_whitespace: bool,
    post_whitespace: bool,
    probe_value_start: bool,
) -> Option<OperatorFixity> {
    if !probe_value_start {
        kinds &= !(PREFIX | INFIX);
    }
    let mut multiline_argument_kinds = kinds;
    if post_whitespace {
        multiline_argument_kinds &= !PREFIX;
    }
    judge_table(multiline_argument_kinds, pre_whitespace, post_whitespace)
        .or_else(|| judge_table(kinds, pre_whitespace, post_whitespace))
}

fn judge_table(kinds: u8, pre_whitespace: bool, post_whitespace: bool) -> Option<OperatorFixity> {
    use OperatorFixity::{Infix, Nullfix, Prefix, Suffix};

    const P: Option<OperatorFixity> = Some(Prefix);
    const I: Option<OperatorFixity> = Some(Infix);
    const S: Option<OperatorFixity> = Some(Suffix);
    const N: Option<OperatorFixity> = Some(Nullfix);
    const X: Option<OperatorFixity> = None;
    const TABLE: [[Option<OperatorFixity>; 4]; 16] = [
        [X, X, X, X],
        [P, P, P, P],
        [I, I, I, I],
        [I, I, P, I],
        [S, S, S, S],
        [X, S, P, X],
        [I, S, I, I],
        [I, S, P, I],
        [N, N, N, N],
        [P, N, P, N],
        [I, I, I, N],
        [I, I, P, N],
        [N, S, N, N],
        [N, S, P, N],
        [I, S, I, N],
        [I, S, P, N],
    ];
    let whitespace = ((pre_whitespace as usize) << 1) | post_whitespace as usize;
    TABLE[kinds as usize][whitespace]
}
