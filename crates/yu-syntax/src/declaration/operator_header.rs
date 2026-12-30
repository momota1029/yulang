//! Shared direct construction and fact projection for a dynamic operator header.

use reborrow_generic::Reborrow as _;

use crate::{
    BindingPower, BindingPowers, HeaderOperator, OperatorFixity, Visibility,
    lexical::operator_scan::OperatorSite, syntax_kind::SyntaxKind,
};

/// Construction order for the required cells of an operator header.
///
/// This remains owner-local: structural recovery is emitted directly and no
/// parser recovery record carries the phase after construction.
#[derive(Clone, Copy, Eq, PartialEq)]
enum HeaderSlot {
    Fixity,
    Name,
    LeftBindingPower,
    RightBindingPower,
    DefinitionIntroducer,
}

use crate::{
    cursor::recovery::emit::{emit_recovery_error_run, emit_recovery_missing},
    cursor::{LexIn, SyntaxIn},
    lexical::{
        current_item::{
            AcceptedPayload, CurrentItem, CurrentPayload, LineEntry,
            current_item_with_trivia_policy,
        },
        item::{Item, LeadingTrivia, Token, TokenKind},
        lexer::{scan_exact_equals, scan_operator_shaped_unknown},
        yumark::FenceBoundary,
    },
};

fn fixity(text: &str) -> Option<(OperatorFixity, SyntaxKind)> {
    Some(match text {
        "prefix" => (OperatorFixity::Prefix, SyntaxKind::PrefixKw),
        "infix" => (OperatorFixity::Infix, SyntaxKind::InfixKw),
        "suffix" => (OperatorFixity::Suffix, SyntaxKind::SuffixKw),
        "nullfix" => (OperatorFixity::Nullfix, SyntaxKind::NullfixKw),
        _ => return None,
    })
}

fn name(text: &str) -> Option<&str> {
    let inner = text.strip_prefix('(')?.strip_suffix(')')?;
    (!inner.is_empty()
        && !inner.starts_with("--")
        && inner.chars().all(|c| {
            !c.is_whitespace()
                && !matches!(
                    c,
                    '(' | ')' | '[' | ']' | '{' | '}' | '\\' | ',' | ';' | '"' | '\''
                )
        }))
    .then_some(inner)
}

fn power(text: &str) -> Option<BindingPower> {
    let components = text
        .split('.')
        .map(|part| {
            (!part.is_empty() && part.bytes().all(|c| c.is_ascii_digit()))
                .then(|| part.parse::<i8>().ok())
                .flatten()
        })
        .collect::<Option<Vec<_>>>()?;
    Some(BindingPower::from_components(components))
}

fn valid_power(text: &str) -> bool {
    text.split('.').all(|part| {
        !part.is_empty() && part.bytes().all(|c| c.is_ascii_digit()) && part.parse::<i8>().is_ok()
    })
}

fn power_shaped(text: &str) -> bool {
    text.split('.')
        .all(|part| !part.is_empty() && part.bytes().all(|c| c.is_ascii_digit()))
}

fn boundary(item: &Item) -> bool {
    item.payload_view().is_boundary()
        || item.payload_view().is_eof()
        || item.leading_view().contains_line_break()
        || matches!(
            item.payload_view().token_kind(),
            Some(
                TokenKind::Semicolon | TokenKind::RBrace | TokenKind::RBracket | TokenKind::RParen
            )
        )
}

fn accepts(item: &Item, slot: HeaderSlot) -> bool {
    let Some(text) = item.payload_view().spelling() else {
        return false;
    };
    match slot {
        HeaderSlot::Fixity => fixity(text).is_some(),
        HeaderSlot::Name => name(text).is_some(),
        HeaderSlot::LeftBindingPower | HeaderSlot::RightBindingPower => {
            valid_power(text) && !item.leading_view().is_grammar_empty()
        }
        HeaderSlot::DefinitionIntroducer => text == "=",
    }
}

fn safe_point(item: &Item, slot: HeaderSlot) -> bool {
    let text = item.payload_view().spelling().unwrap_or("");
    match slot {
        HeaderSlot::Name => valid_power(text) || text == "=",
        HeaderSlot::LeftBindingPower | HeaderSlot::RightBindingPower => {
            text == "=" || (!power_shaped(text) && crate::expression::is_nud_item(item))
        }
        HeaderSlot::DefinitionIntroducer => crate::expression::is_nud_item(item),
        HeaderSlot::Fixity => false,
    }
}

/// Acquire an Item once, retaining the coordinate immediately after its payload.
pub(crate) fn next_item(
    i: LexIn,
    origin: usize,
    line: LineEntry,
    fence: Option<&FenceBoundary>,
) -> (Item, usize, LineEntry) {
    next_slot_item(i, origin, line, fence, true)
}

fn next_slot_item(
    mut i: LexIn,
    origin: usize,
    line: LineEntry,
    fence: Option<&FenceBoundary>,
    operator_name: bool,
) -> (Item, usize, LineEntry) {
    let before = i.remainder().len();
    let CurrentItem {
        item,
        next_line_entry,
    } = current_item_with_trivia_policy(
        i.rb(),
        origin,
        line,
        fence,
        |_, leading, _| !leading.contains_line_break(),
        |mut lex, leading, payload_origin, _, _| {
            let special = lex.token(|mut lex| {
                let (accepted, text) = lex.rb().with_str(|mut lex| {
                    let first = lex.remainder().chars().next()?;
                    if first == '(' && operator_name {
                        lex.next()?;
                        if lex.remainder().starts_with("--") {
                            return None;
                        }
                        while let Some(c) = lex.remainder().chars().next() {
                            if c == ')' {
                                lex.next()?;
                                return Some(());
                            }
                            if c.is_whitespace()
                                || matches!(
                                    c,
                                    '(' | '[' | ']' | '{' | '}' | '\\' | ',' | ';' | '"' | '\''
                                )
                            {
                                return None;
                            }
                            lex.next()?;
                        }
                        None
                    } else if first.is_ascii_digit() {
                        while lex
                            .remainder()
                            .chars()
                            .next()
                            .is_some_and(|c| c.is_ascii_digit() || c == '.')
                        {
                            lex.next()?;
                        }
                        Some(())
                    } else {
                        None
                    }
                });
                accepted?;
                Some(Token {
                    kind: if text.starts_with('(') {
                        TokenKind::Identifier
                    } else {
                        TokenKind::Integer
                    },
                    text: text.into(),
                })
            });
            if let Some(token) = special
                .or_else(|| lex.token(scan_exact_equals))
                .or_else(|| {
                    lex.remainder()
                        .starts_with('=')
                        .then(|| lex.token(scan_operator_shaped_unknown))
                        .flatten()
                })
            {
                return Some(AcceptedPayload {
                    payload: CurrentPayload::Token(token),
                    next_line_entry: LineEntry::InLine,
                });
            }
            crate::lexical::expression_item::scan_expression_payload_with_literals(
                lex,
                OperatorSite::Nud,
                leading.has_ordinary_trivia(),
                payload_origin,
                fence,
                0,
                0,
            )
        },
    )
    .expect("operator header scanning is total");
    (item, origin + before - i.remainder().len(), next_line_entry)
}

fn required(
    i: SyntaxIn,
    mut item: Item,
    mut origin: usize,
    mut line: LineEntry,
    fence: Option<&FenceBoundary>,
    slot: HeaderSlot,
) -> (Item, usize, LineEntry, bool) {
    if boundary(&item) || (!accepts(&item, slot) && safe_point(&item, slot)) {
        let at = item.payload_view().pending_boundary().map_or_else(
            || item.extent(origin).recovery_range().start,
            |boundary| boundary.coordinate(),
        );
        emit_recovery_missing(i, LeadingTrivia::default(), at);
        return (item, origin, line, false);
    }
    if accepts(&item, slot) {
        return (item, origin, line, true);
    }
    item.emit_all_remaining_leading(&mut *i.state);
    emit_recovery_error_run(i, |run| {
        loop {
            run.emit_item_as(item, origin);
            (item, origin, line) = run
                .lexical(|lex| next_slot_item(lex, origin, line, fence, slot == HeaderSlot::Name));
            if boundary(&item) || accepts(&item, slot) || safe_point(&item, slot) {
                let admitted = !boundary(&item) && accepts(&item, slot);
                return (item, origin, line, admitted);
            }
        }
    })
}

/// The intro has already been selected by the caller. A fact is published only
/// after the actual equals token; expression-body completion is independent.
pub(crate) fn operator_header_normalized(
    mut i: SyntaxIn,
    mut item: Item,
    mut origin: usize,
    mut line: LineEntry,
    fence: Option<&FenceBoundary>,
) -> (Option<Item>, usize, LineEntry, Option<HeaderOperator>) {
    let start = item.extent(origin).recovery_range().end
        - item
            .payload_view()
            .spelling()
            .expect("selected header intro")
            .len();
    i.state.start_node(SyntaxKind::OperatorHeader.into());
    // §2.2. A declaration without a keyword is `our`.
    let mut visibility = Visibility::Our;
    if let Some((value, kind)) = match item.payload_view().spelling() {
        Some("my") => Some((Visibility::Private, SyntaxKind::MyKw)),
        Some("our") => Some((Visibility::Our, SyntaxKind::OurKw)),
        Some("pub") => Some((Visibility::Public, SyntaxKind::PubKw)),
        _ => None,
    } {
        visibility = value;
        item.emit_remaining(&mut *i.state, kind);
        (item, origin, line) = i
            .token(|lex| Some(next_item(lex, origin, line, fence)))
            .unwrap();
    }
    let lazy = item.payload_view().spelling() == Some("lazy");
    if lazy {
        item.emit_remaining(&mut *i.state, SyntaxKind::LazyKw);
        (item, origin, line) = i
            .token(|lex| Some(next_item(lex, origin, line, fence)))
            .unwrap();
    }
    let (next, next_origin, next_line, admitted) =
        required(i.rb(), item, origin, line, fence, HeaderSlot::Fixity);
    (item, origin, line) = (next, next_origin, next_line);
    if !admitted {
        i.state.finish_node();
        return (Some(item), origin, line, None);
    }
    let (fixity, kind) = fixity(item.payload_view().spelling().unwrap()).unwrap();
    item.emit_remaining(&mut *i.state, kind);
    (item, origin, line) = i
        .token(|lex| Some(next_item(lex, origin, line, fence)))
        .unwrap();
    let mut operator_name = None;
    let mut left = None;
    let mut right = None;
    let mut like = None;
    use HeaderSlot::{DefinitionIntroducer, LeftBindingPower, Name, RightBindingPower};
    let slots: &[HeaderSlot] = match fixity {
        OperatorFixity::Prefix => &[Name, RightBindingPower, DefinitionIntroducer],
        OperatorFixity::Suffix => &[Name, LeftBindingPower, DefinitionIntroducer],
        OperatorFixity::Infix => &[
            Name,
            LeftBindingPower,
            RightBindingPower,
            DefinitionIntroducer,
        ],
        OperatorFixity::Nullfix => &[Name, DefinitionIntroducer],
    };
    let mut equals_end = None;
    let mut pending = Some(item);
    let mut slots = slots.iter().copied();
    while let Some(mut slot) = slots.next() {
        item = pending
            .take()
            .expect("each header slot retains one current Item");
        // Only the pair of infix powers admits the contextual word 'like'.
        // Read its argument with exactly the ordinary operator-name scanner.
        let reference = fixity == OperatorFixity::Infix
            && slot == LeftBindingPower
            && !boundary(&item)
            && !item.leading_view().is_grammar_empty()
            && item.payload_view().spelling() == Some("like");
        if reference {
            slots.next(); // the reference supplies both sides
            item.emit_remaining(&mut *i.state, SyntaxKind::Identifier);
            (item, origin, line) = i
                .token(|lex| Some(next_item(lex, origin, line, fence)))
                .unwrap();
            slot = Name;
        }
        let (next, next_origin, next_line, admitted) =
            required(i.rb(), item, origin, line, fence, slot);
        (item, origin, line) = (next, next_origin, next_line);
        if !admitted {
            pending = Some(item);
            continue;
        }
        item.emit_all_remaining_leading(&mut *i.state);
        let text = item.payload_view().spelling().unwrap();
        match slot {
            HeaderSlot::Name => {
                let spelling = name(text).unwrap();
                if reference {
                    like = Some(BindingPowers::reference(
                        spelling,
                        origin - text.len() + 1..origin - 1,
                    ));
                } else {
                    operator_name = Some(spelling.to_owned());
                }
                i.state.start_node(SyntaxKind::OperatorName.into());
                i.state.token(SyntaxKind::LParen.into(), "(");
                i.state.token(SyntaxKind::Operator.into(), spelling);
                i.state.token(SyntaxKind::RParen.into(), ")");
                i.state.finish_node();
            }
            HeaderSlot::LeftBindingPower | HeaderSlot::RightBindingPower => {
                let value = power(text);
                if slot == HeaderSlot::LeftBindingPower {
                    left = value;
                } else {
                    right = value;
                }
                i.state.start_node(SyntaxKind::BindingPower.into());
                for (index, component) in text.split('.').enumerate() {
                    if index > 0 {
                        i.state.token(SyntaxKind::Dot.into(), ".");
                    }
                    i.state.token(SyntaxKind::Integer.into(), component);
                }
                i.state.finish_node();
            }
            HeaderSlot::DefinitionIntroducer => {
                equals_end = Some(origin);
                item.emit_remaining(&mut *i.state, SyntaxKind::Equals);
                break;
            }
            HeaderSlot::Fixity => unreachable!(),
        }
        (item, origin, line) = i
            .token(|lex| Some(next_slot_item(lex, origin, line, fence, false)))
            .unwrap();
        pending = Some(item);
    }
    i.state.finish_node();
    let fact = (|| {
        let powers = match fixity {
            OperatorFixity::Prefix => BindingPowers::prefix(right?),
            OperatorFixity::Suffix => BindingPowers::suffix(left?),
            OperatorFixity::Infix => match like {
                Some(reference) => reference,
                None => BindingPowers::infix(left?, right?),
            },
            OperatorFixity::Nullfix => BindingPowers::nullfix(),
        };
        Some(HeaderOperator::new(
            start..equals_end?,
            operator_name?,
            fixity,
            visibility,
            lazy,
            powers,
        ))
    })();
    (pending, origin, line, fact)
}
