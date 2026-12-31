use crate::tests::support::*;
use crate::{
    cursor::recovery::emit::emit_literal_item,
    lexical::{
        item::{BorrowedTarget, Boundary, Item, LeadingTrivia, Payload, StopKind, Token},
        yumark::{
            FenceBoundary, FenceLineDecision, FenceOpener, FencePrefixPolicy, QuoteTransitionKind,
            judge_fence_line,
        },
    },
    literal::{
        LiteralPiece, NormalizedRuleLiteralExit, RuleLiteralExit, StringLiteralExit, StringMode,
        rule_literal_normalized, rule_literal_witness, scan_expression_rule_literal_opener_witness,
        scan_string_close_witness, scan_string_opener_witness, scan_string_text_witness,
        string_literal_witness,
    },
};
use reborrow_generic::Reborrow as _;

mod rule_literal;

fn fence(prefix_policy: FencePrefixPolicy) -> FenceBoundary {
    FenceBoundary {
        opener: FenceOpener {
            line: 0,
            marker: 0..3,
            marker_width: 3,
        },
        prefix_policy,
        close_column: 0,
    }
}

fn active_fence(depth: usize) -> FenceBoundary {
    fence(FencePrefixPolicy::ActivePrefixQuote { depth, base: 0 })
}

fn scan_opener(source: &str) -> ((Item, StringMode), &str) {
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);
    let mut input = source;
    let opener = scan_string_opener_witness(chasa_recover::In::new(
        &mut input,
        &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
        (),
    ))
    .expect("literal opener");
    (opener, input)
}

fn scan_close(source: &str, mode: StringMode) -> (Option<Item>, &str) {
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);
    let mut input = source;
    let close = scan_string_close_witness(
        chasa_recover::In::new(
            &mut input,
            &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
            (),
        ),
        mode,
    );
    (close, input)
}

fn scan_text<'source>(
    source: &'source str,
    origin: usize,
    boundary: &FenceBoundary,
    mode: StringMode,
) -> (LiteralPiece, &'source str) {
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);
    let mut input = source;
    let piece = scan_string_text_witness(
        chasa_recover::In::new(
            &mut input,
            &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
            (),
        ),
        origin,
        boundary,
        mode,
    );
    (piece, input)
}

fn token_text(item: &Item) -> &str {
    item.payload_view()
        .spelling()
        .expect("literal witness emits a token Item")
}

fn expected_pending(source: &str, coordinate: usize, boundary: &FenceBoundary) -> Item {
    let FenceLineDecision::Boundary(pending) = judge_fence_line(source, coordinate, boundary)
    else {
        panic!("fixture must denote a fence boundary")
    };
    Item::plain(LeadingTrivia::default(), Payload::Boundary(pending))
}

fn emit_literal(item: Item, kind: SyntaxKind) -> GreenNode {
    let operators = OperatorTable::empty();
    let mut recover = Recover::new_for_test(&operators);
    let mut input = "";
    let mut builder = GreenNodeBuilder::new();
    builder.start_node(SyntaxKind::Root.into());
    let mut i = crate::cursor::SyntaxIn::new(&mut input, &mut recover, &mut builder);
    emit_literal_item(&mut i, item, kind);
    builder.finish_node();
    finish_without_recoveries(builder, recover)
}

fn run_string<'source>(
    source: &'source str,
    origin: usize,
    boundary: &FenceBoundary,
) -> (GreenNode, StringLiteralExit, &'source str) {
    let operators = OperatorTable::empty();
    let mut recover = Recover::new_for_test(&operators);
    let mut input = source;
    let (opener, mode) = scan_string_opener_witness(chasa_recover::In::new(
        &mut input,
        &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
        (),
    ))
    .expect("string opener");
    let interior_origin = origin + token_text(&opener).len();
    let mut builder = GreenNodeBuilder::new();
    builder.start_node(SyntaxKind::Root.into());
    let exit = string_literal_witness(
        crate::cursor::SyntaxIn::new(&mut input, &mut recover, &mut builder),
        opener,
        mode,
        interior_origin,
        boundary,
        injected_empty_interpolation_body,
    );
    builder.finish_node();
    (builder.finish(), exit, input)
}

fn run_rule_literal<'source>(
    source: &'source str,
    origin: usize,
    boundary: &FenceBoundary,
) -> (GreenNode, RuleLiteralExit, &'source str) {
    let operators = OperatorTable::empty();
    let mut recover = Recover::new_for_test(&operators);
    let mut input = source;
    let opener = scan_expression_rule_literal_opener_witness(chasa_recover::In::new(
        &mut input,
        &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
        (),
    ))
    .expect("expression RuleLiteral opener");
    let mut builder = GreenNodeBuilder::new();
    builder.start_node(SyntaxKind::Root.into());
    let exit = rule_literal_witness(
        crate::cursor::SyntaxIn::new(&mut input, &mut recover, &mut builder),
        opener,
        origin + 2,
        boundary,
    );
    builder.finish_node();
    (builder.finish(), exit, input)
}

fn run_rule_literal_normalized<'source>(
    source: &'source str,
    origin: usize,
    fence: Option<&FenceBoundary>,
) -> (GreenNode, NormalizedRuleLiteralExit, &'source str) {
    let operators = OperatorTable::empty();
    let mut recover = Recover::new_for_test(&operators);
    let mut input = source;
    let opener = scan_expression_rule_literal_opener_witness(chasa_recover::In::new(
        &mut input,
        &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
        (),
    ))
    .expect("expression RuleLiteral opener");
    let mut builder = GreenNodeBuilder::new();
    builder.start_node(SyntaxKind::Root.into());
    let exit = rule_literal_normalized(
        crate::cursor::SyntaxIn::new(&mut input, &mut recover, &mut builder),
        opener,
        origin + 2,
        LineEntry::InLine,
        fence,
        Some(crate::ambient_claim::AmbientClaimView::root_statement(0)).into(),
    );
    builder.finish_node();
    (builder.finish(), exit, input)
}

fn injected_empty_interpolation_body(mut i: SyntaxIn) -> Item {
    let leading = i
        .token(|mut lex| {
            let (_, text) = lex.rb().with_str(|mut trivia| {
                while trivia.remainder().starts_with([' ', '\t']) {
                    assert!(trivia.next().is_some());
                }
            });
            Some(text)
        })
        .expect("the interpolation child trivia scanner is total");
    let close = i
        .token(|mut lex| {
            (lex.next()? == '}').then(|| Token {
                kind: TokenKind::RBrace,
                text: "}".into(),
            })
        })
        .expect("the injected interpolation child expects its borrowed close");
    let leading = if leading.is_empty() {
        LeadingTrivia::default()
    } else {
        LeadingTrivia::ordinary(
            vec![ordinary_trivia(TriviaKind::Whitespace, leading)].into_boxed_slice(),
        )
    };
    Item::plain(leading, Payload::Token(close))
}

fn syntax_tokens(green: &GreenNode) -> Vec<(SyntaxKind, String)> {
    SyntaxNode::new_root(green.clone())
        .descendants_with_tokens()
        .filter_map(|element| element.into_token())
        .map(|token| (token.kind(), token.text().to_owned()))
        .collect()
}

fn node_count(green: &GreenNode, kind: SyntaxKind) -> usize {
    if kind == SyntaxKind::Error {
        return crate::tests::recovery_output::recovery_groups(&SyntaxNode::new_root(
            green.clone(),
        ))
        .len();
    }
    SyntaxNode::new_root(green.clone())
        .descendants()
        .filter(|node| node.kind() == kind)
        .count()
}

fn node_texts(green: &GreenNode, kind: SyntaxKind) -> Vec<String> {
    if kind == SyntaxKind::Error {
        return crate::tests::recovery_output::recovery_groups(&SyntaxNode::new_root(
            green.clone(),
        ))
        .iter()
        .map(|group| group.text())
        .collect();
    }
    SyntaxNode::new_root(green.clone())
        .descendants()
        .filter(|node| node.kind() == kind)
        .map(|node| node.text().to_string())
        .collect()
}

fn syntax_shape(green: &GreenNode) -> String {
    use std::fmt::Write as _;

    fn push_node(shape: &mut String, node: SyntaxNode) {
        write!(shape, "{:?}(", node.kind()).expect("writing to a String cannot fail");
        for (index, child) in node.children_with_tokens().enumerate() {
            if index != 0 {
                shape.push(',');
            }
            match child {
                rowan::NodeOrToken::Node(node) => push_node(shape, node),
                rowan::NodeOrToken::Token(token) => {
                    write!(shape, "{:?}({:?})", token.kind(), token.text())
                        .expect("writing to a String cannot fail");
                }
            }
        }
        shape.push(')');
    }

    let mut shape = String::new();
    push_node(&mut shape, SyntaxNode::new_root(green.clone()));
    shape
}

#[test]
fn l7_expression_nud_routes_strings_rule_literals_and_postfix_tails() {
    let operators = OperatorTable::empty();
    for (source, strings, rule_literals, calls, fields) in [
        ("\"\"", 1, 0, 0, 0),
        ("\"α\\λ\".field", 1, 0, 0, 1),
        ("\"\"\"α\"\"\"(x)", 1, 0, 1, 0),
        ("~\"a:{capture}\"", 0, 1, 0, 0),
    ] {
        let (green, exit, remainder) =
            run_normalized(source, &operators, 0, LineEntry::InLine, None);
        assert!(exit.is_some(), "{source:?}");
        assert_eq!(remainder, "", "{source:?}");
        assert_eq!(green.to_string(), source, "{source:?}");
        assert_eq!(
            node_count(&green, SyntaxKind::StringLiteral),
            strings,
            "{source:?}"
        );
        assert_eq!(
            node_count(&green, SyntaxKind::RuleLiteral),
            rule_literals,
            "{source:?}"
        );
        assert_eq!(
            node_count(&green, SyntaxKind::CallTail),
            calls,
            "{source:?}"
        );
        assert_eq!(
            node_count(&green, SyntaxKind::FieldTail),
            fields,
            "{source:?}"
        );
        assert_eq!(node_count(&green, SyntaxKind::Missing), 0, "{source:?}");
    }
}

#[test]
fn l7_expression_keeps_only_adjacent_tilde_quote_reserved() {
    let operators = dynamic_operator_table();
    for source in ["~a", "~ \"x\""] {
        let (green, exit, remainder) =
            run_normalized(source, &operators, 0, LineEntry::InLine, None);
        assert!(exit.is_some(), "{source:?}");
        assert_eq!(remainder, "", "{source:?}");
        assert_eq!(node_count(&green, SyntaxKind::RuleLiteral), 0, "{source:?}");
        assert_eq!(
            node_count(&green, SyntaxKind::PrefixOperatorUse),
            1,
            "{source:?}"
        );
    }
    let (green, exit, remainder) = run_normalized("~\"x\"", &operators, 0, LineEntry::InLine, None);
    assert!(exit.is_some());
    assert_eq!(remainder, "");
    assert_eq!(node_count(&green, SyntaxKind::RuleLiteral), 1);
    assert_eq!(node_count(&green, SyntaxKind::PrefixOperatorUse), 0);
}

#[test]
fn l7_expression_string_interpolation_admits_nested_string_statements() {
    let source = "\"outer%{ \"inner%{x}\" }tail\"";
    let operators = OperatorTable::empty();
    let (green, exit, remainder) = run_normalized(source, &operators, 200, LineEntry::InLine, None);
    assert!(exit.is_some());
    assert_eq!(remainder, "");
    assert_eq!(green.to_string(), source);
    assert_eq!(node_count(&green, SyntaxKind::StringLiteral), 2);
    assert_eq!(node_count(&green, SyntaxKind::StringInterpolation), 2);
    assert_eq!(node_count(&green, SyntaxKind::Statement), 2);
    assert_eq!(node_count(&green, SyntaxKind::Missing), 0);
    assert_eq!(node_count(&green, SyntaxKind::Error), 0);
}

#[test]
fn l7_expression_string_routes_preserve_multiline_and_fence_handoffs() {
    let operators = OperatorTable::empty();
    for source in [
        "\"a\nb\"",
        "\"a\r\nb\"",
        "\"\"\"a\nb\"\"\"",
        "\"\"\"a\r\nb\"\"\"",
    ] {
        let (green, exit, remainder) =
            run_normalized(source, &operators, 0, LineEntry::InLine, None);
        assert!(exit.is_some(), "{source:?}");
        assert_eq!(remainder, "", "{source:?}");
        assert_eq!(green.to_string(), source, "{source:?}");
        assert_eq!(
            node_count(&green, SyntaxKind::StringLiteral),
            1,
            "{source:?}"
        );
        assert_eq!(node_count(&green, SyntaxKind::Missing), 0, "{source:?}");
    }

    let boundary = active_fence(2);
    for source in ["> > \"a\n> stop\n", "> > \"\"\"a\n> stop\n"] {
        let (green, exit, remainder) = run_normalized(
            source,
            &operators,
            700,
            LineEntry::PhysicalStart,
            Some(&boundary),
        );
        let Some(NormalizedExit::Complete(Err(Either::Left(pending)), LineEntry::PhysicalStart)) =
            exit
        else {
            panic!("String owner must return the exact fence boundary: {source:?}")
        };
        assert!(pending.payload_view().is_boundary(), "{source:?}");
        assert_eq!(remainder, "> stop\n", "{source:?}");
        assert_eq!(
            node_count(&green, SyntaxKind::StringLiteral),
            1,
            "{source:?}"
        );
        assert_eq!(node_count(&green, SyntaxKind::Missing), 1, "{source:?}");
        assert_eq!(
            green.to_string(),
            source.strip_suffix("> stop\n").expect("fence suffix")
        );
    }
}

#[test]
fn literal_quote_openers_classify_one_three_four_and_empty_normal() {
    for (source, expected_text, expected_mode, remainder) in [
        ("\"tail", "\"", StringMode::Normal, "tail"),
        (
            "\"\"\"tail",
            "\"\"\"",
            StringMode::Heredoc { quotes: 3 },
            "tail",
        ),
        (
            "\"\"\"\"tail",
            "\"\"\"\"",
            StringMode::Heredoc { quotes: 4 },
            "tail",
        ),
    ] {
        let ((opener, mode), actual_remainder) = scan_opener(source);
        assert_eq!(token_text(&opener), expected_text, "{source:?}");
        assert_eq!(mode, expected_mode, "{source:?}");
        assert_eq!(actual_remainder, remainder, "{source:?}");
    }

    let ((opener, mode), remainder) = scan_opener("\"\"tail");
    assert_eq!(mode, StringMode::Normal);
    assert_eq!(token_text(&opener), "\"");
    assert_eq!(remainder, "\"tail");
    let (close, remainder) = scan_close(remainder, mode);
    assert_eq!(
        token_text(close.as_ref().expect("empty normal close")),
        "\""
    );
    assert_eq!(remainder, "tail");
}

#[test]
fn heredoc_close_requires_the_exact_whole_quote_run() {
    let mode = StringMode::Heredoc { quotes: 3 };
    for source in ["\"\"tail", "\"\"\"\"tail"] {
        let start = source.as_ptr();
        let (close, remainder) = scan_close(source, mode);
        assert!(close.is_none(), "{source:?}");
        assert_eq!(remainder, source, "{source:?}");
        assert_eq!(remainder.as_ptr(), start, "{source:?}");
    }

    for (source, accepted) in [
        ("\"\"x\"\"\"tail", "\"\"x"),
        ("\"\"\"\"x\"\"\"tail", "\"\"\"\"x"),
    ] {
        let (piece, remainder) = scan_text(source, 0, &fence(FencePrefixPolicy::None), mode);
        let LiteralPiece::Complete(item) = piece else {
            panic!("an exact later close completes the preceding text Item")
        };
        assert_eq!(token_text(&item), accepted, "{source:?}");
        assert_eq!(remainder, "\"\"\"tail", "{source:?}");
        let (close, remainder) = scan_close(remainder, mode);
        assert_eq!(token_text(close.as_ref().expect("exact close")), "\"\"\"");
        assert_eq!(remainder, "tail");
    }
}

#[test]
fn multiline_text_keeps_utf8_crlf_coordinates_and_direct_close_unconsumed() {
    let root = "前🌱α\r\nβ\n```\r\nrest";
    let origin = "前🌱".len();
    let source = &root[origin..];
    let accepted_text = "α\r\nβ\n";
    let boundary = fence(FencePrefixPolicy::None);
    let (piece, remainder) = scan_text(source, origin, &boundary, StringMode::Normal);
    let LiteralPiece::Boundary {
        accepted: Some(accepted),
        pending,
    } = piece
    else {
        panic!("the direct fence close stops literal text")
    };

    assert_eq!(token_text(&accepted), accepted_text);
    assert_eq!(remainder, "```\r\nrest");
    assert_eq!(
        remainder.as_ptr(),
        root[origin + accepted_text.len()..].as_ptr()
    );
    assert_eq!(
        pending,
        expected_pending(remainder, origin + accepted_text.len(), &boundary)
    );
    let (_, pending_boundary) = emit_terminal_leading_text(pending);
    assert!(matches!(
        pending_boundary.kind(),
        Boundary::BorrowedClose(BorrowedTarget::YumarkFence(_))
    ));
}

#[test]
fn prefixed_body_records_one_split_and_prefixed_close_stays_unconsumed() {
    let source = "α\n> >   β\r\n> >   ```\nrest";
    let accepted_text = "α\n> >   β\r\n";
    let boundary = active_fence(2);
    let (piece, remainder) = scan_text(source, 0, &boundary, StringMode::Normal);
    let LiteralPiece::Boundary {
        accepted: Some(accepted),
        pending,
    } = piece
    else {
        panic!("the prefixed close stops literal text")
    };

    assert_eq!(token_text(&accepted), accepted_text);
    assert_eq!(remainder, "> >   ```\nrest");
    assert_eq!(remainder.as_ptr(), source[accepted_text.len()..].as_ptr());
    assert_eq!(
        pending,
        expected_pending(remainder, accepted_text.len(), &boundary)
    );

    let green = emit_literal(accepted, SyntaxKind::StringText);
    assert_eq!(green.to_string(), accepted_text);
    assert_eq!(
        SyntaxNode::new_root(green)
            .descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .map(|token| (token.kind(), token.text().to_owned()))
            .collect::<Vec<_>>(),
        [
            (SyntaxKind::StringText, "α\n".to_owned()),
            (SyntaxKind::YmQuotePrefix, "> > ".to_owned()),
            (SyntaxKind::StringText, "  β\r\n".to_owned()),
        ]
    );
}

#[test]
fn every_quote_transition_returns_the_judged_item_untouched() {
    for (line, depth, expected) in [
        ("> body\nnext", 2, QuoteTransitionKind::Reduced),
        ("> > > body\nnext", 2, QuoteTransitionKind::Greater),
        ("body\nnext", 2, QuoteTransitionKind::NonPrefix),
        (">>>\nnext", 3, QuoteTransitionKind::Explicit),
    ] {
        let source = format!("本文🌱\n{line}");
        let accepted_text = "本文🌱\n";
        let boundary = active_fence(depth);
        let (piece, remainder) = scan_text(&source, 0, &boundary, StringMode::Normal);
        let LiteralPiece::Boundary {
            accepted: Some(accepted),
            pending,
        } = piece
        else {
            panic!("transition returns the completed text Item and pending Item")
        };

        assert_eq!(token_text(&accepted), accepted_text, "{expected:?}");
        assert_eq!(remainder, line, "{expected:?}");
        assert_eq!(remainder.as_ptr(), source[accepted_text.len()..].as_ptr());
        assert_eq!(
            pending,
            expected_pending(remainder, accepted_text.len(), &boundary),
            "{expected:?}"
        );
        let (_, pending_boundary) = emit_terminal_leading_text(pending);
        let Boundary::Stop(StopKind::YumarkFence(transition)) = pending_boundary.kind() else {
            panic!("transition stays a Yumark fence stop")
        };
        assert_eq!(transition.kind, expected);
    }
}

#[test]
fn physical_eof_returns_pending_item_with_or_without_accepted_text() {
    let boundary = active_fence(2);
    let (piece, remainder) = scan_text("", 41, &boundary, StringMode::Normal);
    let LiteralPiece::Boundary {
        accepted: None,
        pending,
    } = piece
    else {
        panic!("empty input returns only EOF")
    };
    assert_eq!(remainder, "");
    assert_eq!(pending, expected_pending("", 41, &boundary));

    let source = "終端🌱";
    let (piece, remainder) = scan_text(source, 41, &boundary, StringMode::Normal);
    let LiteralPiece::Boundary {
        accepted: Some(accepted),
        pending,
    } = piece
    else {
        panic!("accepted text precedes EOF")
    };
    assert_eq!(token_text(&accepted), source);
    assert_eq!(remainder, "");
    assert_eq!(remainder.as_ptr(), source[source.len()..].as_ptr());
    assert_eq!(pending, expected_pending("", 41 + source.len(), &boundary));
}

#[test]
fn string_literal_witness_completes_normal_and_exact_heredoc_before_suffix() {
    let boundary = fence(FencePrefixPolicy::None);
    for (source, expected_tokens, suffix) in [
        (
            "\"α\r\nβ\"tail",
            vec![
                (SyntaxKind::StringStart, "\"".to_owned()),
                (SyntaxKind::StringText, "α\r\nβ".to_owned()),
                (SyntaxKind::StringEnd, "\"".to_owned()),
            ],
            "tail",
        ),
        (
            "\"\"\"α\nβ\"\"\"tail",
            vec![
                (SyntaxKind::StringStart, "\"\"\"".to_owned()),
                (SyntaxKind::StringText, "α\nβ".to_owned()),
                (SyntaxKind::StringEnd, "\"\"\"".to_owned()),
            ],
            "tail",
        ),
    ] {
        let (green, exit, remainder) = run_string(source, 0, &boundary);
        assert_eq!(exit, StringLiteralExit::Complete, "{source:?}");
        assert_eq!(remainder, suffix, "{source:?}");
        assert_eq!(
            remainder.as_ptr(),
            source[source.len() - suffix.len()..].as_ptr()
        );
        assert_eq!(green.to_string(), &source[..source.len() - suffix.len()]);
        assert_eq!(syntax_tokens(&green), expected_tokens, "{source:?}");
        assert_eq!(node_count(&green, SyntaxKind::StringLiteral), 1);
        assert_eq!(node_count(&green, SyntaxKind::Missing), 0);
    }
}

#[test]
fn string_text_boundary_paths_close_with_one_missing_and_preserve_pending_item() {
    for (source, boundary, expected_remainder, expected_text, prefixes) in [
        (
            "\"本文🌱\r\n次\n```\nrest",
            fence(FencePrefixPolicy::None),
            "```\nrest",
            "本文🌱\r\n次\n",
            0,
        ),
        (
            "\"本文\n> > 次\r\n> > ```\nrest",
            active_fence(2),
            "> > ```\nrest",
            "本文\n> > 次\r\n",
            1,
        ),
        (
            "\"本文\n> stop\nrest",
            active_fence(2),
            "> stop\nrest",
            "本文\n",
            0,
        ),
        (
            "\"本文\n> > > stop\nrest",
            active_fence(2),
            "> > > stop\nrest",
            "本文\n",
            0,
        ),
        (
            "\"本文\nstop\nrest",
            active_fence(2),
            "stop\nrest",
            "本文\n",
            0,
        ),
        (
            "\"本文\n>>>\nrest",
            active_fence(3),
            ">>>\nrest",
            "本文\n",
            0,
        ),
        ("\"本文🌱", active_fence(2), "", "本文🌱", 0),
        ("\"", active_fence(2), "", "", 0),
    ] {
        let (green, exit, remainder) = run_string(source, 0, &boundary);
        let StringLiteralExit::Boundary(pending) = exit else {
            panic!("boundary fixture must hand off its pending Item")
        };
        assert_eq!(remainder, expected_remainder, "{source:?}");
        assert_eq!(
            remainder.as_ptr(),
            source[source.len() - remainder.len()..].as_ptr()
        );
        assert_eq!(
            pending,
            expected_pending(remainder, source.len() - remainder.len(), &boundary),
            "{source:?}"
        );
        assert_eq!(node_count(&green, SyntaxKind::Missing), 1, "{source:?}");
        assert_eq!(node_count(&green, SyntaxKind::StringLiteral), 1);
        assert_eq!(node_count(&green, SyntaxKind::StringInterpolation), 0);
        assert_eq!(
            syntax_tokens(&green)
                .iter()
                .filter(|(kind, _)| *kind == SyntaxKind::YmQuotePrefix)
                .count(),
            prefixes,
            "{source:?}"
        );
        assert_eq!(
            SyntaxNode::new_root(green.clone())
                .descendants_with_tokens()
                .filter_map(|element| element.into_token())
                .filter(|token| token.kind() == SyntaxKind::StringText)
                .map(|token| token.text().to_owned())
                .collect::<String>(),
            expected_text.replace("> > ", ""),
            "{source:?}"
        );
    }
}

#[test]
fn simple_escape_scalar_lf_and_crlf_keep_the_selected_item_split() {
    let boundary = active_fence(2);
    for (source, expected_tokens, expected_shape) in [
        (
            "\"\\λ\"tail",
            vec![
                (SyntaxKind::StringStart, "\"".to_owned()),
                (SyntaxKind::StringEscapeLead, "\\".to_owned()),
                (SyntaxKind::StringEscapeSimple, "λ".to_owned()),
                (SyntaxKind::StringEnd, "\"".to_owned()),
            ],
            r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeSimple("λ")),StringEnd("\"")))"#,
        ),
        (
            "\"\\uX\"tail",
            vec![
                (SyntaxKind::StringStart, "\"".to_owned()),
                (SyntaxKind::StringEscapeLead, "\\".to_owned()),
                (SyntaxKind::StringEscapeSimple, "u".to_owned()),
                (SyntaxKind::StringText, "X".to_owned()),
                (SyntaxKind::StringEnd, "\"".to_owned()),
            ],
            r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeSimple("u")),StringText("X"),StringEnd("\"")))"#,
        ),
        (
            "\"\\\n> > x\"tail",
            vec![
                (SyntaxKind::StringStart, "\"".to_owned()),
                (SyntaxKind::StringEscapeLead, "\\".to_owned()),
                (SyntaxKind::StringEscapeSimple, "\n".to_owned()),
                (SyntaxKind::YmQuotePrefix, "> > ".to_owned()),
                (SyntaxKind::StringText, "x".to_owned()),
                (SyntaxKind::StringEnd, "\"".to_owned()),
            ],
            r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeSimple("\n")),YmQuotePrefix("> > "),StringText("x"),StringEnd("\"")))"#,
        ),
        (
            "\"\\\r\n> > x\"tail",
            vec![
                (SyntaxKind::StringStart, "\"".to_owned()),
                (SyntaxKind::StringEscapeLead, "\\".to_owned()),
                (SyntaxKind::StringEscapeSimple, "\r".to_owned()),
                (SyntaxKind::StringText, "\n".to_owned()),
                (SyntaxKind::YmQuotePrefix, "> > ".to_owned()),
                (SyntaxKind::StringText, "x".to_owned()),
                (SyntaxKind::StringEnd, "\"".to_owned()),
            ],
            r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeSimple("\r")),StringText("\n"),YmQuotePrefix("> > "),StringText("x"),StringEnd("\"")))"#,
        ),
    ] {
        let (green, exit, remainder) = run_string(source, 0, &boundary);
        assert_eq!(exit, StringLiteralExit::Complete, "{source:?}");
        assert_eq!(remainder, "tail", "{source:?}");
        assert_eq!(syntax_tokens(&green), expected_tokens, "{source:?}");
        assert_eq!(syntax_shape(&green), expected_shape, "{source:?}");
        assert_eq!(node_count(&green, SyntaxKind::StringEscape), 1);
        assert_eq!(node_count(&green, SyntaxKind::Missing), 0);
    }
}

#[test]
fn an_escaped_quote_never_closes_the_string() {
    let open = fence(FencePrefixPolicy::None);
    for (source, shape) in [
        (
            r#""a\"b""#,
            r#"Root(StringLiteral(StringStart("\""),StringText("a"),StringEscape(StringEscapeLead("\\"),StringEscapeSimple("\"")),StringText("b"),StringEnd("\"")))"#,
        ),
        (
            "\"\\\"\n\"",
            r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeSimple("\"")),StringText("\n"),StringEnd("\"")))"#,
        ),
        (
            r#""\"\"""#,
            r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeSimple("\"")),StringEscape(StringEscapeLead("\\"),StringEscapeSimple("\"")),StringEnd("\"")))"#,
        ),
        // The first quote of a would-be heredoc close is escaped, so the
        // remaining two are text.
        (
            r#""""\""" x""""#,
            r#"Root(StringLiteral(StringStart("\"\"\""),StringEscape(StringEscapeLead("\\"),StringEscapeSimple("\"")),StringText("\"\" x"),StringEnd("\"\"\"")))"#,
        ),
    ] {
        let (green, exit, remainder) = run_string(source, 0, &open);
        assert_eq!(exit, StringLiteralExit::Complete, "{source}");
        assert_eq!(remainder, "", "{source}");
        assert_eq!(syntax_shape(&green), shape, "{source}");
    }

    // Without another quote the string is simply left open.
    let (green, exit, remainder) = run_string(r#""\"tail"#, 0, &open);
    assert!(matches!(exit, StringLiteralExit::Boundary(_)));
    assert_eq!(remainder, "");
    assert_eq!(
        syntax_shape(&green),
        r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeSimple("\"")),StringText("tail"),Missing()))"#
    );
}

#[test]
fn escape_sentinel_keeps_a_boundary_for_the_string_owner() {
    let boundary = active_fence(2);
    let source = "\"\\\n> > ```\nrest";
    let (green, exit, remainder) = run_string(source, 0, &boundary);
    let StringLiteralExit::Boundary(pending) = exit else {
        panic!("escaped LF must hand the close to the string owner")
    };
    assert_eq!(remainder, "> > ```\nrest");
    assert_eq!(
        pending,
        expected_pending(remainder, source.len() - remainder.len(), &boundary)
    );
    assert_eq!(node_count(&green, SyntaxKind::Missing), 1);
    assert_eq!(node_count(&green, SyntaxKind::StringEscape), 1);
    assert!(
        syntax_tokens(&green)
            .iter()
            .all(|(kind, _)| *kind != SyntaxKind::YmQuotePrefix)
    );
    assert_eq!(
        syntax_shape(&green),
        r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeSimple("\n")),Missing()))"#
    );

    let (green, exit, remainder) = run_string("\"\\", 0, &boundary);
    assert!(matches!(exit, StringLiteralExit::Boundary(_)));
    assert_eq!(remainder, "");
    assert_eq!(node_count(&green, SyntaxKind::Missing), 2);
    assert_eq!(
        syntax_shape(&green),
        r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),Missing()),Missing()))"#
    );
}

#[test]
fn escaped_quote_before_a_second_quote_is_string_content() {
    let source = "\"\\\"\"";
    let (green, exit, remainder) = run_string(source, 0, &fence(FencePrefixPolicy::None));
    assert_eq!(exit, StringLiteralExit::Complete);
    assert_eq!(remainder, "");
    assert_eq!(node_count(&green, SyntaxKind::Missing), 0);
    assert_eq!(
        syntax_tokens(&green),
        [
            (SyntaxKind::StringStart, "\"".to_owned()),
            (SyntaxKind::StringEscapeLead, "\\".to_owned()),
            (SyntaxKind::StringEscapeSimple, "\"".to_owned()),
            (SyntaxKind::StringEnd, "\"".to_owned()),
        ]
    );
}

#[test]
fn unicode_escape_valid_empty_and_malformed_end_have_exact_recovery() {
    for (source, missing, errors, expected_tokens, expected_shape) in [
        (
            "\"\\u{1aF}\"tail",
            0,
            Vec::<String>::new(),
            vec![
                (SyntaxKind::StringStart, "\"".to_owned()),
                (SyntaxKind::StringEscapeLead, "\\".to_owned()),
                (SyntaxKind::StringEscapeUnicodeStart, "u{".to_owned()),
                (SyntaxKind::StringEscapeUnicodeHex, "1aF".to_owned()),
                (SyntaxKind::StringEscapeUnicodeEnd, "}".to_owned()),
                (SyntaxKind::StringEnd, "\"".to_owned()),
            ],
            r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),StringEscapeUnicodeHex("1aF"),StringEscapeUnicodeEnd("}")),StringEnd("\"")))"#,
        ),
        (
            "\"\\u{}\"tail",
            1,
            Vec::new(),
            vec![
                (SyntaxKind::StringStart, "\"".to_owned()),
                (SyntaxKind::StringEscapeLead, "\\".to_owned()),
                (SyntaxKind::StringEscapeUnicodeStart, "u{".to_owned()),
                (SyntaxKind::StringEscapeUnicodeEnd, "}".to_owned()),
                (SyntaxKind::StringEnd, "\"".to_owned()),
            ],
            r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),Missing(),StringEscapeUnicodeEnd("}")),StringEnd("\"")))"#,
        ),
        (
            "\"\\u{g!}\"tail",
            0,
            vec!["g!".to_owned()],
            vec![
                (SyntaxKind::StringStart, "\"".to_owned()),
                (SyntaxKind::StringEscapeLead, "\\".to_owned()),
                (SyntaxKind::StringEscapeUnicodeStart, "u{".to_owned()),
                (SyntaxKind::Error, "g!".to_owned()),
                (SyntaxKind::StringEscapeUnicodeEnd, "}".to_owned()),
                (SyntaxKind::StringEnd, "\"".to_owned()),
            ],
            r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),Error("g!"),StringEscapeUnicodeEnd("}")),StringEnd("\"")))"#,
        ),
    ] {
        let (green, exit, remainder) = run_string(source, 0, &fence(FencePrefixPolicy::None));
        assert_eq!(exit, StringLiteralExit::Complete, "{source:?}");
        assert_eq!(remainder, "tail", "{source:?}");
        assert_eq!(
            node_count(&green, SyntaxKind::Missing),
            missing,
            "{source:?}"
        );
        assert_eq!(node_texts(&green, SyntaxKind::Error), errors, "{source:?}");
        assert_eq!(syntax_tokens(&green), expected_tokens, "{source:?}");
        assert_eq!(syntax_shape(&green), expected_shape, "{source:?}");
    }
}

#[test]
fn unicode_terminator_percent_and_eof_sentinels_remain_unconsumed() {
    struct Case {
        source: &'static str,
        remainder: &'static str,
        missing: usize,
        error: Option<&'static str>,
        exit: u8,
        shape: &'static str,
    }
    for case in [
        Case {
            source: "\"\\u{\"tail",
            remainder: "tail",
            missing: 2,
            error: None,
            exit: 0,
            shape: r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),Missing(),Missing()),StringEnd("\"")))"#,
        },
        Case {
            source: "\"\\u{1\"tail",
            remainder: "tail",
            missing: 1,
            error: None,
            exit: 0,
            shape: r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),StringEscapeUnicodeHex("1"),Missing()),StringEnd("\"")))"#,
        },
        Case {
            source: "\"\\u{%fmt",
            remainder: "",
            missing: 4,
            error: None,
            exit: 2,
            shape: r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),Missing(),Missing()),StringInterpolation(StringInterpolationPercent("%"),StringInterpolationFormatText("fmt"),Missing()),Missing()))"#,
        },
        Case {
            source: "\"\\u{1%fmt",
            remainder: "",
            missing: 3,
            error: None,
            exit: 2,
            shape: r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),StringEscapeUnicodeHex("1"),Missing()),StringInterpolation(StringInterpolationPercent("%"),StringInterpolationFormatText("fmt"),Missing()),Missing()))"#,
        },
        Case {
            source: "\"\\u{g\"tail",
            remainder: "tail",
            missing: 1,
            error: Some("g"),
            exit: 0,
            shape: r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),Error("g"),Missing()),StringEnd("\"")))"#,
        },
        Case {
            source: "\"\\u{g%fmt",
            remainder: "",
            missing: 3,
            error: Some("g"),
            exit: 2,
            shape: r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),Error("g"),Missing()),StringInterpolation(StringInterpolationPercent("%"),StringInterpolationFormatText("fmt"),Missing()),Missing()))"#,
        },
        Case {
            source: "\"\\u{",
            remainder: "",
            missing: 3,
            error: None,
            exit: 2,
            shape: r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),Missing(),Missing()),Missing()))"#,
        },
        Case {
            source: "\"\\u{1",
            remainder: "",
            missing: 2,
            error: None,
            exit: 2,
            shape: r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),StringEscapeUnicodeHex("1"),Missing()),Missing()))"#,
        },
        Case {
            source: "\"\\u{g",
            remainder: "",
            missing: 2,
            error: Some("g"),
            exit: 2,
            shape: r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),Error("g"),Missing()),Missing()))"#,
        },
    ] {
        let (green, exit, remainder) = run_string(case.source, 0, &fence(FencePrefixPolicy::None));
        assert_eq!(remainder, case.remainder, "{:?}", case.source);
        assert_eq!(
            node_count(&green, SyntaxKind::Missing),
            case.missing,
            "{:?}",
            case.source
        );
        assert_eq!(
            node_texts(&green, SyntaxKind::Error),
            case.error
                .into_iter()
                .map(str::to_owned)
                .collect::<Vec<_>>(),
            "{:?}",
            case.source
        );
        assert_eq!(syntax_shape(&green), case.shape, "{:?}", case.source);
        match case.exit {
            0 => assert_eq!(exit, StringLiteralExit::Complete, "{:?}", case.source),
            2 => assert!(matches!(exit, StringLiteralExit::Boundary(_))),
            _ => unreachable!(),
        }
    }
}

#[test]
fn multiline_unicode_error_emits_prefix_outside_error_text_and_hands_off_close() {
    let source = "\"\\u{g\n> > h\r\n> > ```\nrest";
    let boundary = active_fence(2);
    let (green, exit, remainder) = run_string(source, 0, &boundary);
    let StringLiteralExit::Boundary(pending) = exit else {
        panic!("malformed unicode must return the fence close")
    };
    assert_eq!(remainder, "> > ```\nrest");
    assert_eq!(
        remainder.as_ptr(),
        source[source.len() - remainder.len()..].as_ptr()
    );
    assert_eq!(
        pending,
        expected_pending(remainder, source.len() - remainder.len(), &boundary)
    );
    assert_eq!(node_count(&green, SyntaxKind::Error), 1);
    assert_eq!(node_texts(&green, SyntaxKind::Error), ["g\n> > h\r\n"]);
    assert_eq!(node_count(&green, SyntaxKind::Missing), 2);
    assert_eq!(
        syntax_tokens(&green),
        [
            (SyntaxKind::StringStart, "\"".to_owned()),
            (SyntaxKind::StringEscapeLead, "\\".to_owned()),
            (SyntaxKind::StringEscapeUnicodeStart, "u{".to_owned()),
            (SyntaxKind::Error, "g\n".to_owned()),
            (SyntaxKind::Error, "> > ".to_owned()),
            (SyntaxKind::Error, "h\r\n".to_owned()),
        ]
    );
    assert_eq!(
        syntax_shape(&green),
        r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),Error("g\n"),Error("> > "),Error("h\r\n"),Missing()),Missing()))"#
    );
}

#[test]
fn percent_after_text_builds_an_empty_interpolation_and_resumes_the_string() {
    let source = "\"α%format {}β\"tail";
    let (green, exit, remainder) = run_string(source, 0, &active_fence(2));
    assert_eq!(exit, StringLiteralExit::Complete);
    assert_eq!(remainder, "tail");
    assert_eq!(node_count(&green, SyntaxKind::Missing), 0);
    assert_eq!(node_count(&green, SyntaxKind::StringInterpolation), 1);
    assert_eq!(node_count(&green, SyntaxKind::StringInterpolationBody), 1);
    assert_eq!(
        syntax_tokens(&green),
        [
            (SyntaxKind::StringStart, "\"".to_owned()),
            (SyntaxKind::StringText, "α".to_owned()),
            (SyntaxKind::StringInterpolationPercent, "%".to_owned()),
            (
                SyntaxKind::StringInterpolationFormatText,
                "format ".to_owned()
            ),
            (SyntaxKind::StringInterpolationOpenBrace, "{".to_owned()),
            (SyntaxKind::StringInterpolationCloseBrace, "}".to_owned()),
            (SyntaxKind::StringText, "β".to_owned()),
            (SyntaxKind::StringEnd, "\"".to_owned()),
        ]
    );
}

#[test]
fn empty_interpolation_has_no_format_item_and_keeps_close_trivia_inside() {
    let source = "\"%{ \t}後\"tail";
    let (green, exit, remainder) = run_string(source, 0, &fence(FencePrefixPolicy::None));
    assert_eq!(exit, StringLiteralExit::Complete);
    assert_eq!(remainder, "tail");
    assert_eq!(
        syntax_shape(&green),
        r#"Root(StringLiteral(StringStart("\""),StringInterpolation(StringInterpolationPercent("%"),StringInterpolationOpenBrace("{"),StringInterpolationBody(),Whitespace(" \t"),StringInterpolationCloseBrace("}")),StringText("後"),StringEnd("\"")))"#
    );
    assert!(
        syntax_tokens(&green)
            .iter()
            .all(|(kind, _)| *kind != SyntaxKind::StringInterpolationFormatText)
    );
}

#[test]
fn interpolation_format_is_raw_through_quote_escape_close_newlines_and_utf8() {
    let source = "\"%fmt\"\\}\r\n🌱{}後\"tail";
    let (green, exit, remainder) = run_string(source, 0, &fence(FencePrefixPolicy::None));
    assert_eq!(exit, StringLiteralExit::Complete);
    assert_eq!(remainder, "tail");
    assert_eq!(
        syntax_tokens(&green),
        [
            (SyntaxKind::StringStart, "\"".to_owned()),
            (SyntaxKind::StringInterpolationPercent, "%".to_owned()),
            (
                SyntaxKind::StringInterpolationFormatText,
                "fmt\"\\}\r\n🌱".to_owned()
            ),
            (SyntaxKind::StringInterpolationOpenBrace, "{".to_owned()),
            (SyntaxKind::StringInterpolationCloseBrace, "}".to_owned()),
            (SyntaxKind::StringText, "後".to_owned()),
            (SyntaxKind::StringEnd, "\"".to_owned()),
        ]
    );
    assert_eq!(node_count(&green, SyntaxKind::StringEscape), 0);
}

#[test]
fn interpolation_missing_open_preserves_eof_or_fence_and_orders_both_missing_nodes() {
    for (source, boundary, expected_remainder, format) in [
        ("\"%書式🌱", active_fence(2), "", "書式🌱"),
        (
            "\"%書式🌱\r\n```\nrest",
            fence(FencePrefixPolicy::None),
            "```\nrest",
            "書式🌱\r\n",
        ),
    ] {
        let (green, exit, remainder) = run_string(source, 0, &boundary);
        let StringLiteralExit::Boundary(pending) = exit else {
            panic!("format sentinel must return the exact pending Item")
        };
        assert_eq!(remainder, expected_remainder, "{source:?}");
        assert_eq!(
            remainder.as_ptr(),
            source[source.len() - remainder.len()..].as_ptr(),
            "{source:?}"
        );
        assert_eq!(
            pending,
            expected_pending(remainder, source.len() - remainder.len(), &boundary),
            "{source:?}"
        );
        assert_eq!(node_count(&green, SyntaxKind::Missing), 2, "{source:?}");
        assert_eq!(
            syntax_shape(&green),
            format!(
                r#"Root(StringLiteral(StringStart("\""),StringInterpolation(StringInterpolationPercent("%"),StringInterpolationFormatText({format:?}),Missing()),Missing()))"#
            ),
            "{source:?}"
        );
    }
}

#[test]
fn interpolation_prefix_belongs_to_percent_format_or_open_item_at_each_site() {
    let boundary = active_fence(2);
    for (source, expected) in [
        (
            "\"前\n> > %{}\"tail",
            vec![
                (SyntaxKind::StringText, "前\n"),
                (SyntaxKind::YmQuotePrefix, "> > "),
                (SyntaxKind::StringInterpolationPercent, "%"),
                (SyntaxKind::StringInterpolationOpenBrace, "{"),
            ],
        ),
        (
            "\"%a\n> > b{}\"tail",
            vec![
                (SyntaxKind::StringInterpolationPercent, "%"),
                (SyntaxKind::StringInterpolationFormatText, "a\n"),
                (SyntaxKind::YmQuotePrefix, "> > "),
                (SyntaxKind::StringInterpolationFormatText, "b"),
                (SyntaxKind::StringInterpolationOpenBrace, "{"),
            ],
        ),
        (
            "\"%a\n> > {}\"tail",
            vec![
                (SyntaxKind::StringInterpolationPercent, "%"),
                (SyntaxKind::StringInterpolationFormatText, "a\n"),
                (SyntaxKind::YmQuotePrefix, "> > "),
                (SyntaxKind::StringInterpolationOpenBrace, "{"),
            ],
        ),
    ] {
        let (green, exit, remainder) = run_string(source, 0, &boundary);
        assert_eq!(exit, StringLiteralExit::Complete, "{source:?}");
        assert_eq!(remainder, "tail", "{source:?}");
        let actual = syntax_tokens(&green)
            .into_iter()
            .filter(|(kind, _)| {
                !matches!(
                    kind,
                    SyntaxKind::StringStart
                        | SyntaxKind::StringInterpolationCloseBrace
                        | SyntaxKind::StringEnd
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(
            actual,
            expected
                .into_iter()
                .map(|(kind, text)| (kind, text.to_owned()))
                .collect::<Vec<_>>(),
            "{source:?}"
        );
    }
}

#[test]
fn raw_backslash_line_in_format_uses_the_shared_fence_transition() {
    for newline in ["\n", "\r\n"] {
        let source = format!("\"%\\{newline}> > 本文{{}}\"tail");
        let boundary = active_fence(2);
        let (green, exit, remainder) = run_string(&source, 0, &boundary);
        assert_eq!(exit, StringLiteralExit::Complete, "{newline:?}");
        assert_eq!(remainder, "tail", "{newline:?}");
        assert_eq!(
            syntax_tokens(&green)
                .into_iter()
                .filter(|(kind, _)| {
                    matches!(
                        kind,
                        SyntaxKind::StringInterpolationFormatText | SyntaxKind::YmQuotePrefix
                    )
                })
                .collect::<Vec<_>>(),
            [
                (
                    SyntaxKind::StringInterpolationFormatText,
                    format!("\\{newline}")
                ),
                (SyntaxKind::YmQuotePrefix, "> > ".to_owned()),
                (SyntaxKind::StringInterpolationFormatText, "本文".to_owned()),
            ],
            "{newline:?}"
        );

        let source = format!("\"%\\{newline}> > ```\nrest");
        let (green, exit, remainder) = run_string(&source, 0, &boundary);
        let StringLiteralExit::Boundary(pending) = exit else {
            panic!("raw backslash EOL must return the strict fence close")
        };
        assert_eq!(remainder, "> > ```\nrest", "{newline:?}");
        assert_eq!(
            pending,
            expected_pending(remainder, source.len() - remainder.len(), &boundary),
            "{newline:?}"
        );
        assert_eq!(node_count(&green, SyntaxKind::Missing), 2);
    }

    for newline in ["\n", "\r\n"] {
        for (line, depth, expected) in [
            ("> body\nnext", 2, QuoteTransitionKind::Reduced),
            ("> > > body\nnext", 2, QuoteTransitionKind::Greater),
            ("body\nnext", 2, QuoteTransitionKind::NonPrefix),
            (">>>\nnext", 3, QuoteTransitionKind::Explicit),
        ] {
            let source = format!("\"%\\{newline}{line}");
            let boundary = active_fence(depth);
            let (green, exit, remainder) = run_string(&source, 0, &boundary);
            let StringLiteralExit::Boundary(pending) = exit else {
                panic!("raw format transition must return {expected:?}")
            };
            assert_eq!(remainder, line, "{newline:?} {expected:?}");
            assert_eq!(
                remainder.as_ptr(),
                source[source.len() - line.len()..].as_ptr(),
                "{newline:?} {expected:?}"
            );
            assert_eq!(
                pending,
                expected_pending(remainder, source.len() - line.len(), &boundary),
                "{newline:?} {expected:?}"
            );
            let (_, pending_boundary) = emit_terminal_leading_text(pending);
            let Boundary::Stop(StopKind::YumarkFence(transition)) = pending_boundary.kind() else {
                panic!("raw format transition remains a Yumark stop")
            };
            assert_eq!(transition.kind, expected, "{newline:?}");
            assert_eq!(node_count(&green, SyntaxKind::Missing), 2);
        }
    }
}

#[test]
fn source_rbrace_after_open_is_raw_text_unless_the_child_returns_it() {
    let source = "\"%{}raw\"tail";
    let operators = OperatorTable::empty();
    let mut recover = Recover::new_for_test(&operators);
    let mut input = source;
    let (opener, mode) = scan_string_opener_witness(chasa_recover::In::new(
        &mut input,
        &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
        (),
    ))
    .expect("string opener");
    let mut builder = GreenNodeBuilder::new();
    builder.start_node(SyntaxKind::Root.into());
    let mut child_called = false;
    let exit = string_literal_witness(
        crate::cursor::SyntaxIn::new(&mut input, &mut recover, &mut builder),
        opener,
        mode,
        1,
        &fence(FencePrefixPolicy::None),
        |mut child| {
            child_called = true;
            let remainder = child
                .token(|lex| Some(lex.remainder()))
                .expect("the child source probe is total");
            assert_eq!(remainder, "}raw\"tail");
            assert_eq!(remainder.as_ptr(), source["\"%{".len()..].as_ptr());
            let close = injected_empty_interpolation_body(child.rb());
            let remainder = child
                .token(|lex| Some(lex.remainder()))
                .expect("the child source probe is total");
            assert_eq!(remainder, "raw\"tail");
            assert_eq!(remainder.as_ptr(), source["\"%{}".len()..].as_ptr());
            close
        },
    );
    builder.finish_node();
    let green = finish_without_recoveries(builder, recover);
    assert!(child_called);
    assert_eq!(exit, StringLiteralExit::Complete);
    assert_eq!(input, "tail");
    let tokens = syntax_tokens(&green);
    assert_eq!(
        tokens
            .iter()
            .filter(|(kind, _)| *kind == SyntaxKind::StringText)
            .map(|(_, text)| text.as_str())
            .collect::<Vec<_>>(),
        ["raw"]
    );
    assert_eq!(
        tokens
            .iter()
            .filter(|(kind, _)| *kind == SyntaxKind::StringInterpolationCloseBrace)
            .map(|(_, text)| text.as_str())
            .collect::<Vec<_>>(),
        ["}"]
    );
}

#[test]
fn structural_item_after_body_prefix_owns_that_prefix() {
    let boundary = active_fence(2);

    let source = "\"α\n> > \\q\"tail";
    let (green, exit, remainder) = run_string(source, 0, &boundary);
    assert_eq!(exit, StringLiteralExit::Complete);
    assert_eq!(remainder, "tail");
    assert_eq!(
        syntax_shape(&green),
        r#"Root(StringLiteral(StringStart("\""),StringText("α\n"),StringEscape(YmQuotePrefix("> > "),StringEscapeLead("\\"),StringEscapeSimple("q")),StringEnd("\"")))"#
    );

    let source = "\"\\u{g\n> > }\"tail";
    let (green, exit, remainder) = run_string(source, 0, &boundary);
    assert_eq!(exit, StringLiteralExit::Complete);
    assert_eq!(remainder, "tail");
    assert_eq!(node_texts(&green, SyntaxKind::Error), ["g\n"]);
    assert_eq!(
        syntax_shape(&green),
        r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),Error("g\n"),YmQuotePrefix("> > "),StringEscapeUnicodeEnd("}")),StringEnd("\"")))"#
    );

    let source = "\"α\n> > %format {}\"tail";
    let (green, exit, remainder) = run_string(source, 0, &boundary);
    assert_eq!(exit, StringLiteralExit::Complete);
    assert_eq!(remainder, "tail");
    assert_eq!(
        syntax_shape(&green),
        r#"Root(StringLiteral(StringStart("\""),StringText("α\n"),StringInterpolation(YmQuotePrefix("> > "),StringInterpolationPercent("%"),StringInterpolationFormatText("format "),StringInterpolationOpenBrace("{"),StringInterpolationBody(),StringInterpolationCloseBrace("}")),StringEnd("\"")))"#
    );

    let source = "\"\\u{g\n> > %format {}\"tail";
    let (green, exit, remainder) = run_string(source, 0, &boundary);
    assert_eq!(exit, StringLiteralExit::Complete);
    assert_eq!(remainder, "tail");
    assert_eq!(node_texts(&green, SyntaxKind::Error), ["g\n"]);
    assert_eq!(
        syntax_shape(&green),
        r#"Root(StringLiteral(StringStart("\""),StringEscape(StringEscapeLead("\\"),StringEscapeUnicodeStart("u{"),Error("g\n"),Missing()),StringInterpolation(YmQuotePrefix("> > "),StringInterpolationPercent("%"),StringInterpolationFormatText("format "),StringInterpolationOpenBrace("{"),StringInterpolationBody(),StringInterpolationCloseBrace("}")),StringEnd("\"")))"#
    );
}

#[test]
fn escaped_lf_and_crlf_preserve_every_fence_transition_item() {
    for newline in ["\n", "\r\n"] {
        for (line, depth, expected) in [
            ("> body\nnext", 2, QuoteTransitionKind::Reduced),
            ("> > > body\nnext", 2, QuoteTransitionKind::Greater),
            ("body\nnext", 2, QuoteTransitionKind::NonPrefix),
            (">>>\nnext", 3, QuoteTransitionKind::Explicit),
        ] {
            let source = format!("\"\\{newline}{line}");
            let boundary = active_fence(depth);
            let (green, exit, remainder) = run_string(&source, 0, &boundary);
            let StringLiteralExit::Boundary(pending) = exit else {
                panic!("escaped {newline:?} must return {expected:?}")
            };
            assert_eq!(remainder, line, "{newline:?} {expected:?}");
            assert_eq!(
                remainder.as_ptr(),
                source[source.len() - line.len()..].as_ptr(),
                "{newline:?} {expected:?}"
            );
            assert_eq!(
                pending,
                expected_pending(remainder, source.len() - line.len(), &boundary),
                "{newline:?} {expected:?}"
            );
            let (_, pending_boundary) = emit_terminal_leading_text(pending);
            let Boundary::Stop(StopKind::YumarkFence(transition)) = pending_boundary.kind() else {
                panic!("escaped transition remains a Yumark stop")
            };
            assert_eq!(transition.kind, expected, "{newline:?}");
            assert_eq!(node_count(&green, SyntaxKind::Missing), 1);
            assert_eq!(node_count(&green, SyntaxKind::StringEscape), 1);
        }
    }
}

#[test]
fn float_literals_have_one_direct_token_in_expression_position() {
    let operators = OperatorTable::empty();
    for source in ["1.5", "0.25", "1e3", "2.5e-3", "1E3"] {
        let (green, exit, remainder) =
            run_normalized(source, &operators, 0, LineEntry::InLine, None);
        assert!(exit.is_some(), "{source:?}");
        assert_eq!(remainder, "", "{source:?}");
        assert_eq!(green.to_string(), source, "{source:?}");

        let root = SyntaxNode::new_root(green);
        let literal = root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::FloatLiteral)
            .expect("FloatLiteral");
        assert_eq!(literal.to_string(), source);
        assert_eq!(
            literal
                .children_with_tokens()
                .map(|element| element.kind())
                .collect::<Vec<_>>(),
            [SyntaxKind::Float]
        );
    }
}

#[test]
fn float_literals_follow_integer_expression_composition() {
    let operators = dynamic_operator_table();
    for (source, floats) in [
        ("1.5 + 2.5", 2),
        ("f 1.5", 1),
        ("f(1.5, 2.5)", 2),
        ("xs[1.5]", 1),
    ] {
        let (green, exit, remainder) =
            run_normalized(source, &operators, 0, LineEntry::InLine, None);
        assert!(exit.is_some(), "{source:?}");
        assert_eq!(remainder, "", "{source:?}");
        assert_eq!(green.to_string(), source, "{source:?}");
        assert_eq!(
            node_count(&green, SyntaxKind::FloatLiteral),
            floats,
            "{source:?}"
        );
        assert_eq!(node_count(&green, SyntaxKind::Error), 0, "{source:?}");
        assert_eq!(node_count(&green, SyntaxKind::Missing), 0, "{source:?}");
    }

    let minus = OperatorTable::from_declarations([OperatorDeclaration::new(
        "-",
        OperatorFixities::new().with_prefix(BindingPower::scalar(70)),
    )])
    .expect("one prefix operator");
    let source = "-2.5";
    let (green, exit, remainder) = run_normalized(source, &minus, 0, LineEntry::InLine, None);
    assert!(exit.is_some());
    assert_eq!(remainder, "");
    assert_eq!(green.to_string(), source);
    assert_eq!(node_count(&green, SyntaxKind::PrefixOperatorUse), 1);
    assert_eq!(node_count(&green, SyntaxKind::FloatLiteral), 1);
    assert_eq!(node_count(&green, SyntaxKind::Error), 0);
    assert_eq!(node_count(&green, SyntaxKind::Missing), 0);
}

fn parse_wp4_source(source: &str) -> GreenNode {
    let source: std::sync::Arc<crate::SourceText> = std::sync::Arc::from(source);
    let header = std::sync::Arc::new(crate::scan_header(source.clone()));
    crate::parse_file(
        source,
        header,
        std::sync::Arc::new(crate::SyntaxEnvironment::empty()),
    )
    .green()
    .clone()
}

#[test]
fn float_boundaries_keep_the_existing_integer_and_tail_csts() {
    for (source, expected) in [
        (
            "0..10",
            r#"Root(OperatorChain(IntegerLiteral(Integer("0"))),Error("."),Error("."),Error("10"))"#,
        ),
        (
            "0..",
            r#"Root(OperatorChain(IntegerLiteral(Integer("0"))),Error("."),Error("."))"#,
        ),
        (
            "0..<10",
            r#"Root(OperatorChain(IntegerLiteral(Integer("0"))),Error("."),Error("."),Error("<"),Error("10"))"#,
        ),
        (
            "1.foo",
            r#"Root(OperatorChain(IntegerLiteral(Integer("1")),FieldTail(Dot("."),Identifier("foo"))))"#,
        ),
        (
            "1.",
            r#"Root(OperatorChain(IntegerLiteral(Integer("1")),FieldTail(Dot("."),Missing())))"#,
        ),
        (
            "1.e3",
            r#"Root(OperatorChain(IntegerLiteral(Integer("1")),FieldTail(Dot("."),Identifier("e3"))))"#,
        ),
        (
            "1e",
            r#"Root(OperatorChain(IntegerLiteral(Integer("1"))),Error("e"))"#,
        ),
        (
            "1e+",
            r#"Root(OperatorChain(IntegerLiteral(Integer("1"))),Error("e"),Error("+"))"#,
        ),
        (
            "1..",
            r#"Root(OperatorChain(IntegerLiteral(Integer("1"))),Error("."),Error("."))"#,
        ),
    ] {
        let green = parse_wp4_source(source);
        assert_eq!(green.to_string(), source, "{source:?}");
        assert_eq!(syntax_shape(&green), expected, "{source:?}");
        assert_eq!(
            node_count(&green, SyntaxKind::FloatLiteral),
            0,
            "{source:?}"
        );
    }
}

#[test]
fn float_spelling_in_pattern_position_keeps_pattern_recovery_without_panicking() {
    let source = "case x:\n    1.5 -> 0";
    let green = parse_wp4_source(source);
    assert_eq!(green.to_string(), source);
    assert_eq!(
        syntax_shape(&green),
        r#"Root(OperatorChain(CaseExpression(CaseKw("case"),CaseScrutinee(OperatorChain(IdentifierExpression(Whitespace(" "),Identifier("x")))),CaseBlock(Colon(":"),Newline("\n"),Whitespace("    "),CaseArm(Pattern(IntegerPattern(Integer("1"))),Missing(),Error("."),OperatorChain(IntegerLiteral(Integer("5"))))))),Whitespace(" "),Error("-"),Error(">"),Error(" "),Error("0"))"#
    );
    assert_eq!(node_count(&green, SyntaxKind::FloatLiteral), 0);
}
