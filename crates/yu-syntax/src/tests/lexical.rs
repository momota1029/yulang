use crate::tests::support::*;
use crate::{
    cursor::recovery::emit::{emit_identifier_core, emit_literal_item, emit_token_item},
    handoff::handoff,
    lexical::{
        current_item::{CurrentPayload, LineEntry, current_item, scan_identifier_item_witness},
        item::{
            BorrowedTarget, Boundary, ForeignSplit, FragmentError, Item, LeadingTrivia, Payload,
            PhysicalLeadingTrivia, StopKind, Token,
        },
        lexer::{
            FencedBlockComment, scan_block_comment_fenced, scan_expression_payload,
            scan_fenced_prior_trivia_part, scan_nud_payload, scan_pattern_nud_payload,
            scan_statement_item, scan_type_nud_payload, source_declaration_head,
        },
        operator_scan::scan_operator_fenced,
        trivia::{
            TriviaObservation, lone_colon_after_fenced_trivia, observe_fenced_trivia,
            observe_fenced_trivia_with_newline,
        },
        yumark::{FenceBoundary, FenceOpener, FencePrefixPolicy, QuoteTransitionKind},
    },
};

#[test]
fn numeric_separators_and_radix_prefixes_are_single_tokens() {
    for source in [
        "my a = 1_000_000",
        "my a = 1_0.5_0",
        "my a = 0xff",
        "my a = 0XFF",
        "my a = 0b1010",
        "my a = 0o17",
    ] {
        let text: std::sync::Arc<crate::SourceText> = std::sync::Arc::from(source);
        let parsed = crate::parse_file(
            text.clone(),
            std::sync::Arc::new(crate::scan_header(text)),
            std::sync::Arc::new(crate::SyntaxEnvironment::empty()),
        );
        assert!(parsed.structural_recoveries().is_empty(), "{source:?}");
        assert_eq!(parsed.green().to_string(), source, "{source:?}");
        let root = SyntaxNode::new_root(parsed.green().clone());
        let numbers: Vec<_> = root
            .descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .filter(|token| matches!(token.kind(), SyntaxKind::Integer | SyntaxKind::Float))
            .collect();
        assert_eq!(numbers.len(), 1, "{source:?}");
        assert_eq!(numbers[0].text(), source.strip_prefix("my a = ").unwrap());
        assert!(
            matches!(numbers[0].kind(), SyntaxKind::Integer | SyntaxKind::Float),
            "{source:?}"
        );
    }
}

#[test]
fn malformed_numeric_forms_round_trip_without_panicking() {
    for source in ["0x", "0xg", "1__0", "_1", "1_", "0b2"] {
        let text: std::sync::Arc<crate::SourceText> = std::sync::Arc::from(source);
        let parsed = crate::parse_file(
            text.clone(),
            std::sync::Arc::new(crate::scan_header(text)),
            std::sync::Arc::new(crate::SyntaxEnvironment::empty()),
        );
        assert_eq!(parsed.green().to_string(), source, "{source:?}");
    }
}

#[test]
fn raw_declaration_head_predicate_matches_identifier_and_sigil_surface() {
    for source in [
        "name", "_name", "name?", "$hidden", "&hidden", "'hidden", "$hidden!",
    ] {
        assert!(source_declaration_head(source), "{source:?}");
    }
    for source in ["", "$", "&", "'", "1name", "=", ";", "}"] {
        assert!(!source_declaration_head(source), "{source:?}");
    }
}

#[test]
fn nonadjacent_or_nonidentifier_apostrophes_keep_unknown_token_recovery() {
    for (source, remainder) in [("'", ""), ("' x", " x"), ("'1", "1")] {
        let operators = OperatorTable::empty();
        let recover = Recover::new_for_test(&operators);
        let mut input = source;
        let mut lexical_view = crate::cursor::LexRecover::new_for_test(recover.operators());
        let mut i: crate::cursor::LexIn = chasa_recover::In::new(&mut input, &mut lexical_view, ());
        let accepted = i
            .token(|lex| scan_expression_payload(lex, OperatorSite::Nud, false, 0, None, 0, 0))
            .expect("the raw NUD scanner retains an invalid apostrophe");
        let CurrentPayload::Token(token) = accepted.payload else {
            panic!("an invalid apostrophe is not an operator")
        };

        assert_eq!(token.kind, TokenKind::Unknown, "{source:?}");
        assert_eq!(&*token.text, "'");
        assert_eq!(input, remainder, "{source:?}");

        let text: std::sync::Arc<crate::SourceText> = std::sync::Arc::from(source);
        let parsed = crate::parse_file(
            text.clone(),
            std::sync::Arc::new(crate::scan_header(text)),
            std::sync::Arc::new(crate::SyntaxEnvironment::empty()),
        );
        assert_eq!(parsed.green().to_string(), source, "{source:?}");
        assert!(
            !parsed.syntax_diagnostics().unwrap().is_empty(),
            "{source:?}"
        );
        let root = SyntaxNode::new_root(parsed.green().clone());
        assert!(
            root.descendants_with_tokens()
                .filter_map(|element| element.into_token())
                .any(|token| token.kind() == SyntaxKind::Error && token.text() == "'"),
            "{source:?}"
        );
        assert!(
            !root
                .descendants_with_tokens()
                .any(|element| element.kind() == SyntaxKind::SigilIdentifier),
            "{source:?}"
        );
    }
}

fn active_fence(depth: usize) -> FenceBoundary {
    FenceBoundary {
        opener: FenceOpener {
            line: 0,
            marker: 0..3,
            marker_width: 3,
        },
        prefix_policy: FencePrefixPolicy::ActivePrefixQuote { depth, base: 0 },
        close_column: 0,
    }
}

fn fenced_boundary_item<'source>(
    root: &'source str,
    item_start: usize,
    fence: &FenceBoundary,
) -> (Item, &'source str) {
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);
    let mut input = &root[item_start..];
    let item_origin = checked_source_coordinate(root, input);
    let mut lexical_view = crate::cursor::LexRecover::new_for_test(recover.operators());
    let mut i: crate::cursor::LexIn = chasa_recover::In::new(&mut input, &mut lexical_view, ());
    let mut leading = Vec::new();
    while let Some(part) = i.token(scan_fenced_prior_trivia_part) {
        leading.push(part);
    }
    let accepted_before_comment = checked_source_coordinate(root, i.remainder()) - item_origin;
    let part_origin = item_origin
        .checked_add(accepted_before_comment)
        .expect("comment coordinate");
    assert_eq!(checked_source_coordinate(root, i.remainder()), part_origin);

    let mut foreign = None;
    let scanned = i
        .token(|comment| scan_block_comment_fenced(comment, part_origin, fence, &mut foreign))
        .expect("fenced block-comment opener");
    let FencedBlockComment::Boundary { accepted, pending } = scanned else {
        panic!("fenced block-comment boundary fixture")
    };
    leading.push(accepted);

    let item = Item::finish(
        PhysicalLeadingTrivia::from_ordinary(LeadingTrivia::ordinary(leading.into_boxed_slice())),
        Payload::Boundary(pending),
        foreign,
        item_origin,
    )
    .expect("one valid whole-item fragment carrier");
    (item, input)
}

fn checked_source_coordinate(root: &str, suffix: &str) -> usize {
    let coordinate = root
        .len()
        .checked_sub(suffix.len())
        .expect("suffix cannot exceed root");
    assert_eq!(root.as_ptr().wrapping_add(coordinate), suffix.as_ptr());
    coordinate
}

fn emit_accepted_literal_item(item: Item, kind: SyntaxKind) -> GreenNode {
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

fn emit_accepted_token_item(item: Item) -> GreenNode {
    let operators = OperatorTable::empty();
    let mut recover = Recover::new_for_test(&operators);
    let mut input = "";
    let mut builder = GreenNodeBuilder::new();
    builder.start_node(SyntaxKind::Root.into());
    let mut i = crate::cursor::SyntaxIn::new(&mut input, &mut recover, &mut builder);
    emit_token_item(&mut i, item);
    builder.finish_node();
    finish_without_recoveries(builder, recover)
}

fn emit_accepted_identifier(item: Item) -> GreenNode {
    let operators = OperatorTable::empty();
    let mut recover = Recover::new_for_test(&operators);
    let mut input = "";
    let mut builder = GreenNodeBuilder::new();
    builder.start_node(SyntaxKind::Root.into());
    let mut i = crate::cursor::SyntaxIn::new(&mut input, &mut recover, &mut builder);
    emit_identifier_core(&mut i, item);
    builder.finish_node();
    finish_without_recoveries(builder, recover)
}

fn emit_accepted_end(item: Item) -> GreenNode {
    let mut builder = GreenNodeBuilder::new();
    builder.start_node(SyntaxKind::Root.into());
    let mut end = crate::handoff::End { item };
    emit_end(&mut builder, &mut end);
    builder.finish_node();
    builder.finish()
}

fn emit_accepted_boundary(item: Item) -> (GreenNode, crate::lexical::item::PendingBoundary) {
    let mut builder = GreenNodeBuilder::new();
    builder.start_node(SyntaxKind::Root.into());
    let boundary = item.emit_terminal_boundary(&mut builder);
    builder.finish_node();
    (builder.finish(), boundary)
}

fn literal_item(text: &str) -> Item {
    Item::plain(
        LeadingTrivia::default(),
        Payload::Token(Token {
            kind: TokenKind::Unknown,
            text: text.into(),
        }),
    )
}

#[test]
fn ordinary_block_comment_scanner_remains_unsplit() {
    let source = "/* outer\n> > inner */name";
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);
    let mut input = source;
    let mut item = scan_statement_item(
        chasa_recover::In::new(
            &mut input,
            &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
            (),
        ),
        0,
        0,
    )
    .expect("ordinary statement item");

    assert_eq!(input, "");
    assert_eq!(
        emit_pending_leading_tokens(&mut item),
        [(
            SyntaxKind::BlockComment,
            "/* outer\n> > inner */".to_owned()
        )]
    );
    assert_eq!(
        item.payload_view().token_kind(),
        Some(TokenKind::Identifier)
    );
    assert_eq!(item.payload_view().spelling(), Some("name"));
}

#[test]
fn current_item_applies_prefix_only_at_a_judged_physical_line() {
    let fence = active_fence(2);
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);

    let source = "> > name";
    let mut input = source;
    let mut item = scan_identifier_item_witness(
        chasa_recover::In::new(
            &mut input,
            &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
            (),
        ),
        40,
        LineEntry::PhysicalStart,
        Some(&fence),
    )
    .expect("a physical-line prefix leaves an identifier payload");
    assert_eq!(item.next_line_entry, LineEntry::InLine);
    assert_eq!(input, "");
    assert_eq!(
        emit_pending_leading_tokens(&mut item.item),
        [(SyntaxKind::YmQuotePrefix, "> > ".to_owned())]
    );
    assert_eq!(item.item.payload_view().spelling(), Some("name"));

    let mut input = source;
    assert!(
        scan_identifier_item_witness(
            chasa_recover::In::new(
                &mut input,
                &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
                ()
            ),
            40,
            LineEntry::InLine,
            Some(&fence),
        )
        .is_none(),
        "an in-line > remains ordinary source rather than a quote prefix"
    );
    assert_eq!(input, source);

    let source = "> > first\r\n> > second";
    let mut input = source;
    let first = scan_identifier_item_witness(
        chasa_recover::In::new(
            &mut input,
            &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
            (),
        ),
        40,
        LineEntry::PhysicalStart,
        Some(&fence),
    )
    .expect("the first fenced line has an identifier");
    assert_eq!(first.next_line_entry, LineEntry::InLine);
    assert_eq!(input, "\r\n> > second");
    let mut second = scan_identifier_item_witness(
        chasa_recover::In::new(
            &mut input,
            &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
            (),
        ),
        40 + "> > first".len(),
        first.next_line_entry,
        Some(&fence),
    )
    .expect("a CRLF starts the next physical line for the same constructor");
    assert_eq!(input, "");
    assert_eq!(
        emit_pending_leading_tokens(&mut second.item),
        [
            (SyntaxKind::Newline, "\r\n".to_owned()),
            (SyntaxKind::YmQuotePrefix, "> > ".to_owned()),
        ]
    );
}

#[test]
fn current_item_leaves_trailing_prefix_horizontal_bytes_as_yulang_whitespace() {
    let fence = active_fence(2);
    let operators = OperatorTable::empty();

    for (source, prefix, whitespace) in [("> >   name", "> > ", "  "), ("> >\t name", "> >\t", " ")]
    {
        let recover = Recover::new_for_test(&operators);
        let mut input = source;
        let mut current = scan_identifier_item_witness(
            chasa_recover::In::new(
                &mut input,
                &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
                (),
            ),
            40,
            LineEntry::PhysicalStart,
            Some(&fence),
        )
        .expect("residual horizontal bytes remain ordinary identifier trivia");

        assert_eq!(input, "");
        assert_eq!(
            emit_pending_leading_tokens(&mut current.item),
            [
                (SyntaxKind::YmQuotePrefix, prefix.to_owned()),
                (SyntaxKind::Whitespace, whitespace.to_owned()),
            ],
            "{source:?}"
        );
        assert_eq!(current.item.payload_view().spelling(), Some("name"));
    }
}

#[test]
fn current_item_owns_one_fenced_block_comment_carrier() {
    let fence = active_fence(2);
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);
    let source = "> > /*x\r\n> > y*/ name";
    let mut input = source;
    let current = scan_identifier_item_witness(
        chasa_recover::In::new(
            &mut input,
            &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
            (),
        ),
        200,
        LineEntry::PhysicalStart,
        Some(&fence),
    )
    .expect("one current Item accepts a fenced multiline comment and payload");
    assert_eq!(input, "");
    let root = SyntaxNode::new_root(emit_accepted_token_item(current.item));
    assert_eq!(
        root.descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .map(|token| (token.kind(), token.text().to_owned()))
            .collect::<Vec<_>>(),
        [
            (SyntaxKind::YmQuotePrefix, "> > ".to_owned()),
            (SyntaxKind::BlockComment, "/*x\r\n".to_owned()),
            (SyntaxKind::YmQuotePrefix, "> > ".to_owned()),
            (SyntaxKind::BlockComment, "y*/".to_owned()),
            (SyntaxKind::Whitespace, " ".to_owned()),
            (SyntaxKind::Identifier, "name".to_owned()),
        ]
    );
}

#[test]
fn ordinary_current_item_keeps_the_existing_plain_scanner_result() {
    let operators = OperatorTable::empty();
    let source = " /* ordinary */\nname";
    let ordinary_recover = Recover::new_for_test(&operators);
    let mut ordinary_input = source;
    let ordinary = scan_statement_item(
        chasa_recover::In::new(
            &mut ordinary_input,
            &mut crate::cursor::LexRecover::new_for_test(ordinary_recover.operators()),
            (),
        ),
        0,
        0,
    )
    .expect("ordinary statement scanner item");

    let normalized_recover = Recover::new_for_test(&operators);
    let mut normalized_input = source;
    let normalized = scan_identifier_item_witness(
        chasa_recover::In::new(
            &mut normalized_input,
            &mut crate::cursor::LexRecover::new_for_test(normalized_recover.operators()),
            (),
        ),
        0,
        LineEntry::InLine,
        None,
    )
    .expect("ordinary normalized current Item");

    assert_eq!(ordinary_input, normalized_input);
    assert_eq!(ordinary, normalized.item);
}

#[test]
fn current_item_stops_at_boundary_without_calling_payload_or_consuming_it() {
    let fence = active_fence(2);
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);
    let source = "> > \n> > ```\nouter";
    let start = source.as_ptr();
    let mut input = source;
    let called = std::cell::Cell::new(false);
    let current = current_item(
        chasa_recover::In::new(
            &mut input,
            &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
            (),
        ),
        80,
        LineEntry::PhysicalStart,
        Some(&fence),
        |_, _, _, _, _| {
            called.set(true);
            None
        },
    )
    .expect("a fence close is an accepted pending boundary Item");

    assert!(!called.get());
    assert_eq!(current.next_line_entry, LineEntry::PhysicalStart);
    assert!(current.item.payload_view().is_boundary());
    assert_eq!(input, "> > ```\nouter");
    assert_eq!(input.as_ptr(), start.wrapping_add("> > \n".len()));
}

#[test]
fn current_item_reports_fenced_eof_as_an_inline_terminal_fact() {
    let fence = active_fence(2);
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);
    let mut input = "";
    let current = current_item(
        chasa_recover::In::new(
            &mut input,
            &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
            (),
        ),
        80,
        LineEntry::InLine,
        Some(&fence),
        |_, _, _, _, _| unreachable!("fenced EOF does not call a payload owner"),
    )
    .expect("fenced EOF is a leading-only pending boundary");
    assert_eq!(current.next_line_entry, LineEntry::InLine);
    assert!(
        current.item.payload_view().is_boundary(),
        "the terminal fact is not ordinary Payload::Eof"
    );
}

#[test]
fn ordinary_current_item_materializes_eof_without_calling_its_payload_owner() {
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);
    let mut input = " \n";
    let current = current_item(
        chasa_recover::In::new(
            &mut input,
            &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
            (),
        ),
        20,
        LineEntry::InLine,
        None,
        |_, _, _, _, _| unreachable!("ordinary EOF belongs to current_item"),
    )
    .expect("ordinary EOF is a complete current Item");

    assert_eq!(input, "");
    assert_eq!(current.next_line_entry, LineEntry::InLine);
    assert!(current.item.payload_view().is_eof());
    assert_eq!(
        current.item.leading_view().indentation_after_newline(),
        Some(0)
    );
}

#[test]
fn normalized_nud_operator_observes_a_fence_without_consuming_its_boundary() {
    let fence = active_fence(2);
    let operators = OperatorTable::from_declarations([
        OperatorDeclaration::new(
            "?",
            OperatorFixities::new().with_prefix(BindingPower::scalar(70)),
        ),
        OperatorDeclaration::new("?", OperatorFixities::new().with_nullfix()),
    ])
    .expect("distinct dynamic operator declarations");
    let recover = Recover::new_for_test(&operators);
    let source = "> > ? \n> > ```\nouter";
    let mut input = source;
    let mut current = current_item(
        chasa_recover::In::new(
            &mut input,
            &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
            (),
        ),
        400,
        LineEntry::PhysicalStart,
        Some(&fence),
        |i, leading, origin, fence, _| scan_nud_payload(i, leading, origin, fence, 0, 0),
    )
    .expect("the normalized NUD payload accepts its current operator");

    assert_eq!(input, " \n> > ```\nouter");
    assert_eq!(current.next_line_entry, LineEntry::InLine);
    assert_eq!(
        current.item.payload_view().operator_use(),
        Some(&OperatorUse::Nullfix)
    );
    assert_eq!(
        emit_pending_leading_tokens(&mut current.item),
        [(SyntaxKind::YmQuotePrefix, "> > ".to_owned())]
    );
}

#[test]
fn numeric_token_boundaries_remain_stable() {
    use TokenKind::{Float, Integer};

    for (source, kind, spelling, remainder) in [
        ("1", Integer, "1", ""),
        ("1.", Integer, "1", "."),
        ("1..2", Integer, "1", "..2"),
        ("1.e3", Integer, "1", ".e3"),
        ("1e", Integer, "1", "e"),
        ("1e+", Integer, "1", "e+"),
        ("0x", Integer, "0", "x"),
        ("0xFF", Integer, "0xFF", ""),
        ("0b2", Integer, "0", "b2"),
        ("1_000", Integer, "1_000", ""),
        ("1__0", Integer, "1", "__0"),
        ("1_", Integer, "1", "_"),
        ("0xF_", Integer, "0xF", "_"),
        ("1.2_3e+4_5", Float, "1.2_3e+4_5", ""),
        ("1.2e+", Float, "1.2", "e+"),
        ("0e2", Float, "0e2", ""),
    ] {
        let operators = OperatorTable::empty();
        let recover = Recover::new_for_test(&operators);
        let mut input = source;
        let current = current_item(
            chasa_recover::In::new(
                &mut input,
                &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
                (),
            ),
            0,
            LineEntry::InLine,
            None,
            |i, leading, origin, fence, _| scan_nud_payload(i, leading, origin, fence, 0, 0),
        )
        .expect("a numeric prefix is one NUD Item");
        assert_eq!(
            current.item.payload_view().token_kind(),
            Some(kind),
            "{source:?}"
        );
        assert_eq!(
            current.item.payload_view().spelling(),
            Some(spelling),
            "{source:?}"
        );
        assert_eq!(input, remainder, "{source:?}");
    }
}

#[test]
fn expression_numeric_scanning_distinguishes_floats_from_integer_boundaries() {
    let operators = OperatorTable::empty();
    for source in ["1.5", "0.25", "1e3", "2.5e-3", "1E3"] {
        let recover = Recover::new_for_test(&operators);
        let mut input = source;
        let current = current_item(
            chasa_recover::In::new(
                &mut input,
                &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
                (),
            ),
            0,
            LineEntry::InLine,
            None,
            |i, leading, origin, fence, _| scan_nud_payload(i, leading, origin, fence, 0, 0),
        )
        .expect("a valid float is one NUD Item");

        assert_eq!(input, "", "{source:?}");
        assert_eq!(
            current.item.payload_view().token_kind(),
            Some(TokenKind::Float),
            "{source:?}"
        );
        assert_eq!(current.item.payload_view().spelling(), Some(source));
    }

    for (source, integer, remainder) in [
        ("0..10", "0", "..10"),
        ("0..", "0", ".."),
        ("0..<10", "0", "..<10"),
        ("1.foo", "1", ".foo"),
        ("1.", "1", "."),
        ("1.e3", "1", ".e3"),
        ("1e", "1", "e"),
        ("1e+", "1", "e+"),
        ("1..", "1", ".."),
    ] {
        let recover = Recover::new_for_test(&operators);
        let mut input = source;
        let current = current_item(
            chasa_recover::In::new(
                &mut input,
                &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
                (),
            ),
            0,
            LineEntry::InLine,
            None,
            |i, leading, origin, fence, _| scan_nud_payload(i, leading, origin, fence, 0, 0),
        )
        .expect("an incomplete float prefix remains an integer Item");

        assert_eq!(input, remainder, "{source:?}");
        assert_eq!(
            current.item.payload_view().token_kind(),
            Some(TokenKind::Integer),
            "{source:?}"
        );
        assert_eq!(current.item.payload_view().spelling(), Some(integer));
    }

    let range_operators = OperatorTable::from_declarations([OperatorDeclaration::new(
        "..",
        OperatorFixities::new().with_infix(BindingPower::scalar(40), BindingPower::new(40, [1])),
    )])
    .expect("one range operator");
    for (source, remainder) in [("..10", "10"), ("..", ""), ("..<10", "<10")] {
        let recover = Recover::new_for_test(&range_operators);
        let mut input = source;
        let current = current_item(
            chasa_recover::In::new(
                &mut input,
                &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
                (),
            ),
            1,
            LineEntry::InLine,
            None,
            |i, leading, origin, fence, _| {
                scan_expression_payload(i, OperatorSite::Led, leading, origin, fence, 0, 0)
            },
        )
        .expect("the declared range operator remains one Item");
        assert!(matches!(
            current.item.payload_view().operator_use(),
            Some(OperatorUse::Infix { .. })
        ));
        assert_eq!(current.item.payload_view().spelling(), Some(".."));
        assert_eq!(input, remainder, "{source:?}");
    }
}

#[test]
fn type_numeric_scanning_does_not_admit_float_tokens() {
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);
    let mut input = "1.5";
    let current = current_item(
        chasa_recover::In::new(
            &mut input,
            &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
            (),
        ),
        0,
        LineEntry::InLine,
        None,
        |i, leading, origin, fence, _| scan_type_nud_payload(i, leading, origin, fence),
    )
    .expect("the existing integer Type primary remains available");

    assert_eq!(
        current.item.payload_view().token_kind(),
        Some(TokenKind::Integer)
    );
    assert_eq!(current.item.payload_view().spelling(), Some("1"));
    assert_eq!(input, ".5");
}

#[test]
fn normalized_type_and_pattern_payloads_reuse_their_exact_raw_vocabularies() {
    let fence = active_fence(2);
    let operators = OperatorTable::empty();

    let type_recover = Recover::new_for_test(&operators);
    let mut type_input = "> > for 'a";
    let mut type_item = current_item(
        chasa_recover::In::new(
            &mut type_input,
            &mut crate::cursor::LexRecover::new_for_test(type_recover.operators()),
            (),
        ),
        500,
        LineEntry::PhysicalStart,
        Some(&fence),
        |i, leading, origin, fence, _| scan_type_nud_payload(i, leading, origin, fence),
    )
    .expect("the normalized Type NUD vocabulary accepts for")
    .item;
    assert_eq!(
        type_item.payload_view().token_kind(),
        Some(TokenKind::Forall)
    );
    assert_eq!(type_input, " 'a");
    assert_eq!(
        emit_pending_leading_tokens(&mut type_item),
        [(SyntaxKind::YmQuotePrefix, "> > ".to_owned())]
    );

    let pattern_recover = Recover::new_for_test(&operators);
    let mut pattern_input = "> > :tag";
    let mut pattern_item = current_item(
        chasa_recover::In::new(
            &mut pattern_input,
            &mut crate::cursor::LexRecover::new_for_test(pattern_recover.operators()),
            (),
        ),
        700,
        LineEntry::PhysicalStart,
        Some(&fence),
        |i, leading, origin, fence, _| {
            scan_pattern_nud_payload(
                i,
                leading,
                origin,
                fence,
                crate::pattern::PATTERN_DEFAULT_STOPS,
            )
        },
    )
    .expect("the normalized Pattern NUD vocabulary accepts a symbol")
    .item;
    assert_eq!(
        pattern_item.payload_view().token_kind(),
        Some(TokenKind::PatternSymbolColon)
    );
    assert_eq!(pattern_input, "tag");
    assert_eq!(
        emit_pending_leading_tokens(&mut pattern_item),
        [(SyntaxKind::YmQuotePrefix, "> > ".to_owned())]
    );
}

#[test]
fn current_item_rolls_back_an_optional_payload_after_tentative_leading_scan() {
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);
    let source = "  name";
    let pointer = source.as_ptr();
    let mut input = source;
    let result = current_item(
        chasa_recover::In::new(
            &mut input,
            &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
            (),
        ),
        0,
        LineEntry::InLine,
        None,
        |mut payload, _, _, _, _| {
            let _ = payload.token(crate::lexical::lexer::scan_identifier)?;
            None
        },
    );
    assert!(result.is_none());
    assert_eq!(input, source);
    assert_eq!(input.as_ptr(), pointer);
}

#[test]
fn fenced_source_observer_skips_prefixes_and_stops_before_outer_boundary() {
    let fence = active_fence(2);
    let visible = observe_fenced_trivia("\r\n> > value", 120, LineEntry::InLine, Some(&fence));
    let TriviaObservation::Visible(visible) = visible else {
        panic!("a same-depth body line stays visible");
    };
    assert_eq!(visible.source, "value");
    assert!(visible.present);
    assert_eq!(visible.indentation, Some(0));

    let visible = observe_fenced_trivia("\r\n> >   value", 120, LineEntry::InLine, Some(&fence));
    let TriviaObservation::Visible(visible) = visible else {
        panic!("residual body indentation stays visible");
    };
    assert_eq!(visible.source, "value");
    assert!(visible.present);
    assert_eq!(visible.indentation, Some(2));
    assert!(lone_colon_after_fenced_trivia(
        "\n> > :",
        120,
        LineEntry::InLine,
        Some(&fence),
    ));

    let source = "\n> > ```\nouter";
    let pointer = source.as_ptr();
    assert!(matches!(
        observe_fenced_trivia(source, 300, LineEntry::InLine, Some(&fence)),
        TriviaObservation::Boundary
    ));
    assert_eq!(source.as_ptr(), pointer);
}

#[test]
fn fenced_source_observer_retains_newline_before_every_terminal_boundary() {
    let fence = active_fence(2);
    let visible =
        observe_fenced_trivia_with_newline("\r\n> > value", 700, LineEntry::InLine, Some(&fence));
    assert!(visible.saw_physical_newline);
    assert!(matches!(visible.observation, TriviaObservation::Visible(_)));

    for source in [
        "\r\n> > ```\r\nouter",
        "\n> outer",
        "\n> > ",
        "/* open\n> > body",
    ] {
        let pointer = source.as_ptr();
        let observed =
            observe_fenced_trivia_with_newline(source, 700, LineEntry::InLine, Some(&fence));
        assert!(observed.saw_physical_newline, "{source:?}");
        assert!(matches!(observed.observation, TriviaObservation::Boundary));
        assert_eq!(source.as_ptr(), pointer, "{source:?}");
        assert!(matches!(
            observe_fenced_trivia(source, 700, LineEntry::InLine, Some(&fence)),
            TriviaObservation::Boundary
        ));
    }

    let source = "";
    let observed = observe_fenced_trivia_with_newline(source, 700, LineEntry::InLine, Some(&fence));
    assert!(!observed.saw_physical_newline);
    assert!(matches!(observed.observation, TriviaObservation::Boundary));
}

#[test]
fn fenced_operator_observation_uses_visible_value_or_boundary_eof_facts() {
    let fence = active_fence(2);
    let operators = OperatorTable::from_declarations([
        OperatorDeclaration::new(
            "?",
            OperatorFixities::new().with_prefix(BindingPower::scalar(70)),
        ),
        OperatorDeclaration::new("?", OperatorFixities::new().with_nullfix()),
        OperatorDeclaration::new(
            "@",
            OperatorFixities::new()
                .with_infix(BindingPower::scalar(40), BindingPower::scalar(40))
                .with_suffix(BindingPower::scalar(70)),
        ),
    ])
    .expect("fenced operator controls use distinct valid declarations");

    for (source, site, expected) in [
        ("? value", OperatorSite::Nud, "prefix"),
        ("? \n> > ```\nouter", OperatorSite::Nud, "nullfix"),
        ("@value", OperatorSite::Led, "infix"),
        ("@ \n> > ```\nouter", OperatorSite::Led, "suffix"),
    ] {
        let mut input = source;
        let recover = Recover::new_for_test(&operators);
        let operator = scan_operator_fenced(
            chasa_recover::In::new(
                &mut input,
                &mut crate::cursor::LexRecover::new_for_test(recover.operators()),
                (),
            ),
            site,
            false,
            0,
            0,
            600,
            Some(&fence),
        )
        .expect("the current operator remains accepted");
        assert_eq!(input, &source[1..]);
        match expected {
            "prefix" => assert!(matches!(operator.use_, OperatorUse::Prefix(_))),
            "nullfix" => assert_eq!(operator.use_, OperatorUse::Nullfix),
            "infix" => assert!(matches!(operator.use_, OperatorUse::Infix { .. })),
            "suffix" => assert!(matches!(operator.use_, OperatorUse::Suffix(_))),
            _ => unreachable!(),
        }
    }
}

#[test]
fn unsplit_literal_item_emits_one_supplied_literal_token() {
    let green = emit_accepted_literal_item(literal_item("α\r\nβ"), SyntaxKind::StringText);
    let root = SyntaxNode::new_root(green);

    assert_eq!(root.to_string(), "α\r\nβ");
    assert_eq!(
        root.descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .map(|token| (token.kind(), token.text().to_owned()))
            .collect::<Vec<_>>(),
        [(SyntaxKind::StringText, "α\r\nβ".to_owned())]
    );
}

#[test]
fn fragmented_literal_item_preserves_source_order_and_quote_prefix_kind() {
    let text = "α\n> > β\r\n> > γ";
    let origin = 17;
    let item = Item::finish(
        PhysicalLeadingTrivia::default(),
        Payload::Token(Token {
            kind: TokenKind::Unknown,
            text: text.into(),
        }),
        Some(vec![
            ForeignSplit::quote_prefix(origin + "α\n".len(), "> > ".len()),
            ForeignSplit::quote_prefix(origin + "α\n> > β\r\n".len(), "> > ".len()),
        ]),
        origin,
    )
    .expect("valid literal carrier");

    let green = emit_accepted_literal_item(item, SyntaxKind::RuleLiteralText);
    let root = SyntaxNode::new_root(green);
    assert_eq!(root.to_string(), text);
    assert_eq!(
        root.descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .map(|token| (token.kind(), token.text().to_owned()))
            .collect::<Vec<_>>(),
        [
            (SyntaxKind::RuleLiteralText, "α\n".to_owned()),
            (SyntaxKind::YmQuotePrefix, "> > ".to_owned()),
            (SyntaxKind::RuleLiteralText, "β\r\n".to_owned()),
            (SyntaxKind::YmQuotePrefix, "> > ".to_owned()),
            (SyntaxKind::RuleLiteralText, "γ".to_owned()),
        ]
    );
}

#[test]
fn standalone_quote_prefix_is_physical_but_grammar_inert() {
    let item = Item::finish(
        physical_leading([
            (TriviaKind::YmQuotePrefix, "> > ".into()),
            (TriviaKind::Newline, "\r\n".into()),
            (TriviaKind::YmQuotePrefix, "> > ".into()),
            (TriviaKind::Whitespace, "  ".into()),
        ]),
        Payload::Token(Token {
            kind: TokenKind::Identifier,
            text: "x".into(),
        }),
        Some(vec![
            ForeignSplit::quote_prefix(0, 4),
            ForeignSplit::quote_prefix(6, 4),
        ]),
        0,
    )
    .expect("physical prefixes have exact matching carrier splits");
    let leading = item.leading_view();

    assert!(leading.has_ordinary_trivia());
    assert!(!leading.is_grammar_empty());
    assert!(!leading.is_adjacent());
    assert!(leading.has_ordinary_newline());
    assert_eq!(leading.indentation_after_newline(), Some(2));
    assert_eq!(leading.remaining_physical_parts(), 4);

    let prefix_only = Item::finish(
        physical_leading([(TriviaKind::YmQuotePrefix, "> ".into())]),
        Payload::Token(Token {
            kind: TokenKind::Identifier,
            text: "x".into(),
        }),
        Some(vec![ForeignSplit::quote_prefix(0, 2)]),
        0,
    )
    .expect("prefix-only leading is carrier-backed");
    let prefix_only = prefix_only.leading_view();
    assert!(!prefix_only.has_ordinary_trivia());
    assert!(prefix_only.is_grammar_empty());
    assert!(prefix_only.is_adjacent());
    assert!(!prefix_only.has_ordinary_newline());
    assert_eq!(prefix_only.indentation_after_newline(), None);
}

#[test]
fn standalone_and_embedded_prefixes_validate_and_emit_exactly_once() {
    let origin = 50;
    let prefix = "> ";
    let whitespace = "  ";
    let comment = "/*a\n> b*/";
    let payload = "name";
    let embedded_offset = origin + prefix.len() + whitespace.len() + "/*a\n".len();
    let physical_length = prefix.len() + whitespace.len() + comment.len() + payload.len();
    let item = Item::finish(
        physical_leading([
            (TriviaKind::YmQuotePrefix, prefix.into()),
            (TriviaKind::Whitespace, whitespace.into()),
            (TriviaKind::BlockComment, comment.into()),
        ]),
        Payload::Token(Token {
            kind: TokenKind::Identifier,
            text: payload.into(),
        }),
        Some(vec![
            ForeignSplit::quote_prefix(origin, prefix.len()),
            ForeignSplit::quote_prefix(embedded_offset, "> ".len()),
        ]),
        origin,
    )
    .expect("standalone and embedded prefixes cover physical parts");
    assert_eq!(
        physical_length,
        prefix.len() + whitespace.len() + comment.len() + payload.len()
    );

    let green = emit_accepted_token_item(item);
    let root = SyntaxNode::new_root(green);
    assert_eq!(
        root.to_string(),
        format!("{prefix}{whitespace}{comment}{payload}")
    );
    assert_eq!(
        root.descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .map(|token| (token.kind(), token.text().to_owned()))
            .collect::<Vec<_>>(),
        [
            (SyntaxKind::YmQuotePrefix, "> ".to_owned()),
            (SyntaxKind::Whitespace, "  ".to_owned()),
            (SyntaxKind::BlockComment, "/*a\n".to_owned()),
            (SyntaxKind::YmQuotePrefix, "> ".to_owned()),
            (SyntaxKind::BlockComment, "b*/".to_owned()),
            (SyntaxKind::Identifier, "name".to_owned()),
        ]
    );
}

#[test]
fn standalone_prefix_requires_one_exact_matching_split() {
    let origin = 7;
    for splits in [
        vec![ForeignSplit::quote_prefix(origin, 1)],
        vec![
            ForeignSplit::quote_prefix(origin, 1),
            ForeignSplit::quote_prefix(origin + 1, 1),
        ],
        vec![ForeignSplit::quote_prefix(origin + 2, 1)],
    ] {
        let result = Item::finish(
            physical_leading([(TriviaKind::YmQuotePrefix, "> ".into())]),
            Payload::Token(Token {
                kind: TokenKind::Identifier,
                text: "x".into(),
            }),
            Some(splits),
            origin,
        );
        assert_eq!(result, Err(FragmentError::ForeignPartMismatch));
    }
}

#[test]
fn embedded_prefix_rejects_non_block_leading_trivia_parts() {
    for (kind, text) in [
        (TriviaKind::Whitespace, "  "),
        (TriviaKind::Newline, "\n"),
        (TriviaKind::LineComment, "// > "),
    ] {
        let result = Item::finish(
            PhysicalLeadingTrivia::from_ordinary(LeadingTrivia::ordinary(
                vec![ordinary_trivia(kind, text)].into_boxed_slice(),
            )),
            Payload::Token(Token {
                kind: TokenKind::Identifier,
                text: "x".into(),
            }),
            Some(vec![ForeignSplit::quote_prefix(0, 1)]),
            0,
        );
        assert_eq!(
            result,
            Err(FragmentError::InvalidForeignPlacement),
            "{kind:?}"
        );
    }
}

#[test]
fn accepted_construction_invariant_failure_cannot_become_nonmatch() {
    fn accepted_path() -> Option<Item> {
        Some(
            Item::finish(
                PhysicalLeadingTrivia::from_ordinary(LeadingTrivia::ordinary(
                    vec![ordinary_trivia(TriviaKind::Whitespace, " ")].into_boxed_slice(),
                )),
                Payload::Token(Token {
                    kind: TokenKind::Identifier,
                    text: "x".into(),
                }),
                Some(vec![ForeignSplit::quote_prefix(0, 1)]),
                0,
            )
            .expect("accepted Item construction invariants are internal failures"),
        )
    }

    assert!(std::panic::catch_unwind(accepted_path).is_err());
}

#[test]
fn fragmented_partial_then_remaining_then_payload_keep_exact_physical_order() {
    let comment = "/*a\n> b*/";
    let payload = "z\n> q";
    let item_origin = 20;
    let payload_origin = item_origin + comment.len() + "\n ".len();
    let mut item = Item::finish(
        PhysicalLeadingTrivia::from_ordinary(LeadingTrivia::ordinary(
            vec![
                ordinary_trivia(TriviaKind::BlockComment, comment),
                ordinary_trivia(TriviaKind::Newline, "\n"),
                ordinary_trivia(TriviaKind::Whitespace, " "),
            ]
            .into_boxed_slice(),
        )),
        Payload::Token(Token {
            kind: TokenKind::Identifier,
            text: payload.into(),
        }),
        Some(vec![
            ForeignSplit::quote_prefix(item_origin + "/*a\n".len(), 2),
            ForeignSplit::quote_prefix(payload_origin + "z\n".len(), 2),
        ]),
        item_origin,
    )
    .expect("embedded splits belong to the block comment and payload");

    let cut = item
        .leading_view()
        .cut_after_last_ordinary_newline()
        .expect("one standalone newline part");
    let mut builder = GreenNodeBuilder::new();
    builder.start_node(SyntaxKind::Root.into());
    item.emit_leading_prefix_with(&mut builder, cut, |_, _| {});
    assert_eq!(item.leading_view().remaining_physical_parts(), 1);
    item.emit_all_remaining_leading(&mut builder);
    item.emit_payload(&mut builder, SyntaxKind::Identifier);
    builder.finish_node();

    let root = SyntaxNode::new_root(builder.finish());
    assert_eq!(root.to_string(), format!("{comment}\n {payload}"));
    assert_eq!(
        root.descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .map(|token| (token.kind(), token.text().to_owned()))
            .collect::<Vec<_>>(),
        [
            (SyntaxKind::BlockComment, "/*a\n".to_owned()),
            (SyntaxKind::YmQuotePrefix, "> ".to_owned()),
            (SyntaxKind::BlockComment, "b*/".to_owned()),
            (SyntaxKind::Newline, "\n".to_owned()),
            (SyntaxKind::Whitespace, " ".to_owned()),
            (SyntaxKind::Identifier, "z\n".to_owned()),
            (SyntaxKind::YmQuotePrefix, "> ".to_owned()),
            (SyntaxKind::Identifier, "q".to_owned()),
        ]
    );
}

#[test]
fn accepted_core_emitter_splits_prefixes_inside_payload_text() {
    let origin = 31;
    let text = "name\n> tail";
    let item = Item::finish(
        PhysicalLeadingTrivia::default(),
        Payload::Token(Token {
            kind: TokenKind::Identifier,
            text: text.into(),
        }),
        Some(vec![ForeignSplit::quote_prefix(
            origin + "name\n".len(),
            "> ".len(),
        )]),
        origin,
    )
    .expect("embedded payload prefix stays valid");

    let green = emit_accepted_identifier(item);
    let root = SyntaxNode::new_root(green);
    assert_eq!(root.to_string(), text);
    assert_eq!(
        root.descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .map(|token| (token.kind(), token.text().to_owned()))
            .collect::<Vec<_>>(),
        [
            (SyntaxKind::Identifier, "name\n".to_owned()),
            (SyntaxKind::YmQuotePrefix, "> ".to_owned()),
            (SyntaxKind::Identifier, "tail".to_owned()),
        ]
    );
}

#[test]
fn leading_only_end_emits_standalone_prefix_once() {
    let origin = 9;
    let item = Item::finish(
        physical_leading([
            (TriviaKind::YmQuotePrefix, "> ".into()),
            (TriviaKind::Newline, "\n".into()),
        ]),
        Payload::Eof,
        Some(vec![ForeignSplit::quote_prefix(origin, 2)]),
        origin,
    )
    .expect("leading-only prefix covers its physical part");

    let green = emit_accepted_end(item);
    let root = SyntaxNode::new_root(green);
    assert_eq!(root.to_string(), "> \n");
    assert_eq!(
        root.descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .map(|token| (token.kind(), token.text().to_owned()))
            .collect::<Vec<_>>(),
        [
            (SyntaxKind::YmQuotePrefix, "> ".to_owned()),
            (SyntaxKind::Newline, "\n".to_owned()),
        ]
    );
}

#[test]
fn fenced_comment_uses_one_whole_item_carrier_and_one_builder() {
    let root = "文書🌱  \n/*α\r\n> > β\n> stop\n";
    let item_start = "文書🌱".len();
    let (item, remainder) = fenced_boundary_item(root, item_start, &active_fence(2));
    let accepted = "  \n/*α\r\n> > β\n";

    assert_eq!(remainder, "> stop\n");
    assert_eq!(
        remainder.as_ptr(),
        root[item_start + accepted.len()..].as_ptr()
    );
    let (green, _) = emit_accepted_boundary(item);
    assert_eq!(green.to_string(), accepted);
    assert_eq!(
        SyntaxNode::new_root(green)
            .descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .map(|token| (token.kind(), token.text().to_owned()))
            .collect::<Vec<_>>(),
        [
            (SyntaxKind::Whitespace, "  ".to_owned()),
            (SyntaxKind::Newline, "\n".to_owned()),
            (SyntaxKind::BlockComment, "/*α\r\n".to_owned()),
            (SyntaxKind::YmQuotePrefix, "> > ".to_owned()),
            (SyntaxKind::BlockComment, "β\n".to_owned()),
        ]
    );
}

#[test]
fn fenced_comment_borrows_close_before_consuming_its_prefix() {
    let source = "/* outer\n> > body\r\n> >   ``` \t\r\nfollowing";
    let accepted = "/* outer\n> > body\r\n";
    let close = "> >   ``` \t\r\nfollowing";
    let (item, remainder) = fenced_boundary_item(source, 0, &active_fence(2));

    assert_eq!(remainder, close);
    assert_eq!(remainder.as_ptr(), source[accepted.len()..].as_ptr());
    let (green, pending) = emit_accepted_boundary(item);
    assert_eq!(green.to_string(), accepted);
    assert_eq!(
        pending.inspected(),
        &(accepted.len()..accepted.len() + "> >   ``` \t\r\n".len())
    );
    let Boundary::BorrowedClose(BorrowedTarget::YumarkFence(facts)) = pending.kind() else {
        panic!("legal close must be borrowed")
    };
    let prefix = facts.prefix.as_ref().expect("close prefix facts");
    assert_eq!(
        &source[prefix.extent.clone()],
        "> >   ",
        "close prefix is inspected but never recorded or consumed"
    );
    assert_eq!(&source[facts.marker.clone()], "```");
}

#[test]
fn fenced_comment_segments_only_one_post_marker_horizontal_byte_as_prefix() {
    let source = "/* outer\n> >   body */tail";
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);
    let mut input = source;
    let mut foreign = None;
    let mut lexical_view = crate::cursor::LexRecover::new_for_test(recover.operators());
    let mut i: crate::cursor::LexIn = chasa_recover::In::new(&mut input, &mut lexical_view, ());
    let outcome = i
        .token(|comment| scan_block_comment_fenced(comment, 0, &active_fence(2), &mut foreign))
        .expect("complete fenced block comment");
    let FencedBlockComment::Complete(comment) = outcome else {
        panic!("balanced comment completes before its ordinary tail")
    };

    assert_eq!(input, "tail");
    assert_eq!(
        foreign,
        Some(vec![ForeignSplit::quote_prefix(
            "/* outer\n".len(),
            "> > ".len(),
        )])
    );
    let item = Item::finish(
        PhysicalLeadingTrivia::from_ordinary(LeadingTrivia::ordinary(
            vec![comment].into_boxed_slice(),
        )),
        Payload::Eof,
        foreign,
        0,
    )
    .expect("the segmented comment owns one exact prefix split");
    let root = SyntaxNode::new_root(emit_accepted_end(item));
    assert_eq!(root.to_string(), "/* outer\n> >   body */");
    assert_eq!(
        root.descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .map(|token| (token.kind(), token.text().to_owned()))
            .collect::<Vec<_>>(),
        [
            (SyntaxKind::BlockComment, "/* outer\n".to_owned()),
            (SyntaxKind::YmQuotePrefix, "> > ".to_owned()),
            (SyntaxKind::BlockComment, "  body */".to_owned()),
        ]
    );
}

#[test]
fn fenced_comment_handoff_moves_the_complete_boundary_item_unchanged() {
    let root = "文書🌱  \n/* outer\n> > body\r\n> > ``` \t\r\nfollowing";
    let item_start = "文書🌱".len();
    let live_suffix = "> > ``` \t\r\nfollowing";
    let (item, remainder) = fenced_boundary_item(root, item_start, &active_fence(2));
    let (expected, expected_remainder) = fenced_boundary_item(root, item_start, &active_fence(2));

    assert_eq!(handoff(item), Err(Either::Left(expected)));
    assert_eq!(remainder, live_suffix);
    assert_eq!(expected_remainder, live_suffix);
    assert_eq!(
        remainder.as_ptr(),
        root[root.len() - live_suffix.len()..].as_ptr()
    );
}

#[test]
fn fenced_comment_returns_each_quote_transition_untouched() {
    for (line, depth, expected) in [
        ("> body\nnext", 2, QuoteTransitionKind::Reduced),
        ("> > > body\nnext", 2, QuoteTransitionKind::Greater),
        ("body\nnext", 2, QuoteTransitionKind::NonPrefix),
        (">>>\nnext", 3, QuoteTransitionKind::Explicit),
    ] {
        let source = format!("/* open\n{line}");
        let accepted = "/* open\n";
        let boundary_offset = accepted.len();
        let (item, remainder) = fenced_boundary_item(&source, 0, &active_fence(depth));

        assert_eq!(remainder, line, "{expected:?}");
        assert_eq!(remainder.as_ptr(), source[boundary_offset..].as_ptr());
        let (green, pending) = emit_accepted_boundary(item);
        assert_eq!(green.to_string(), accepted);
        let line_extent = line.find('\n').map_or(line.len(), |lf| lf + 1);
        assert_eq!(
            pending.inspected(),
            &(boundary_offset..boundary_offset + line_extent)
        );
        let Boundary::Stop(StopKind::YumarkFence(transition)) = pending.kind() else {
            panic!("transition must stop the cell")
        };
        assert_eq!(transition.kind, expected);
        assert_eq!(transition.line, boundary_offset);
    }
}

#[test]
fn fenced_comment_returns_physical_eof_with_partial_trivia() {
    let source = "/* open\n> > body";
    let (item, remainder) = fenced_boundary_item(source, 0, &active_fence(2));

    assert_eq!(remainder, "");
    assert_eq!(remainder.as_ptr(), source[source.len()..].as_ptr());
    let (green, pending) = emit_accepted_boundary(item);
    assert_eq!(green.to_string(), source);
    assert_eq!(pending.coordinate(), source.len());
    assert_eq!(pending.inspected(), &(source.len()..source.len()));
    assert_eq!(pending.kind(), &Boundary::EofAfterTrivia);
}

#[test]
fn fenced_comment_crlf_utf8_offsets_record_one_split_per_prefix() {
    let root = "外🌱/*α\r\n \t>\t>β\r\n> > γ\r\n> stop";
    let item_start = "外🌱".len();
    let accepted = "/*α\r\n \t>\t>β\r\n> > γ\r\n";
    let (item, remainder) = fenced_boundary_item(root, item_start, &active_fence(2));

    assert_eq!(remainder, "> stop");
    assert_eq!(
        remainder.as_ptr(),
        root[item_start + accepted.len()..].as_ptr()
    );
    let (green, _) = emit_accepted_boundary(item);
    assert_eq!(green.to_string(), accepted);
    assert_eq!(
        SyntaxNode::new_root(green)
            .descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .filter(|token| token.kind() == SyntaxKind::YmQuotePrefix)
            .map(|token| token.text().to_owned())
            .collect::<Vec<_>>(),
        [" \t>\t>".to_owned(), "> > ".to_owned()]
    );
}

#[test]
fn fenced_comment_keeps_nested_depth_across_prefixes_until_boundary() {
    let source = "/* outer\n> > /* inner\n> > */ outer\n> > ```\nrest";
    let accepted = "/* outer\n> > /* inner\n> > */ outer\n";
    let (item, remainder) = fenced_boundary_item(source, 0, &active_fence(2));

    assert_eq!(remainder, "> > ```\nrest");
    assert_eq!(remainder.as_ptr(), source[accepted.len()..].as_ptr());
    let (green, pending) = emit_accepted_boundary(item);
    assert_eq!(green.to_string(), accepted);
    assert!(matches!(
        pending.kind(),
        Boundary::BorrowedClose(BorrowedTarget::YumarkFence(_))
    ));
}

#[test]
fn fenced_comment_nonmatch_restores_source_and_preserves_sentinel_splits() {
    let source = "/x";
    let pointer = source.as_ptr();
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);
    let mut input = source;
    let sentinel = ForeignSplit::quote_prefix(900, 1);
    let mut foreign = Some(vec![sentinel]);
    let mut lexical_view = crate::cursor::LexRecover::new_for_test(recover.operators());
    let mut i: crate::cursor::LexIn = chasa_recover::In::new(&mut input, &mut lexical_view, ());
    let result =
        i.token(|comment| scan_block_comment_fenced(comment, 0, &active_fence(2), &mut foreign));

    assert_eq!(result, None);
    assert_eq!(input, source);
    assert_eq!(input.as_ptr(), pointer);
    assert_eq!(foreign, Some(vec![sentinel]));
}

#[test]
fn fenced_comment_can_complete_only_at_zero_nested_depth() {
    let source = "/* outer\n> > /* inner */ outer */tail";
    let operators = OperatorTable::empty();
    let recover = Recover::new_for_test(&operators);
    let mut input = source;
    let mut foreign = None;
    let mut lexical_view = crate::cursor::LexRecover::new_for_test(recover.operators());
    let mut i: crate::cursor::LexIn = chasa_recover::In::new(&mut input, &mut lexical_view, ());
    let outcome = i
        .token(|comment| scan_block_comment_fenced(comment, 0, &active_fence(2), &mut foreign))
        .expect("complete fenced block comment");

    let FencedBlockComment::Complete(comment) = outcome else {
        panic!("balanced nesting must complete before ordinary tail source")
    };
    assert_eq!(input, "tail");
    assert_eq!(
        foreign,
        Some(vec![ForeignSplit::quote_prefix(
            "/* outer\n".len(),
            "> > ".len(),
        )])
    );
    let item = Item::finish(
        PhysicalLeadingTrivia::from_ordinary(LeadingTrivia::ordinary(
            vec![comment].into_boxed_slice(),
        )),
        Payload::Eof,
        foreign,
        0,
    )
    .expect("embedded prefix belongs to the accepted block-comment part");
    assert_eq!(
        SyntaxNode::new_root(emit_accepted_end(item)).to_string(),
        "/* outer\n> > /* inner */ outer */"
    );
}

#[test]
fn caller_owned_builder_finishes_after_source_drops() {
    let operators = OperatorTable::empty();
    let mut recover = Recover::new_for_test(&operators);
    let mut builder = GreenNodeBuilder::new();
    builder.start_node(SyntaxKind::Root.into());
    let mut exit = {
        let source = String::from("  αβ  ");
        let mut input = source.as_str();
        expr(crate::cursor::SyntaxIn::new(
            &mut input,
            &mut recover,
            &mut builder,
        ))
    };
    let Some(Err(Either::Right(end))) = &mut exit else {
        panic!("the core expression must return EOF trivia to its outer owner")
    };
    emit_end(&mut builder, end);
    builder.finish_node();
    let green = finish_without_recoveries(builder, recover);
    assert_eq!(green.to_string(), "  αβ  ");
    let root = SyntaxNode::new_root(green);
    assert_eq!(root.kind(), SyntaxKind::Root);
    assert!(
        root.descendants()
            .any(|node| node.kind() == SyntaxKind::IdentifierExpression)
    );
}

#[test]
fn post_core_newline_identifier_is_owned_unemitted_handoff() {
    let (green, exit) = run("a\nβ");
    assert_eq!(green.to_string(), "a");
    let Some(Err(Either::Left(mut item))) = exit else {
        panic!("the next item is handed to the enclosing owner")
    };
    assert_eq!(
        emit_pending_leading_tokens(&mut item),
        [(SyntaxKind::Newline, "\n".to_owned())]
    );
    assert_eq!(
        item.payload_view().token_kind(),
        Some(TokenKind::Identifier)
    );
    assert_eq!(item.payload_view().spelling(), Some("β"));
}

#[test]
fn handoff_owns_maximal_comment_trivia_without_source_borrow() {
    for (source, comment) in [
        ("a /*c*/]", "/*c*/"),
        (
            "a /* outer /* inner */ outer */]",
            "/* outer /* inner */ outer */",
        ),
    ] {
        let (green, exit) = run(source);
        assert_eq!(green.to_string(), "a");
        let Some(Err(Either::Left(mut item))) = exit else {
            panic!("the next item is handed to the enclosing owner")
        };
        assert_eq!(
            emit_pending_leading_tokens(&mut item),
            [
                (SyntaxKind::Whitespace, " ".to_owned()),
                (SyntaxKind::BlockComment, comment.to_owned()),
            ]
        );
        assert_eq!(item.payload_view().token_kind(), Some(TokenKind::RBracket));
        assert_eq!(item.payload_view().spelling(), Some("]"));
    }
}

#[test]
fn comment_trivia_separates_ml_arguments() {
    for source in ["a /*c*/β", "a /* outer /* inner */ outer */β"] {
        let (green, exit) = run(source);
        assert_eq!(green.to_string(), source, "{source:?}");
        assert!(matches!(exit, Some(Err(Either::Right(_)))), "{source:?}");

        let root = SyntaxNode::new_root(green);
        assert_eq!(
            root.descendants()
                .filter(|node| node.kind() == SyntaxKind::MlArgument)
                .count(),
            1,
            "{source:?}"
        );
    }
}

#[test]
fn block_comment_internal_newlines_do_not_form_layout_boundaries() {
    let source = "a /* outer\n inner */b";
    let (green, exit) = run(source);
    assert_eq!(green.to_string(), source);
    assert!(matches!(exit, Some(Err(Either::Right(_)))));

    let root = SyntaxNode::new_root(green);
    assert_eq!(
        root.descendants()
            .filter(|node| node.kind() == SyntaxKind::MlArgument)
            .count(),
        1
    );
}

#[test]
fn committed_trivia_keeps_its_lexical_token_kinds() {
    let (green, _) = run("a \t// line\n/* outer /* inner */ outer */");
    assert_eq!(
        SyntaxNode::new_root(green)
            .descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .map(|token| (token.kind(), token.text().to_owned()))
            .collect::<Vec<_>>(),
        [
            (SyntaxKind::Identifier, "a".to_owned()),
            (SyntaxKind::Whitespace, " \t".to_owned()),
            (SyntaxKind::LineComment, "// line".to_owned()),
            (SyntaxKind::Newline, "\n".to_owned()),
            (
                SyntaxKind::BlockComment,
                "/* outer /* inner */ outer */".to_owned(),
            ),
        ]
    );
}

#[test]
fn physical_newlines_are_owned_typed_parts_between_horizontal_runs() {
    let (green, _) = run("a \t\r\n \r\t\n  ");
    assert_eq!(
        SyntaxNode::new_root(green)
            .descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .map(|token| (token.kind(), token.text().to_owned()))
            .collect::<Vec<_>>(),
        [
            (SyntaxKind::Identifier, "a".to_owned()),
            (SyntaxKind::Whitespace, " \t".to_owned()),
            (SyntaxKind::Newline, "\r\n".to_owned()),
            (SyntaxKind::Whitespace, " ".to_owned()),
            (SyntaxKind::Newline, "\r".to_owned()),
            (SyntaxKind::Whitespace, "\t".to_owned()),
            (SyntaxKind::Newline, "\n".to_owned()),
            (SyntaxKind::Whitespace, "  ".to_owned()),
        ]
    );
}

#[test]
fn non_breaking_space_is_an_unknown_handoff_not_trivia() {
    let (green, exit) = run("a\u{a0}β");
    assert_eq!(green.to_string(), "a");
    let Some(Err(Either::Left(item))) = exit else {
        panic!("the non-breaking space is handed to the enclosing owner")
    };
    assert!(item.leading_view().is_grammar_empty());
    assert_eq!(item.payload_view().token_kind(), Some(TokenKind::Unknown));
    assert_eq!(item.payload_view().spelling(), Some("\u{a0}"));
}

#[test]
fn words_match_the_oracle_start_and_suffix_rules() {
    for source in ["_private", "ready?"] {
        let (green, exit) = run(source);
        assert_eq!(green.to_string(), source);
        assert!(matches!(exit, Some(Err(Either::Right(_)))));
    }
}

#[test]
fn decimal_integer_core_keeps_its_direct_tail_chain() {
    let source = "123(a).field::name";
    let (green, exit) = run(source);
    assert_eq!(green.to_string(), source);
    assert!(matches!(exit, Some(Err(Either::Right(_)))));

    let root = SyntaxNode::new_root(green);
    let outer = root
        .children()
        .find(|node| node.kind() == SyntaxKind::OperatorChain)
        .expect("outer expression chain");
    assert_eq!(
        outer.children().map(|node| node.kind()).collect::<Vec<_>>(),
        [
            SyntaxKind::IntegerLiteral,
            SyntaxKind::CallTail,
            SyntaxKind::FieldTail,
            SyntaxKind::PathTail,
        ]
    );
    assert_eq!(
        root.descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .map(|token| (token.kind(), token.text().to_owned()))
            .collect::<Vec<_>>(),
        [
            (SyntaxKind::Integer, "123".to_owned()),
            (SyntaxKind::LParen, "(".to_owned()),
            (SyntaxKind::Identifier, "a".to_owned()),
            (SyntaxKind::RParen, ")".to_owned()),
            (SyntaxKind::Dot, ".".to_owned()),
            (SyntaxKind::Identifier, "field".to_owned()),
            (SyntaxKind::ColonColon, "::".to_owned()),
            (SyntaxKind::Identifier, "name".to_owned()),
        ]
    );
}

fn parse_contextual_word_source(source: &str) -> (crate::ParsedFile, SyntaxNode) {
    use std::sync::Arc;

    let text: Arc<crate::SourceText> = Arc::from(source);
    let parsed = crate::parse_file(
        text.clone(),
        Arc::new(crate::scan_header(text)),
        Arc::new(crate::SyntaxEnvironment::empty()),
    );
    assert_eq!(parsed.green().to_string(), source);
    let root = SyntaxNode::new_root(parsed.green().clone());
    (parsed, root)
}

fn contextual_word_tokens(root: &SyntaxNode, from: usize) -> Vec<(SyntaxKind, String)> {
    root.descendants_with_tokens()
        .filter_map(|element| element.into_token())
        .filter(|token| {
            usize::from(token.text_range().start()) >= from
                && !token.text().is_empty()
                && !token.text().trim().is_empty()
        })
        .map(|token| (token.kind(), token.text().to_owned()))
        .collect()
}

fn assert_contextual_word_tokens(root: &SyntaxNode, from: usize, expected: &[(SyntaxKind, &str)]) {
    let tokens = contextual_word_tokens(root, from);
    assert_eq!(
        tokens
            .iter()
            .map(|(kind, text)| (*kind, text.as_str()))
            .collect::<Vec<_>>(),
        expected,
        "{root}",
    );
}

#[test]
fn contextual_word_boundaries_keep_maximal_identifiers() {
    use crate::SyntaxDiagnosticKind::RawError;
    use SyntaxKind::Identifier;

    for source in [
        "iffy", "if2", "if_", "if型", "if?", "if!", "catch!", "format",
    ] {
        let (parsed, root) = parse_contextual_word_source(source);
        assert_contextual_word_tokens(&root, 0, &[(Identifier, source)]);
        assert_eq!(parsed.syntax_diagnostics().unwrap(), [], "{source}");
    }

    let (parsed, root) = parse_contextual_word_source("if??");
    assert_contextual_word_tokens(&root, 0, &[(Identifier, "if?"), (SyntaxKind::Error, "?")]);
    let diagnostics = parsed.syntax_diagnostics().unwrap();
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(diagnostics[0].identity().kind(), RawError);
    assert_eq!(diagnostics[0].primary(), &(3..4));
}

#[test]
fn contextual_word_boundaries_keep_control_heads_and_recovery() {
    use crate::SyntaxDiagnosticKind::RawError;
    use SyntaxKind::{CaseExpression, ForStatement, IfExpression, IfKw};

    for (source, kind) in [
        ("if(x): y", IfExpression),
        ("if'a: y", IfExpression),
        ("case:\n    _ -> 1", CaseExpression),
        ("for'a in xs {}", ForStatement),
    ] {
        let (parsed, root) = parse_contextual_word_source(source);
        assert!(root.descendants().any(|node| node.kind() == kind), "{root}");
        assert_eq!(parsed.syntax_diagnostics().unwrap(), [], "{source}");
    }

    for source in ["if-y", "if+1"] {
        let (parsed, root) = parse_contextual_word_source(source);
        assert_eq!(contextual_word_tokens(&root, 0)[0], (IfKw, "if".into()));
        assert!(
            parsed
                .syntax_diagnostics()
                .unwrap()
                .iter()
                .any(|diagnostic| {
                    diagnostic.identity().kind() == RawError && diagnostic.primary().start == 2
                }),
            "{source}",
        );
    }
}

#[test]
fn contextual_word_forall_is_reserved_only_at_type_heads() {
    use crate::SyntaxDiagnosticKind::Missing;
    use SyntaxKind::{ForallType, ForallTypeBinder, Identifier};

    for (source, attached) in [
        ("my x: for'a: 'a = y", true),
        ("my x: for 'a: 'a = y", false),
    ] {
        let (parsed, root) = parse_contextual_word_source(source);
        assert!(
            root.descendants().any(|node| node.kind() == ForallType),
            "{root}"
        );
        let diagnostics = parsed.syntax_diagnostics().unwrap();
        if attached {
            assert_eq!(diagnostics.len(), 1);
            assert_eq!(diagnostics[0].identity().kind(), Missing);
            assert_eq!(diagnostics[0].primary(), &(9..9));
            assert!(
                parsed.structural_recoveries()[0]
                    .path()
                    .contains(&ForallTypeBinder)
            );
        } else {
            assert_eq!(diagnostics, [], "{source}");
        }
    }

    for (source, identifiers) in [
        ("my for = for", &["for", "for"][..]),
        ("my x: T for = y", &["x", "T", "for", "y"][..]),
        ("my x: forall = y", &["x", "forall", "y"][..]),
        ("my x: for! = y", &["x", "for!", "y"][..]),
        ("my x: if = y", &["x", "if", "y"][..]),
        ("x.if", &["x", "if"][..]),
    ] {
        let (parsed, root) = parse_contextual_word_source(source);
        let tokens = contextual_word_tokens(&root, 0);
        assert_eq!(
            tokens
                .iter()
                .filter(|(kind, _)| *kind == Identifier)
                .map(|(_, text)| text.as_str())
                .collect::<Vec<_>>(),
            identifiers,
            "{source}",
        );
        assert_eq!(parsed.syntax_diagnostics().unwrap(), [], "{source}");
    }
}

#[test]
fn contextual_word_clauses_keep_their_owner_specific_kinds() {
    use SyntaxKind::{DerivesKw, Identifier, ViaKw};

    let source = "my x = with where derives via";
    let (parsed, root) = parse_contextual_word_source(source);
    assert_contextual_word_tokens(
        &root,
        "my x = ".len(),
        &[
            (Identifier, "with"),
            (Identifier, "where"),
            (Identifier, "derives"),
            (Identifier, "via"),
        ],
    );
    assert_eq!(parsed.syntax_diagnostics().unwrap(), []);

    let source = "type T = Body derives Eq via Instance";
    let (parsed, root) = parse_contextual_word_source(source);
    assert_contextual_word_tokens(
        &root,
        "type T = ".len(),
        &[
            (Identifier, "Body"),
            (DerivesKw, "derives"),
            (Identifier, "Eq"),
            (ViaKw, "via"),
            (Identifier, "Instance"),
        ],
    );
    assert_eq!(parsed.syntax_diagnostics().unwrap(), []);
}

#[test]
fn declaration_handoff_preserves_statement_prefix_operators() {
    for (header, declaration, spelling) in [
        (
            "prefix(not) 8.0.0 = f",
            "act p:\n    our ping: () -> ()",
            "not",
        ),
        ("prefix(assert) 1.0.0 = f", "type a=int", "assert"),
        ("prefix(probe?) 8.0.0 = f", "type a=int\r\n", "probe?"),
        (
            "prefix(probe) 8.0.0 = f\nprefix(probe+) 9.0.0 = g",
            "type a=int",
            "probe+",
        ),
    ] {
        for before in [format!("{header}\n"), format!("{header}\n{declaration}\n")] {
            let source = format!("{before}{spelling} true");
            let (parsed, root) = parse_contextual_word_source(&source);
            assert_eq!(parsed.syntax_diagnostics().unwrap(), [], "{source}");
            let prefix = root
                .descendants()
                .find(|node| node.kind() == SyntaxKind::PrefixOperatorUse)
                .unwrap_or_else(|| panic!("missing prefix use in {source}"));
            assert_eq!(
                usize::from(prefix.text_range().start()),
                before.len(),
                "{source}"
            );
            assert_eq!(prefix.to_string(), spelling, "{source}");
            assert_contextual_word_tokens(
                &root,
                before.len(),
                &[
                    (SyntaxKind::Operator, spelling),
                    (SyntaxKind::Identifier, "true"),
                ],
            );
        }
    }
}

#[test]
fn declaration_handoff_keeps_identifier_boundaries_and_shallow_newlines() {
    let before = "prefix(probe) 8.0.0 = f\ntype a=int\n";
    for (word, gap) in [
        ("probe?", " "),
        ("probex", " "),
        ("probe", "\n"),
        ("other", " "),
    ] {
        let source = format!("{before}{word}{gap}true");
        let (parsed, root) = parse_contextual_word_source(&source);
        assert_eq!(parsed.syntax_diagnostics().unwrap(), [], "{source}");
        assert_contextual_word_tokens(
            &root,
            before.len(),
            &[
                (SyntaxKind::Identifier, word),
                (SyntaxKind::Identifier, "true"),
            ],
        );
    }
}

#[test]
fn declaration_handoff_respects_prefix_call_and_path_boundaries() {
    let before = "prefix(probe) 8.0.0 = f\nnullfix(probe) = n\ntype a=int\n";
    for (expr, expected) in [
        ("probe true", SyntaxKind::PrefixOperatorUse),
        ("probe(true)", SyntaxKind::IdentifierExpression),
        ("probe::name", SyntaxKind::IdentifierExpression),
    ] {
        let source = format!("{before}{expr}");
        let (parsed, root) = parse_contextual_word_source(&source);
        assert_eq!(parsed.syntax_diagnostics().unwrap(), [], "{source}");
        assert!(
            root.descendants()
                .any(|node| node.kind() == expected && node.to_string() == "probe"),
            "{source}"
        );
    }
}

#[test]
fn the_first_statement_uses_its_block_baseline_for_dual_fixity() {
    use SyntaxKind::{BracedStatementBlockExpression, IndentedStatementBlock};
    let header = "prefix(probe) 8.0.0 = f\nnullfix(probe) = n\n";
    for (body, block, operator, statements) in [
        (
            "wrap:\n    probe\n    42",
            IndentedStatementBlock,
            SyntaxKind::NullfixOperatorUse,
            2,
        ),
        (
            "wrap: {\n    probe\n    42\n}",
            BracedStatementBlockExpression,
            SyntaxKind::NullfixOperatorUse,
            2,
        ),
        (
            "wrap:\n    probe -- comment\n    42",
            IndentedStatementBlock,
            SyntaxKind::NullfixOperatorUse,
            2,
        ),
        (
            "wrap:\n    probe\n        42",
            IndentedStatementBlock,
            SyntaxKind::PrefixOperatorUse,
            1,
        ),
        (
            "wrap: {\n    probe\n        42\n}",
            BracedStatementBlockExpression,
            SyntaxKind::PrefixOperatorUse,
            1,
        ),
        (
            "wrap:\n    probe 42",
            IndentedStatementBlock,
            SyntaxKind::PrefixOperatorUse,
            1,
        ),
    ] {
        let source = format!("{header}{body}");
        let (parsed, root) = parse_contextual_word_source(&source);
        assert!(parsed.syntax_diagnostics().unwrap().is_empty(), "{source}");
        let body = root
            .descendants()
            .find(|node| node.kind() == block)
            .unwrap();
        assert_eq!(
            body.children()
                .filter(|node| node.kind() == SyntaxKind::Statement)
                .count(),
            statements,
            "{source}",
        );
        assert!(
            body.descendants()
                .any(|node| node.kind() == operator && node.to_string() == "probe"),
            "{source}"
        );
    }
}

#[test]
fn prefix_only_return_keeps_the_identifier_fallback_for_whole_operands() {
    use SyntaxKind::{IdentifierExpression, PrefixOperatorUse};
    let header = "prefix(return) 8.0.0 = f\n";
    for (body, expected) in [
        ("wrap:\n    return\n    42", IdentifierExpression),
        ("wrap: {\n    return\n    42\n}", IdentifierExpression),
        ("wrap:\n    return\n        42", PrefixOperatorUse),
        ("type x = int\nreturn", IdentifierExpression),
        ("type x = int\nreturn()", PrefixOperatorUse),
        ("type x = int\nreturn ()", PrefixOperatorUse),
        ("return(42)", PrefixOperatorUse),
        ("return:tag", PrefixOperatorUse),
        ("return::name", IdentifierExpression),
    ] {
        let source = format!("{header}{body}");
        let (parsed, root) = parse_contextual_word_source(&source);
        assert!(parsed.syntax_diagnostics().unwrap().is_empty(), "{source}");
        assert!(
            root.descendants()
                .any(|node| node.kind() == expected && node.to_string() == "return"),
            "{source}"
        );
    }
}

#[test]
fn prefix_word_stops_before_its_conditional_companion() {
    use SyntaxKind::{ElseArm, ElsifKw, IdentifierExpression, PrefixOperatorUse};
    let header = "prefix(probe) 8.0.0 = f\n";
    for (body, expected, elsifs, elses) in [
        ("if true: probe else: 0", IdentifierExpression, 0, 1),
        ("if true: probe else 0", IdentifierExpression, 0, 1),
        (
            "if true: probe /* stop */ else: 0",
            IdentifierExpression,
            0,
            1,
        ),
        (
            "if true: probe elsif false: 1 else: 0",
            IdentifierExpression,
            1,
            1,
        ),
        ("if true: probe 7 else: 0", PrefixOperatorUse, 0, 1),
        ("if true: probe elsewhere else: 0", PrefixOperatorUse, 0, 1),
        ("if true: probe else! else: 0", PrefixOperatorUse, 0, 1),
        ("probe else", PrefixOperatorUse, 0, 0),
    ] {
        let source = format!("{header}{body}");
        let (parsed, root) = parse_contextual_word_source(&source);
        assert!(parsed.syntax_diagnostics().unwrap().is_empty(), "{source}");
        assert_eq!(root.to_string(), source);
        assert!(
            root.descendants()
                .any(|node| node.kind() == expected && node.to_string() == "probe"),
            "{source}"
        );
        assert_eq!(
            root.descendants_with_tokens()
                .filter(|item| item.kind() == ElsifKw)
                .count(),
            elsifs,
            "{source}"
        );
        assert_eq!(
            root.descendants()
                .filter(|node| node.kind() == ElseArm)
                .count(),
            elses,
            "{source}"
        );
    }
}

#[test]
fn declaration_handoff_preserves_the_quoted_cell_and_its_close() {
    let operators = OperatorTable::from_declarations([OperatorDeclaration::new(
        "probe+",
        OperatorFixities::new().with_prefix(BindingPower::scalar(70)),
    )])
    .unwrap();
    let before = "> type a=int\r\n> ";
    let body = format!("{before}probe+ true\r\n");
    let source = format!("{body}> ```\nouter");
    let mut remaining = source.as_str();
    let mut output = GreenNodeBuilder::new();
    let (boundary, origin, _) = crate::root_statement::parse_yulang_code_cell(
        source.len(),
        &mut remaining,
        &mut Recover::new_for_test(&operators),
        &mut output,
        0,
        LineEntry::PhysicalStart,
        &active_fence(1),
    );
    assert_eq!(remaining, "> ```\nouter");
    assert_eq!(origin, body.len());
    assert_eq!(boundary.coordinate(), origin);
    let root = SyntaxNode::new_root(output.finish());
    assert_eq!(root.to_string(), body);
    let prefix = root
        .descendants()
        .find(|node| node.kind() == SyntaxKind::PrefixOperatorUse)
        .expect("prefix in quoted cell");
    assert_eq!(prefix.to_string(), "probe+");
    assert_eq!(usize::from(prefix.text_range().start()), before.len());
}

#[test]
fn word_operators_respect_identifier_boundaries_in_nud() {
    use SyntaxKind::{Identifier, Operator};

    let header = "nullfix (probe) = n\nmy x = ";
    for (word, kind) in [
        ("probe", Operator),
        ("probe?", Identifier),
        ("probe!", Identifier),
        ("probex", Identifier),
    ] {
        let source = format!("{header}{word}");
        let (parsed, root) = parse_contextual_word_source(&source);
        assert_contextual_word_tokens(&root, header.len(), &[(kind, word)]);
        assert_eq!(parsed.syntax_diagnostics().unwrap(), [], "{source}");
    }
}

#[test]
fn word_operators_respect_identifier_boundaries_in_led() {
    use SyntaxKind::{Identifier, Operator};

    let header = "infix (and) 5.0.0 5.0.1 = f\nmy x = ";
    for (word, kind) in [
        ("and", Operator),
        ("and?", Identifier),
        ("and!", Identifier),
        ("andy", Identifier),
    ] {
        let source = format!("{header}a {word} b");
        let (parsed, root) = parse_contextual_word_source(&source);
        assert_contextual_word_tokens(
            &root,
            header.len(),
            &[(Identifier, "a"), (kind, word), (Identifier, "b")],
        );
        assert_eq!(parsed.syntax_diagnostics().unwrap(), [], "{source}");
    }
}

#[test]
fn contextual_word_priority_preserves_dynamic_operator_spans_and_handoff() {
    use crate::SyntaxDiagnosticKind::{Missing, RawError};
    use SyntaxKind::{Condition, ElseArm, ElseKw, Error, IfKw, Operator};

    let source = "nullfix (if) = n\nmy x = if?";
    let (parsed, root) = parse_contextual_word_source(source);
    assert_contextual_word_tokens(&root, source.len() - 3, &[(SyntaxKind::Identifier, "if?")]);
    assert_eq!(parsed.syntax_diagnostics().unwrap(), []);

    let source = "nullfix (if+) = n\nif+\nmy x = if+";
    let (parsed, root) = parse_contextual_word_source(source);
    let tokens = contextual_word_tokens(&root, "nullfix (if+) = n\n".len());
    assert_eq!(tokens.first().unwrap(), &(Operator, "if+".into()));
    assert_contextual_word_tokens(&root, source.len() - 3, &[(IfKw, "if"), (Error, "+")]);
    let diagnostics = parsed.syntax_diagnostics().unwrap();
    let plus = source.len() - 1;
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic.identity().kind() == RawError && diagnostic.primary() == &(plus..plus + 1)
    }));
    assert!(
        root.descendants()
            .any(|node| { node.kind() == Condition && node.to_string() == "+" })
    );
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic.identity().kind() == Missing
            && diagnostic.primary() == &(source.len()..source.len())
    }));

    let header = "infix (else) 5.0.0 5.0.1 = f\n";
    let (parsed, root) = parse_contextual_word_source(&format!("{header}if x: y else: z"));
    assert!(root.descendants().any(|node| node.kind() == ElseArm));
    assert!(contextual_word_tokens(&root, header.len()).contains(&(ElseKw, "else".into())));
    assert_eq!(parsed.syntax_diagnostics().unwrap(), []);

    let source = format!("{header}if x: y else!: z");
    let (parsed, root) = parse_contextual_word_source(&source);
    assert!(!root.descendants().any(|node| node.kind() == ElseArm));
    assert_contextual_word_tokens(
        &root,
        source.find("else!").unwrap(),
        &[
            (SyntaxKind::Identifier, "else!"),
            (SyntaxKind::Colon, ":"),
            (SyntaxKind::Identifier, "z"),
        ],
    );
    let arm = root
        .descendants()
        .find(|node| node.kind() == SyntaxKind::IfArm)
        .unwrap();
    assert!(
        arm.descendants()
            .any(|node| { node.kind() == SyntaxKind::MlArgument && node.to_string() == "else!" })
    );
    assert!(arm.descendants().any(|node| {
        node.kind() == SyntaxKind::ColonApplicationTail && node.to_string() == ": z"
    }));
    assert_eq!(parsed.syntax_diagnostics().unwrap(), []);
}
