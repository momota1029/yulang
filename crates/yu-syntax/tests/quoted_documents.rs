use std::sync::Arc;
use yu_syntax::{
    ParsedFile, SourceText, SyntaxEnvironment, SyntaxKind as K, parse_file, scan_header,
};

fn parse(src: &str) -> ParsedFile {
    let source: Arc<SourceText> = Arc::from(src);
    let tree = parse_file(
        source.clone(),
        Arc::new(scan_header(source)),
        Arc::new(SyntaxEnvironment::empty()),
    );
    assert_eq!(tree.source_root().syntax().text().to_string(), src);
    tree
}

#[test]
fn quotes_in_expression_positions() {
    for (src, kind, n) in [
        ("'[]", K::InlineDocumentExpression, 0),
        ("my x = '[あ\n\\eq;です]", K::InlineDocumentExpression, 1),
        ("f '[abc [inside] \\eq;]", K::InlineDocumentExpression, 1),
        ("f('[\\f(\"]\");終])", K::InlineDocumentExpression, 1),
        (
            "my x = '{前\n\\eq;。\n\n\\eq;}",
            K::BlockDocumentExpression,
            2,
        ),
        ("'{\\f(\"}\");}.render", K::BlockDocumentExpression, 1),
    ] {
        let file = parse(src);
        let root = file.source_root();
        let root = root.syntax();
        assert!(file.structural_recoveries().is_empty(), "{src}: {root:#?}");
        let quote = root
            .descendants()
            .find(|node| node.kind() == kind)
            .unwrap_or_else(|| panic!("{src}: {root:#?}"));
        assert_eq!(
            quote
                .descendants()
                .filter(|node| node.kind() == K::YmInlineRef)
                .count(),
            n,
            "{src}: {root:#?}"
        );
    }
}

#[test]
fn quote_delimiter_is_owned_through_eof() {
    for src in ["my x = '[abc\nmy y = 1", "my x = '{abc\nmy y = 1"] {
        let file = parse(src);
        let recovery = file.structural_recoveries();
        assert_eq!(recovery.len(), 1, "{:#?}", file.source_root().syntax());
        assert_eq!(recovery[0].range(), &(src.len()..src.len()));
        assert_eq!(file.syntax_diagnostics().unwrap().len(), 1);
    }
}

#[test]
fn block_syntax_is_not_silently_rendered_as_text() {
    for src in ["'{first\n  - item}", "'{1. item}"] {
        let file = parse(src);
        assert!(file.structural_recoveries().is_empty(), "{src}");
        let root = file.source_root().syntax().clone();
        let item = root
            .descendants()
            .find(|n| n.kind() == K::YmListItem)
            .unwrap_or_else(|| panic!("{root:#?}"));
        assert_eq!(
            item.children()
                .find(|n| n.kind() == K::YmListItemBody)
                .expect("list body")
                .to_string()
                .trim(),
            "item"
        );
    }
    let row = parse("type effects = '[ask]");
    assert!(
        row.source_root()
            .syntax()
            .descendants()
            .all(|node| node.kind() != K::InlineDocumentExpression)
    );
}

#[test]
fn manuscript_owns_the_rest_of_the_file() {
    let body = "本文}\n...\n---\nmy x = 2\n\\word;\n";
    for before in [
        "",
        "my x = 1\n",
        "build()\n",
        "pub infix (..) 4.0.0 4.0.0 = range::inclusive\nsay 42\n",
        "pub infix (..) 4.0.0 4.0.0 = range::inclusive\nif true: 1 else: 2\n",
        "pub infix (..) 4.0.0 4.0.0 = range::inclusive\nour f x = case x: true -> 1, false -> 2\n",
        "pub infix (..) 4.0.0 4.0.0 = range::inclusive\nour f () =\n    42\n",
        "our f () =\n    1\n",
        "use prelude::*\n",
    ] {
        let src = format!("{before}... \t\r\n{body}");
        let file = parse(&src);
        let root = file.source_root();
        let root = root.syntax();
        assert!(file.structural_recoveries().is_empty(), "{src}: {root:#?}");
        let tail = root.last_child().unwrap();
        assert_eq!(tail.kind(), K::Manuscript, "{root:#?}");
        assert_eq!(usize::from(tail.text_range().start()), before.len());
        let doc = tail.last_child().unwrap();
        assert_eq!(doc.kind(), K::YmDoc);
        assert_eq!(doc.text().to_string(), body);
        assert_eq!(
            doc.descendants()
                .filter(|n| n.kind() == K::YmInlineRef)
                .count(),
            1
        );
    }
}

#[test]
fn manuscript_is_only_a_whole_root_line() {
    for src in [
        "  ...\nabc",
        "my x = ...\nabc",
        "... other",
        "....\n",
        "/*\n...\n*/\n1",
        "---\n...\n---\n1",
        "my d = '{x\n...\ny}",
        "my x = {\n...\n}",
    ] {
        let file = parse(src);
        assert!(
            !file
                .source_root()
                .syntax()
                .descendants()
                .any(|n| n.kind() == K::Manuscript),
            "{src}"
        );
    }
}

#[test]
fn math_delimiters_belong_to_expressions_and_executable_documents_only() {
    for (src, inline, display) in [
        ("my v = $x", 0, 0),
        ("my eq = '$f(x)$", 1, 0),
        ("my eq = '$$x &= y \\\r\n &= z$$", 0, 1),
        ("'[価格\\$5。$x$]", 1, 0),
        ("'{左$$x$$右}", 0, 1),
        ("...\n\\my norm x = '$lr(|| \\x ||)$;\n$norm(x)$", 3, 0),
        ("...\n\\my x =\n    42\n\\x;", 0, 0),
        ("---\n$x\n---\nmy y = 1", 0, 0),
    ] {
        let file = parse(src);
        let tree = file.source_root();
        let root = tree.syntax();
        assert!(file.structural_recoveries().is_empty(), "{src}: {root:#?}");
        let count = |k| root.descendants().filter(|n| n.kind() == k).count();
        assert_eq!(count(K::InlineMathExpression), inline, "{root:#?}");
        assert_eq!(count(K::BlockMathExpression), display, "{root:#?}");
    }
}

#[test]
fn unclosed_math_stops_at_its_boundary_and_preserves_the_next_declaration() {
    for (src, boundary) in [
        ("my d = '[前$x]\nmy next = 1", "]"),
        ("my d = '{$$a\nb}\nmy next = 1", "}"),
        ("my d = '{$x\r\n続き}\nmy next = 1", "\r"),
        ("my d = '$x\nmy next = 1", "\n"),
    ] {
        let file = parse(src);
        let tree = file.source_root();
        let root = tree.syntax();
        let at = src.find(boundary).unwrap();
        let recovery = file.structural_recoveries();
        assert_eq!(recovery.len(), 1, "{root:#?}");
        assert_eq!(recovery[0].range(), &(at..at), "{root:#?}");
        assert_eq!(file.syntax_diagnostics().unwrap().len(), 1);
        assert_eq!(
            root.children()
                .filter(|n| n.kind() == K::BindingStatement)
                .count(),
            2,
            "{root:#?}"
        );
    }
}

#[test]
fn braces_after_an_optional_gap_supply_a_block_only_in_executable_documents() {
    for (src, count) in [
        ("...\n\\theorem(ref=\"pyth\"){本文$x$。\n\n\\g{す}}", 2),
        ("'[\\f(42){本文}]", 1),
        ("...\n\\f {本文}", 1),
        ("...\n\\f;{本文}", 0),
        ("---\n\\f{本文}\n---\nmy x = 1", 0),
    ] {
        let file = parse(src);
        let root = file.source_root();
        let root = root.syntax();
        assert!(file.structural_recoveries().is_empty(), "{src}: {root:#?}");
        assert_eq!(
            root.descendants()
                .filter(|n| n.kind() == K::BlockDocumentExpression)
                .count(),
            count,
            "{src}: {root:#?}"
        );
    }
    let src = "...\n\\f{本文";
    let file = parse(src);
    assert_eq!(file.structural_recoveries().len(), 1);
    assert_eq!(
        file.structural_recoveries()[0].range(),
        &(src.len()..src.len())
    );
}

#[test]
fn executable_headings_and_command_documents() {
    for src in [
        "'{# title}",
        "'{前\n  ##:step 小さな数\r\n次}",
        "...\n# 見出し\n",
        "'[[式]:eq[step]]",
        "'{[名]:note{本文}}",
    ] {
        let f = parse(src);
        assert!(
            f.structural_recoveries().is_empty(),
            "{src}: {:#?}",
            f.source_root().syntax()
        );
        let expected = if src.contains('#') {
            K::YmHeading
        } else {
            K::YmInlineApply
        };
        assert!(
            f.source_root()
                .syntax()
                .descendants()
                .any(|n| n.kind() == expected)
        );
    }
    for src in [
        "'{\\ref:;\n次}",
        "'{##: 見出し\n次}",
        "'{[式]:eq[step\n次}",
        "'{[表]:f{未完",
    ] {
        let f = parse(src);
        assert!(!f.structural_recoveries().is_empty(), "{src}");
        if let Some(end) = src.find('\n') {
            assert!(f.structural_recoveries()[0].range().end <= end);
        }
    }
}

#[test]
fn only_separated_line_heads_take_the_rest_as_a_block() {
    let src = "'{\\title: 図$x$\r\n  \\author:\t結城 澪\r\n\\ref:step;の表記}";
    let file = parse(src);
    assert!(
        file.structural_recoveries().is_empty(),
        "{:#?}",
        file.source_root().syntax()
    );
    let cmds: Vec<_> = file
        .source_root()
        .syntax()
        .descendants()
        .filter(|node| node.kind() == K::YmCommand)
        .map(|n| n.to_string())
        .collect();
    assert_eq!(cmds, ["\\title: 図$x$", "  \\author:\t結城 澪"]);
    for src in ["'{\\title: }", "...\n\\title: \t\n次", "'{本文\\title: 後}"] {
        assert!(!parse(src).structural_recoveries().is_empty(), "{src}");
    }
}

#[test]
fn math_accents_are_groups_and_explicit_calls_still_embed_yulang() {
    let file = parse(r"my a = '$hat(x) tilde(y) arrow(v) overline(x+y) underline(x) \hat(2)$");
    let tree = file.source_root();
    let root = tree.syntax();
    assert!(file.structural_recoveries().is_empty(), "{root:#?}");
    let count = |k| root.descendants().filter(|n| n.kind() == k).count();
    assert_eq!(count(K::MathGroup), 5, "{root:#?}");
    assert_eq!(count(K::YmInlineRef), 1, "{root:#?}");
}

#[test]
fn only_a_display_header_on_its_own_line_groups_the_derivation() {
    for (src, key) in [
        ("...\n$$:step\nx &= 1 \\\n &= 2\n$$", Some("step")),
        ("my eq = '$$:証明2 \t\r\nx=1\r\n$$", Some("証明2")),
        ("'{前\n  $$:\nx=1\n$$後}", Some("")),
        ("'{前$$:step\nx=1\n$$後}", None),
        ("...\n$$:x$$", None),
        ("...\n$$\n:x\n$$", None),
    ] {
        let file = parse(src);
        let tree = file.source_root();
        let root = tree.syntax();
        assert!(file.structural_recoveries().is_empty(), "{root:#?}");
        let math = root
            .descendants()
            .find(|n| n.kind() == K::BlockMathExpression)
            .unwrap();
        let direct = |kind| math.children_with_tokens().find(|t| t.kind() == kind);
        assert_eq!(direct(K::Colon).is_some(), key.is_some(), "{root:#?}");
        assert_eq!(
            direct(K::Identifier).map(|t| t.to_string()).as_deref(),
            key.filter(|s| !s.is_empty())
        );
    }
}

#[test]
fn executable_comments_own_only_blank_lines_and_do_not_parse_commands() {
    let src = "...\n前\r\n  // \\absent; $broken\r\nhttps://host/a /* 外 /* 内 */ 後 */後 // 注\n$$\nx /* & */ = 1 // $\n$$";
    let file = parse(src);
    let root = file.source_root();
    assert!(
        file.structural_recoveries().is_empty(),
        "{:#?}",
        root.syntax()
    );
    let all = root
        .syntax()
        .descendants_with_tokens()
        .filter_map(|t| t.into_token())
        .collect::<Vec<_>>();
    let parts = |kind| {
        all.iter()
            .filter(|t| t.kind() == kind)
            .map(|t| t.text())
            .collect::<Vec<_>>()
    };
    assert_eq!(
        parts(K::LineComment),
        ["  // \\absent; $broken\r\n", "// 注", "// $"]
    );
    assert_eq!(parts(K::BlockComment), ["/* 外 /* 内 */ 後 */", "/* & */"]);
    for s in ["...\n/* 未完", "...\n$$\nx /*未完"] {
        let file = parse(s);
        assert!(
            file.source_root()
                .syntax()
                .descendants()
                .any(|n| n.kind() == K::Error)
        );
    }
}

#[test]
fn built_in_math_tables_keep_groups_and_only_embed_their_holes() {
    let src = r#"'$$:step
multline(cases(1 & "a, b", 0,), bmat(1,2;3,4), Vmat(x), matrix(vmat(Bmat(\x;))))
$$"#;
    let file = parse(src);
    let root = file.source_root();
    assert!(file.structural_recoveries().is_empty());
    assert_eq!(
        root.syntax()
            .descendants()
            .filter(|n| n.kind() == K::MathGroup)
            .count(),
        7
    );
    assert_eq!(
        root.syntax()
            .descendants()
            .filter(|n| n.kind() == K::YmInlineRef)
            .count(),
        1
    );
}

#[test]
fn subequations_own_a_complete_double_colon_header_and_math_arguments() {
    for header in ["$$::system\n", "$$:: \r\n", "$$::日本語\t\n"] {
        let src = format!(
            "...\n{header}underbrace(a, text=n) xrightarrow(x,y) limits(\"arg min\") \\\noverbrace(z) xleftarrow(w) op(\"rank\")\n$$"
        );
        let file = parse(&src);
        let root = file.source_root();
        let root = root.syntax();
        assert!(file.structural_recoveries().is_empty(), "{root:#?}");
        assert_eq!(
            root.descendants_with_tokens()
                .filter(|t| t.kind() == K::ColonColon)
                .count(),
            1
        );
        assert_eq!(
            root.descendants()
                .filter(|t| t.kind() == K::MathGroup)
                .count(),
            6
        );
    }
    let file = parse("...\n$$::x$$");
    assert!(
        !file
            .source_root()
            .syntax()
            .descendants_with_tokens()
            .any(|t| t.kind() == K::ColonColon)
    );
}

#[test]
fn gather_preserves_nested_commas_and_document_commands() {
    let src = r#"'$$gather(a=b \tag("A"), mat(x,y) \notag)$$"#;
    let file = parse(src);
    assert!(file.structural_recoveries().is_empty());
    let root = file.source_root();
    let count = |k| {
        root.syntax()
            .descendants()
            .filter(|n| n.kind() == k)
            .count()
    };
    assert_eq!(count(K::MathGroup), 2);
    assert_eq!(count(K::YmInlineRef), 2);
    assert_eq!(root.syntax().text().to_string(), src);
}

#[test]
fn command_arguments_mix_documents_and_yulang_lists_on_both_heads() {
    for (head, kind, args) in [
        ("\\f", K::YmInlineRef, K::YmYulangArgs),
        ("[前]:f", K::YmInlineApply, K::YmInlineApplyArgs),
    ] {
        for (tail, expected) in [
            (
                "[題] {本文}",
                vec![K::InlineDocumentExpression, K::BlockDocumentExpression],
            ),
            ("()()", vec![args, args]),
            (
                "[][][]()[]",
                vec![
                    K::InlineDocumentExpression,
                    K::InlineDocumentExpression,
                    K::InlineDocumentExpression,
                    args,
                    K::InlineDocumentExpression,
                ],
            ),
            (
                "(1) \t{中} [後](2)",
                vec![
                    args,
                    K::BlockDocumentExpression,
                    K::InlineDocumentExpression,
                    args,
                ],
            ),
            (
                " {甲}  {乙}\t()",
                vec![K::BlockDocumentExpression, K::BlockDocumentExpression, args],
            ),
        ] {
            let spelling = format!("{head}{tail}");
            let src = format!("...\n前{spelling}。");
            let file = parse(&src);
            let root = file.source_root();
            let node = root
                .syntax()
                .descendants()
                .find(|n| n.kind() == kind)
                .unwrap();
            assert!(file.structural_recoveries().is_empty(), "{src}: {node:#?}");
            assert_eq!(node.text().to_string(), spelling);
            let actual: Vec<_> = node
                .children()
                .map(|n| n.kind())
                .filter(|k| !matches!(k, K::YmDoc | K::YmInlineApplyHead))
                .collect();
            assert_eq!(actual, expected, "{src}");
        }
        for (suffix, end) in [
            (" (1)", ""),
            (" [題]", ""),
            ("[題] (1)", "[題]"),
            ("[題] [本文]", "[題]"),
            ("{本文} 終", "{本文}"),
            (";{本文}", ";"),
        ] {
            let src = format!("...\n前{head}{suffix}");
            let file = parse(&src);
            let root = file.source_root();
            let node = root
                .syntax()
                .descendants()
                .find(|n| n.kind() == kind)
                .unwrap();
            assert_eq!(node.text().to_string(), format!("{head}{end}"), "{src}");
        }
    }
}

#[test]
fn a_later_missing_argument_close_is_reported_at_its_own_boundary() {
    for head in ["\\f", "[前]:f"] {
        for end in ["[未完", "(1", "{本文"] {
            let src = format!("...\n{head}[題](2){end}");
            let file = parse(&src);
            assert_eq!(
                file.structural_recoveries().len(),
                1,
                "{src}: {:#?}",
                file.source_root().syntax()
            );
            assert_eq!(
                file.structural_recoveries()[0].range(),
                &(src.len()..src.len())
            );
        }
        let src = format!("...\n{head}[題][未完\r\n次");
        let pos = src.find('\r').unwrap();
        let file = parse(&src);
        assert_eq!(file.structural_recoveries().len(), 1, "{src}");
        assert_eq!(file.structural_recoveries()[0].range(), &(pos..pos));
    }
}

#[test]
fn only_an_adjacent_block_allows_one_physical_line_break_between_arguments() {
    for (head, kind) in [("\\f", K::YmInlineRef), ("[前]:f", K::YmInlineApply)] {
        for newline in ["\n", "\r\n"] {
            for (left, right, take) in [
                ("", "{本文}", true),
                ("[題]", "{本文}", true),
                ("{本文}", "(1)", true),
                ("{本文}", "[次]", true),
                ("{甲}", "{乙}", true),
                ("()", "[次]", false),
                ("[題]", "()", false),
                ("{本文}", "続き", false),
            ] {
                for empty in [false, true] {
                    let prefix = format!("{head}{left}");
                    let blank = if empty { newline } else { "" };
                    let command = format!("{prefix} \t{newline} {blank}\t{right}");
                    let src = format!("...\n{command}。");
                    let file = parse(&src);
                    let root = file.source_root();
                    let node = root
                        .syntax()
                        .descendants()
                        .find(|n| n.kind() == kind)
                        .unwrap();
                    assert!(file.structural_recoveries().is_empty(), "{src}: {node:#?}");
                    assert_eq!(
                        node.text().to_string(),
                        if take && !empty { command } else { prefix },
                        "{src}"
                    );
                }
            }
        }
    }
}

#[test]
fn comment_references_still_have_at_most_one_parenthesized_list() {
    let src = "---\n前\\f(1)(2) 。[前]:f(3)(4) 。\\g[題] {本文}\n---\nmy x = 1";
    let file = parse(src);
    let root = file.source_root();
    assert!(
        file.structural_recoveries().is_empty(),
        "{:#?}",
        root.syntax()
    );
    let spellings: Vec<_> = root
        .syntax()
        .descendants()
        .filter(|n| matches!(n.kind(), K::YmInlineRef | K::YmInlineApply))
        .map(|n| n.text().to_string())
        .collect();
    assert_eq!(spellings, ["\\f(1)", "[前]:f(3)", "\\g"]);
}

#[test]
fn only_a_direct_manuscript_line_with_a_named_block_declares_a_reference() {
    let src = "...\n  \\f:odd {本文}\n\\a::f:even\r\n\t{\\g:inner {中}}\n\\ref:odd;。\n前\\f:inline{外}\n\\f:blank\n\n{外}\n";
    let file = parse(src);
    assert!(file.structural_recoveries().is_empty());
    let root = file.source_root();
    let declarations: Vec<_> = root
        .syntax()
        .descendants()
        .filter(|n| n.kind() == K::YmCommand)
        .map(|n| n.text().to_string())
        .collect();
    assert_eq!(
        declarations,
        ["  \\f:odd {本文}", "\\a::f:even\r\n\t{\\g:inner {中}}"]
    );
    let quote = parse("'{\\f:ordinary {文}}");
    assert!(
        !quote
            .source_root()
            .syntax()
            .descendants()
            .any(|n| n.kind() == K::YmCommand)
    );
}

#[test]
fn long_argument_sequences_are_flat_and_stop_before_an_outer_quote() {
    let suffix = "()[文]{} ".repeat(256);
    let src = format!("'[\\command{suffix}]");
    let file = parse(&src);
    assert!(file.structural_recoveries().is_empty());
    let root = file.source_root();
    let command = root
        .syntax()
        .descendants()
        .find(|n| n.kind() == K::YmInlineRef)
        .unwrap();
    assert_eq!(command.children().count(), 3 * 256);
    assert_eq!(
        command.text().to_string(),
        format!("\\command{}", suffix.trim_end())
    );
}

#[test]
fn a_title_declares_a_reference_only_with_its_following_block() {
    let src = "...\n  \\figure:plot[外[内]側] {図}\n\\table:data[表題]\r\n\t{表}\n  \\f:ordinary[題]\n\n{段落}\n前\\f:other[題]{本文}\n\\f:more[一][二]{本文}\n";
    let file = parse(src);
    assert!(file.structural_recoveries().is_empty());
    let commands: Vec<_> = file
        .source_root()
        .syntax()
        .descendants()
        .filter(|n| n.kind() == K::YmCommand)
        .map(|n| n.text().to_string())
        .collect();
    assert_eq!(
        commands,
        [
            "  \\figure:plot[外[内]側] {図}",
            "\\table:data[表題]\r\n\t{表}"
        ]
    );
}

#[test]
fn math_interval_groups_keep_the_written_delimiters_inside_inline_documents() {
    let file = parse("'[前$[x] [a,b] (a,b] frac([a,b), x) myfun((c,d], y)$後]");
    let tree = file.source_root();
    let root = tree.syntax();
    assert!(file.structural_recoveries().is_empty(), "{root:#?}");
    let groups: Vec<_> = root
        .descendants()
        .filter(|n| n.kind() == K::MathGroup)
        .map(|n| {
            let mut children = n.children_with_tokens();
            let first = children.next().unwrap().kind();
            let last = children.last().unwrap().kind();
            (n.to_string(), first, last)
        })
        .collect();
    let expected = [
        ("[x]", K::LBracket, K::RBracket),
        ("[a,b]", K::LBracket, K::RBracket),
        ("(a,b]", K::LParen, K::RBracket),
        ("([a,b), x)", K::LParen, K::RParen),
        ("[a,b)", K::LBracket, K::RParen),
        ("(c,d]", K::LParen, K::RBracket),
    ];
    assert_eq!(
        groups,
        expected.map(|(s, l, r)| (s.to_owned(), l, r)),
        "{root:#?}"
    );
    assert_eq!(
        root.descendants_with_tokens()
            .filter(|t| t.kind() == K::Comma)
            .count(),
        1
    );
}

#[test]
fn math_interval_mixing_needs_a_direct_comma_and_never_closes_calls() {
    for expr in [
        "[a)",
        "(b]",
        "[(a,b))",
        "(myfun(a,b)]",
        r#"[",")"#,
        "(x /* , */]",
        "frac(a,b]",
        "frac (a,b]",
        "lr(x,y]",
        "stack(x,y]",
        "myfun(a,b]",
    ] {
        let file = parse(&format!("'${expr}$"));
        assert!(!file.structural_recoveries().is_empty(), "{expr}");
    }
}

#[test]
fn math_interval_failure_keeps_the_outer_document_closer() {
    for head in ["[x", "(a,b", "frac(a,b", "myfun(a,b"] {
        let src = format!("my d = '[前${head}]\nmy next = 1");
        let file = parse(&src);
        let tree = file.source_root();
        let root = tree.syntax();
        let at = src.find(']').unwrap();
        assert!(!file.structural_recoveries().is_empty(), "{root:#?}");
        assert!(
            file.structural_recoveries()
                .iter()
                .all(|r| r.range() == &(at..at)),
            "{root:#?}"
        );
        assert_eq!(
            root.children()
                .filter(|n| n.kind() == K::BindingStatement)
                .count(),
            2,
            "{root:#?}"
        );
        let doc = root
            .descendants()
            .find(|n| n.kind() == K::InlineDocumentExpression)
            .unwrap();
        assert_eq!(
            doc.children_with_tokens().last().unwrap().kind(),
            K::RBracket,
            "{root:#?}"
        );
    }
}

#[test]
fn keyboard_math_names_keep_their_ranges_and_do_not_capture_author_calls() {
    let source = "'$ell^1 subset.eq.not bb(R) arrow.l.r.double.long x * y <=> p <-> q arrow.rt note(z) root(3,x)$";
    let file = parse(source);
    let tree = file.source_root();
    let root = tree.syntax();
    assert!(file.structural_recoveries().is_empty(), "{root:#?}");
    let symbols: Vec<_> = root
        .descendants_with_tokens()
        .filter(|t| t.kind() == K::MathSymbol)
        .map(|t| {
            let text = &source[std::ops::Range::<usize>::from(t.text_range())];
            assert_eq!(text, t.to_string());
            text
        })
        .collect();
    assert_eq!(
        symbols,
        [
            "ell",
            "^",
            "1",
            "subset.eq.not",
            "bb",
            "R",
            "arrow.l.r.double.long",
            "x",
            "*",
            "y",
            "<=>",
            "p",
            "<->",
            "q",
            "arrow",
            ".",
            "rt",
            "z",
            "root",
            "3",
            ",",
            "x"
        ]
    );
    assert!(
        root.descendants()
            .any(|n| n.kind() == K::YmInlineRef && n.to_string() == "note(z)")
    );
}

#[test]
fn keyboard_math_keeps_legacy_styled_variables_separate_from_symbol_names() {
    let src = "'$𝑿in R 𝒗angle.l 𝑿index Xin 𝑿in(x)$";
    let file = parse(src);
    let tree = file.source_root();
    let root = tree.syntax();
    assert!(file.structural_recoveries().is_empty(), "{root:#?}");
    assert_eq!(root.to_string(), src);
    let symbols: Vec<_> = root
        .descendants_with_tokens()
        .filter(|t| t.kind() == K::MathSymbol)
        .map(|t| t.to_string())
        .collect();
    assert_eq!(
        symbols,
        ["𝑿", "in", "R", "𝒗", "angle.l", "𝑿index", "Xin", "x"]
    );
    assert!(
        root.descendants()
            .any(|n| n.kind() == K::YmInlineRef && n.to_string() == "𝑿in(x)")
    );
}

#[test]
fn math_interval_named_symbols_end_at_word_boundaries_and_preserve_calls() {
    let src = "'$bracket.l bracket.r brace.l brace.r paren.l paren.r mid quad wide mapsto slash bracket.larger quad(x)$";
    let file = parse(src);
    let tree = file.source_root();
    let root = tree.syntax();
    assert!(file.structural_recoveries().is_empty(), "{root:#?}");
    let symbols: Vec<_> = root
        .descendants_with_tokens()
        .filter(|t| t.kind() == K::MathSymbol)
        .map(|t| t.to_string())
        .collect();
    assert_eq!(
        symbols,
        [
            "bracket.l",
            "bracket.r",
            "brace.l",
            "brace.r",
            "paren.l",
            "paren.r",
            "mid",
            "quad",
            "wide",
            "mapsto",
            "slash",
            "bracket",
            ".",
            "larger",
            "x"
        ],
        "{root:#?}"
    );
    assert!(
        root.descendants()
            .any(|n| n.kind() == K::YmInlineRef && n.to_string() == "quad(x)")
    );
}

#[test]
fn sized_math_delimiters_and_cancellation_stay_in_math() {
    let file = parse(
        "'$big(angle.l)Big(floor.l)cancel(x)bigg(ceil.r)Bigg(angle.r) floor.r ceil.l angle.left bigLabel(x)$",
    );
    let tree = file.source_root();
    let root = tree.syntax();
    assert!(file.structural_recoveries().is_empty(), "{root:#?}");
    let symbols: Vec<_> = root
        .descendants_with_tokens()
        .filter(|t| t.kind() == K::MathSymbol)
        .map(|t| t.to_string())
        .collect();
    assert_eq!(
        symbols,
        [
            "big", "angle.l", "Big", "floor.l", "cancel", "x", "bigg", "ceil.r", "Bigg", "angle.r",
            "floor.r", "ceil.l", "angle", ".", "left", "x"
        ],
        "{root:#?}"
    );
    let embedded: Vec<_> = root
        .descendants()
        .filter(|n| n.kind() == K::YmInlineRef)
        .map(|n| n.to_string())
        .collect();
    assert_eq!(embedded, ["bigLabel(x)"]);
}

#[test]
fn math_interval_argument_lists_keep_nested_commas_in_groups() {
    let file = parse("'[前$frac([a,b],(c,d]) + myfun([a,b),z)$後]");
    let tree = file.source_root();
    let root = tree.syntax();
    assert!(file.structural_recoveries().is_empty(), "{root:#?}");
    let groups: Vec<_> = root
        .descendants()
        .filter(|node| node.kind() == K::MathGroup)
        .map(|node| node.to_string())
        .collect();
    assert_eq!(groups, ["([a,b],(c,d])", "[a,b]", "(c,d]", "[a,b)"]);
    let args = root
        .descendants()
        .find(|node| node.kind() == K::YmYulangArgs)
        .unwrap();
    let arguments: Vec<_> = args
        .children()
        .filter(|n| n.kind() == K::OperatorChain)
        .map(|n| n.to_string())
        .collect();
    assert_eq!(arguments, ["[a,b)", "z"]);
}

#[test]
fn executable_listing_keeps_commands_and_dollars_inert() {
    let file = parse(
        "...\n\n```listing python first=17\ntext = '$7'; \\danger{...}\n```\n\n$ xmapsto(n,i) $\n",
    );
    let root = file.source_root();
    let tree = root.syntax();
    assert!(file.structural_recoveries().is_empty(), "{tree:#?}");
    assert_eq!(
        tree.descendants()
            .filter(|n| n.kind() == K::InlineMathExpression)
            .count(),
        1
    );
    assert_eq!(
        tree.descendants()
            .filter(|n| n.kind() == K::MathGroup)
            .count(),
        1
    );
}
