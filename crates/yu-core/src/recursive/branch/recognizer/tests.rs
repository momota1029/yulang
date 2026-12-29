use super::*;

#[test]
fn word_scan_agrees_at_every_ascii_cut_and_unicode_transition() {
    for before in ["", "A9_", "前", "a_東京", "é", "a\u{301}"] {
        for byte in 0..=127_u8 {
            for after in ["", "b2_é二", "\u{301}def", "‿", "\r\n"] {
                let text = format!("{before}{}{after}", byte as char);
                let end = text
                    .char_indices()
                    .find(|&(_, c)| !(c.is_alphanumeric() || c == '_'))
                    .map_or(text.len(), |(at, _)| at);
                assert_eq!(word_prefix(&text), &text[..end], "{text:?}");
            }
        }
    }
}

#[test]
fn required_delimiter_search_keeps_exactly_the_eligible_cuts() {
    for text in [
        "",
        "aaaa",
        "a:::b::",
        "a\r\nb\n",
        "e\u{301}e",
        "東京猫猫",
        "👩‍🔬👩👩‍🔬",
        "🇯🇵🇯🇵🇯",
        "か\u{3099}か",
        "　:日本語:尾",
    ] {
        for token in [
            "aa", "::", "\n", "\r", "\u{301}", "e", "猫", "👩", "🔬", "🇯", "か", ":", "missing",
        ] {
            let mut input = Input::new(text, Mode::Whole);
            let mut at = 0;
            let mut found = Vec::new();
            while let Some(next) = input.next_token(at, text.len() + 1, token) {
                assert!(next > at);
                found.push(next);
                at = next;
            }
            let expected: Vec<_> = text
                .grapheme_indices(true)
                .skip(1)
                .map(|(i, _)| i)
                .filter(|&i| text[i..].starts_with(token))
                .collect();
            assert_eq!(found, expected, "{text:?} {token:?}");
        }
    }
}

fn delimited(first: &str, second: &str) -> Rule {
    let span = |slot| Item {
        atom: Atom::Rest,
        save: Some(slot),
        repeat: Repeat::Span,
    };
    let lit = |s: &str| Item {
        atom: Atom::Token(s.into()),
        save: None,
        repeat: Repeat::One,
    };
    Rule {
        names: vec!["a".into(), "b".into()],
        positional: 0,
        alternatives: vec![vec![span(0), lit(first), span(1), lit(second)]],
    }
}

#[test]
fn missing_second_separator_does_not_rescan_the_tail_for_each_first_separator() {
    let text = "|".repeat(1024);
    let rule = delimited("|", "!");
    let mut input = Input::new(&text, Mode::Whole);
    assert!(rule.prefix(&mut input, 0, None, Mode::Whole).is_none());
    assert!(
        input.searched <= 2 * text.len(),
        "searched {} bytes",
        input.searched
    );
}

#[test]
fn a_later_split_can_reach_an_earlier_cut_and_match_across_the_limit() {
    // The first alternative leaves a single 猫 after the inner rule.
    // Moving the outer cut one place right leaves α猫猫 instead.
    let mut rule = delimited("", "猫猫");
    let literal = |text: &str| Item {
        atom: Atom::Token(text.into()),
        save: None,
        repeat: Repeat::One,
    };
    rule.alternatives[0][1].atom = Atom::Rule(Arc::new(Rule {
        names: vec![],
        positional: 0,
        alternatives: vec![vec![literal("xyα猫")], vec![literal("y")]],
    }));
    assert_eq!(&rule.whole("xyα猫猫").unwrap()[..], &["x", "α"]);
}

#[test]
fn nested_search_agrees_with_individual_retries_on_all_short_binary_strings() {
    for (a, b) in [
        ("a", "b"),
        ("aa", "ab"),
        ("aba", "ba"),
        ("b", "bb"),
        ("a", "a"),
    ] {
        let rule = delimited(a, b);
        for n in 1_u32..512 {
            let text: String = (0..n.ilog2())
                .map(|i| if n & (1 << i) == 0 { 'a' } else { 'b' })
                .collect();
            // Recording diagnostics keeps the single-grapheme path with
            // exact visits. Still require a whole match on both sides.
            let mut exact = Input::new(&text, Mode::Prefix);
            let mut fields = [""; 2];
            let end = rule.prefix(&mut exact, 0, Some(&mut fields), Mode::Whole);
            let expected = (end == Some(text.len())).then_some(fields.as_slice());
            assert_eq!(rule.whole(&text).as_deref(), expected, "{text:?} {a} {b}");
        }
    }
}
