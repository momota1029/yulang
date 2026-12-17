use std::{cmp::Reverse, num::NonZeroU32};
use yu_core::typeset::{Document, Error, typeset};

fn n(x: u32) -> NonZeroU32 {
    x.try_into().unwrap()
}

fn layout(text: &[&str], width: u32, height: u32) -> Result<Document, Error> {
    typeset(text, n(width), n(height), 100_000)
}

fn check(text: &str, width: u32, expected: &[&str]) {
    let doc = layout(&[text], width, 100).unwrap();
    let lines = &doc.paragraphs[0].lines;
    assert_eq!(lines.len(), expected.len());
    let mut offset = 0;
    for (line, want) in lines.iter().zip(expected) {
        assert_eq!(line.source.start, offset);
        assert!(line.visible_end <= line.source.end);
        assert_eq!(&text[offset..line.visible_end], *want);
        offset = line.source.end;
    }
    assert_eq!(offset, text.len());
}

#[test]
fn measured_columns_and_break_boundaries() {
    check("一二三四五", 8, &["一二三四", "五"]);
    check("あ。い", 4, &["あ。", "い"]);
    check("a\u{301} b", 1, &["a\u{301}", "b"]);
    check("前👩‍👩‍👦後", 2, &["前", "👩‍👩‍👦", "後"]);
    // The opportunity after this space lies inside a grapheme cluster.
    assert!(matches!(
        layout(&["a \u{301}b"], 2, 3),
        Err(Error::TooWide { .. })
    ));
    check("abc def", 3, &["abc", "def"]);
    check("abc  def  ", 8, &["abc  def"]);
    check("abc  def  ", 7, &["abc", "def"]);
    assert_eq!(
        layout(&["abc", "日本 longword"], 5, 5),
        Err(Error::TooWide {
            paragraph: 1,
            source: 7..15,
            columns: 8,
        })
    );
    assert!(matches!(
        layout(&["a\u{a0}b"], 1, 2),
        Err(Error::TooWide { .. })
    ));
}

#[test]
fn mandatory_breaks_are_inside_the_paragraph() {
    check("", 3, &[""]);
    check("  ", 1, &[""]);
    check("a   \r\nb\n\n", 5, &["a", "b", ""]);
    check("a\rb\u{2028}c", 6, &["a", "b", "c"]);
    let p = layout(&["a\nb"], 5, 2).unwrap();
    assert_eq!(p.paragraphs[0].squared_slack, 16);
    assert!(layout(&[], 3, 1).unwrap().pages.lines.is_empty());
    assert_eq!(layout(&["a\nb"], 5, 1), Err(Error::NoPagination));
}

#[test]
fn choose_lines_once_then_paginate() {
    // Prefer 3+3+4 over 5+1+4. The last line is free.
    check("a a a a aaaa", 5, &["a a", "a a", "aaaa"]);
    check("a a a a a", 5, &["a a a", "a a"]);
    assert_eq!(layout(&["一二三四五六"], 4, 2), Err(Error::NoPagination));
    let doc = layout(&["一二三", "四五六七", "八九十甲乙丙"], 2, 6).unwrap();
    assert_eq!(doc.pages.lines, [5, 4, 4]);
    assert_eq!(doc.pages.squared_slack, 9);
}

#[test]
fn limits_and_large_inputs() {
    assert_eq!(
        typeset(&["x", "a b"], n(5), n(1), 2),
        Err(Error::PieceLimit)
    );
    let doc = layout(&["x\ny\nz"], u32::MAX, u32::MAX).unwrap();
    assert_eq!(
        doc.paragraphs[0].squared_slack,
        2 * (u32::MAX as u128 - 1).pow(2)
    );
    let doc = layout(&[&"字".repeat(100_000)], 80, 50).unwrap();
    assert_eq!(doc.pages.lines, vec![50; 50]);
    assert_eq!(doc.paragraphs[0].squared_slack, 0);
}

#[test]
fn compare_every_partition_of_short_ascii_paragraphs() {
    // Every piece is a word followed by a space or a mandatory newline.
    // Enumerate all subsets of the internal boundaries independently.
    let mut checked = 0;
    for count in 1..=6 {
        for mut pattern in 0..3usize.pow(count) {
            let mut text = String::new();
            for _ in 0..count {
                text.push_str(["a ", "bb ", "c\n"][pattern % 3]);
                pattern /= 3;
            }
            let ends: Vec<_> = text
                .match_indices([' ', '\n'])
                .map(|(i, _)| i + 1)
                .collect();
            for width in 1..=8 {
                let mut best = None;
                for mask in 0..1usize << (count - 1) {
                    let mut start = 0;
                    let mut cuts = Vec::new();
                    let mut cost = 0u128;
                    for (k, &end) in ends.iter().enumerate() {
                        if mask & (1 << k) == 0 && end != text.len() {
                            continue;
                        }
                        let line = &text[start..end - 1];
                        if line.contains('\n') || line.len() > width {
                            break;
                        }
                        if end != text.len() {
                            cost += ((width - line.len()) as u128).pow(2);
                        }
                        cuts.push(end);
                        start = end;
                    }
                    let key = (cuts.len(), cost, Reverse(cuts));
                    if start == text.len() && best.as_ref().is_none_or(|prev| key < *prev) {
                        best = Some(key);
                    }
                }
                let got = match layout(&[&text], width as u32, 10) {
                    Ok(doc) => {
                        let p = &doc.paragraphs[0];
                        Some((
                            p.lines.len(),
                            p.squared_slack,
                            Reverse(p.lines.iter().map(|l| l.source.end).collect()),
                        ))
                    }
                    Err(Error::TooWide { .. }) => None,
                    other => panic!("{other:?}"),
                };
                assert_eq!(got, best, "{text:?} width {width}");
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 8736);
}

#[test]
fn joint_layout_can_add_a_line_to_avoid_an_extra_page() {
    use yu_core::typeset::typeset_joint;
    let doc = ["一二三四", "一二三四五六", "一二三四"];
    assert_eq!(layout(&doc, 4, 4).unwrap().pages.lines, [2, 3, 2]);
    let together = typeset_joint(&doc, n(4), n(4), 14).unwrap();
    assert_eq!(together.pages.lines, [4, 4]);
    assert_eq!(together.pages.squared_slack, 0);
    let middle = &together.paragraphs[1];
    assert_eq!(middle.squared_slack, 4);
    assert_eq!(
        middle
            .lines
            .iter()
            .map(|l| &doc[1][l.source.start..l.visible_end])
            .collect::<Vec<_>>(),
        ["一二", "三四", "五", "六"]
    );
    assert_eq!(typeset_joint(&doc, n(4), n(4), 13), Err(Error::PieceLimit));
    assert_eq!(
        typeset_joint(&["a\nb\nc"], n(4), n(2), 3),
        Err(Error::NoPagination)
    );
    assert_eq!(
        typeset_joint(&["一二三四五六"], n(4), n(2), 6)
            .unwrap()
            .pages
            .lines,
        [2, 2]
    );
    assert_eq!(
        typeset_joint(&["a", "b"], n(1), n(u32::MAX), 2),
        layout(&["a", "b"], 1, u32::MAX)
    );
}

#[test]
fn unicode_opportunities_respect_japanese_line_edges() {
    for text in ["あいっう", "あいぁう", "あいーう", "あい。う", "あい、う"] {
        check(text, 4, &["あ", &text[3..9], "う"]);
    }
    check("あい「う", 4, &["あい", "「う"]);
}

#[test]
fn weighted_headings_stay_with_the_next_body() {
    use yu_core::typeset::{Policy, typeset_weighted};
    let policy = Policy {
        target: 40,
        tail: 16,
        line: 1,
        page: 1,
        tracking: 1,
        gap: 10,
        low: 0,
        normal: 0,
        high: 0,
    };
    let run = |ps: &[&str], heads: &[bool], h, p| typeset_weighted(ps, n(3), n(h), 100, p, heads);
    assert_eq!(
        run(&["a", "b", "c"], &[false, true, false], 2, policy)
            .unwrap()
            .pages
            .lines,
        [1, 2]
    );
    assert_eq!(
        run(&["a\nb", "c"], &[true, false], 2, policy),
        Err(Error::NoPagination)
    );
    assert_eq!(
        run(&["a\nb\nc\nd", "e"], &[true, false], 3, policy),
        Err(Error::NoPagination)
    );
    assert_eq!(
        run(&["a", "b"], &[false, true], 2, policy),
        Err(Error::NoPagination)
    );
    assert_eq!(
        run(&["a", "b"], &[true], 2, policy),
        Err(Error::InvalidPolicy)
    );
    let spaced = Policy {
        low: 1,
        normal: 150,
        high: 300,
        ..policy
    };
    assert_eq!(
        run(&["a", "b"], &[false, false], 2, spaced)
            .unwrap()
            .pages
            .lines,
        [1, 1]
    );
    assert_eq!(
        run(&["a", "b"], &[true, false], 2, spaced),
        Err(Error::NoPagination)
    );
    assert_eq!(
        run(&["a", "b"], &[true, false], 3, spaced)
            .unwrap()
            .pages
            .lines,
        [2]
    );
    assert_eq!(
        run(
            &["a"],
            &[false],
            1,
            Policy {
                target: 101,
                ..policy
            }
        ),
        Err(Error::InvalidPolicy)
    );
}

#[test]
fn weighted_tail_changes_the_line_break_without_adding_lines() {
    use yu_core::typeset::{Policy, typeset_weighted};
    let run = |tail| {
        let policy = Policy {
            target: 40,
            tail,
            line: 1,
            page: 1,
            tracking: 1,
            gap: 10,
            low: 0,
            normal: 0,
            high: 0,
        };
        let doc = typeset_weighted(&["一二三四五六"], n(10), n(2), 6, policy, &[false]).unwrap();
        doc.paragraphs[0]
            .lines
            .iter()
            .map(|l| l.columns)
            .collect::<Vec<_>>()
    };
    assert_eq!(run(0), [10, 2]);
    assert_eq!(run(16), [8, 4]);
}
