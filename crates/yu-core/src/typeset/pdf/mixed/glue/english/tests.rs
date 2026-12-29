use super::*;
use std::ops::Range;

fn part(end: usize, columns: Range<u64>, hard: bool) -> Piece {
    Piece {
        end,
        visible: end,
        start_column: columns.start,
        end_column: columns.end,
        hard,
        last: false,
        heading: false,
        tracks_start: 0,
        tracks_end: 0,
    }
}

fn glyph(id: u32, range: Range<usize>) -> KrillaGlyph {
    KrillaGlyph::new(GlyphId::new(id), 0., 0., 0., 0., range, None)
}

#[test]
fn a_centered_title_balances_both_sides_of_the_final_line() {
    let pieces = [
        part(1, 0..300, false),
        part(2, 300..600, false),
        part(3, 600..900, false),
        part(4, 900..1200, true),
    ];
    let mut plan = EnglishLines {
        division_limit: u32::MAX,
        balance: LineBalance::YUMARK,
        ends: (0..4)
            .map(|_| End {
                compound: false,
                dash: None,
                before: Size::default(),
                after: Size::default(),
                keep: false,
            })
            .collect(),
        justify: false,
        centered: false,
        em: 100,
    };
    let first = |p: &EnglishLines| p.wrap(&pieces, 0, |_| 1000).unwrap().lines[0].visible_end;
    assert_eq!(first(&plan), 3);
    plan.centered = true;
    assert_eq!(first(&plan), 2);
}

#[test]
fn discretionary_width_error_names_the_fragment_that_cannot_fit() {
    let mut pieces = [
        part(2, 0..2, false),
        part(4, 2..11, false),
        part(5, 11..12, false),
        part(6, 12..27, true),
    ];
    let ends = (0..4)
        .map(|i| End {
            compound: false,
            dash: (i == 1).then(|| Dash {
                glyph: Arc::new(glyph(1, 0..0)),
                width: 3,
            }),
            before: Size::default(),
            after: Size::default(),
            keep: false,
        })
        .collect();
    let plan = EnglishLines {
        division_limit: u32::MAX,
        balance: LineBalance::YUMARK,
        ends,
        justify: true,
        centered: false,
        em: 10,
    };
    let failure = |pieces: &[Piece]| {
        let Err(Error::Layout(typeset::Error::TooWide {
            paragraph: 7,
            source,
            columns,
        })) = plan.wrap(pieces, 7, |_| 10)
        else {
            panic!("missing overwide source")
        };
        (source, columns)
    };
    // The 9-unit fragment plus a hyphen is too wide but continuing
    // with the 1-unit suffix succeeds. Only the last word is too wide.
    assert_eq!(failure(&pieces), (5..6, 15));
    // Now the same word fits neither with the mark nor as a whole.
    pieces[2].end_column = 14;
    pieces[3].start_column = 14;
    assert_eq!(failure(&pieces), (2..4, 12));
}

#[test]
fn a_formula_in_an_ordinary_list_keeps_its_operator_spaces() {
    use super::super::super::{MathBreak::Relation, Object};
    let object = |id, width| Object {
        id,
        width,
        up: 1,
        down: 0,
    };
    let mut p = Paragraph::default();
    p.spaced_inline(
        object(0, 1800),
        object(1, 500),
        vec![
            (Relation(200), object(2, 400)),
            (Relation(200), object(3, 500)),
        ],
        None,
        &[0],
    );
    p.text("x");
    let mut g = Glyphs {
        items: vec![
            glyph(0, 0..3),
            glyph(0, 3..6),
            glyph(0, 6..9),
            glyph(1, 9..10),
        ],
        ends: vec![500, 900, 1400, 1500],
        gaps: vec![spacing::Gap::Fixed; 4],
        ..Glyphs::default()
    };
    let mut pieces = vec![
        part(3, 0..500, false),
        part(6, 500..900, false),
        part(9, 900..1400, false),
        part(10, 1400..1500, true),
    ];
    fixed_formula_spaces(&p, &mut g, &mut pieces, |_| 1000.).unwrap();
    assert_eq!(g.ends, [700, 1300, 1800, 1900]);
    assert_eq!(pieces.len(), 2);
    assert_eq!(pieces[0].end_column, 1800);
    assert_eq!((pieces[1].start_column, pieces[1].end_column), (1800, 1900));
}

#[test]
fn discretionary_lines_keep_leading_stretch_after_a_glyphless_break() {
    let mut p = Paragraph::default();
    p.text("\n");
    let flex = |limit| Flex {
        order: 0,
        weight: 1,
        limit: Some(limit),
    };
    p.glue(
        Glue {
            width: 100,
            stretch: flex(9),
            shrink: flex(3),
            keep: false,
        },
        None,
    );
    p.text("x");
    let mut g = Glyphs {
        items: vec![glyph(0, 1..4), glyph(1, 4..5)],
        ends: vec![0, 10],
        gaps: vec![spacing::Gap::Fixed; 2],
        ..Glyphs::default()
    };
    let mut pieces = vec![
        Piece {
            visible: 0,
            ..part(1, 0..0, true)
        },
        part(5, 0..10, true),
    ];
    let em = |_| 1000.;
    let mut slots = super::super::slots(&p, &g, em, &mut pieces).unwrap();
    let plan = EnglishLines::new(
        &p,
        &g,
        &[],
        &[],
        em,
        1000.,
        BreakPolicy::default(),
        u32::MAX,
        &mut pieces,
        &mut slots,
        &mut 10,
    )
    .unwrap();
    assert_eq!(plan.size(&pieces, 1, 2), (10, 0, 9));
    let layout = plan
        .layout(
            &p,
            0,
            &mut g,
            em,
            &pieces,
            |_| 15,
            &slots,
            None,
            &mut vec![],
        )
        .unwrap();
    assert_eq!(layout.lines[1].columns, 15);
    assert_eq!(g.ends, [5, 15]);
}

#[test]
fn two_perfect_but_hyphenated_lines_lose_to_a_balanced_paragraph() {
    // A greedy fit would take 500 + 400 + dash, then 400 + 500 + dash.
    // Moving both breaks back one piece avoids consecutive marks.
    let pieces = [
        part(1, 0..500, false),
        part(2, 500..900, false),
        part(3, 900..1300, false),
        part(4, 1300..1800, false),
        part(5, 1800..2200, true),
        part(6, 2200..2250, true),
    ];
    let mut plan = EnglishLines {
        division_limit: u32::MAX,
        balance: LineBalance::YUMARK,
        ends: (1..=6)
            .map(|i| End {
                compound: false,
                dash: (i == 2 || i == 4).then(|| Dash {
                    glyph: Arc::new(glyph(1, 0..0)),
                    width: 100,
                }),
                before: Size::default(),
                after: Size::default(),
                keep: false,
            })
            .collect(),
        justify: true,
        centered: false,
        em: 1000,
    };
    let breaks = |plan: &EnglishLines| {
        plan.wrap(&pieces, 0, |_| 1000)
            .unwrap()
            .lines
            .into_iter()
            .map(|line| line.visible_end)
            .collect::<Vec<_>>()
    };
    assert_eq!(breaks(&plan), [1, 3, 5, 6]);
    plan.balance.consecutive = 0;
    assert_eq!(breaks(&plan), [2, 4, 5, 6]);
    plan.division_limit = 1;
    assert_eq!(breaks(&plan), [1, 3, 5, 6]);
    plan.division_limit = 2;
    assert_eq!(breaks(&plan), [2, 4, 5, 6]);
    plan.division_limit = u32::MAX;
    plan.balance = LineBalance::YUMARK;
    // With the second mark gone the first break is attractive again.
    plan.ends[3].dash = None;
    assert_eq!(breaks(&plan), [2, 4, 5, 6]);
    plan.balance.hyphen = 1000;
    assert_eq!(breaks(&plan), [1, 3, 5, 6]);
    // A shorter paragraph can fit in two lines only by paying for
    // a hyphen. Increasing the line cost makes a third line dearer.
    let short = [
        part(1, 0..400, false),
        part(2, 400..900, false),
        part(3, 900..1300, false),
        part(4, 1300..1800, true),
    ];
    plan.ends.truncate(4);
    let count = |p: &EnglishLines| p.wrap(&short, 0, |_| 1000).unwrap().lines.len();
    assert_eq!(count(&plan), 3);
    plan.balance.line = 1000;
    assert_eq!(count(&plan), 2);
}

#[test]
fn a_last_line_can_only_shrink_as_far_as_its_spaces_allow() {
    let pieces = [part(1, 0..470, false), part(3, 570..1040, true)];
    let space = Size {
        stretch: 100,
        shrink: 33,
        added: 0,
    };
    let plan = EnglishLines {
        division_limit: u32::MAX,
        balance: LineBalance::YUMARK,
        ends: [Size::default(), space]
            .into_iter()
            .map(|sum| End {
                compound: false,
                dash: None,
                before: sum,
                after: sum,
                keep: false,
            })
            .collect(),
        justify: true,
        centered: false,
        em: 1000,
    };
    assert_eq!(plan.wrap(&pieces, 0, |_| 1007).unwrap().lines.len(), 1);
    assert_eq!(plan.wrap(&pieces, 0, |_| 1006).unwrap().lines.len(), 2);
}
