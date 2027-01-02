use super::*;
use std::num::NonZeroU32;

fn metrics(height: u32) -> Metrics {
    Metrics {
        height: NonZeroU32::new(height).unwrap(),
        leading: NonZeroU32::new(2).unwrap(),
        gap: 0,
    }
}

fn body(n: usize) -> Vec<Row> {
    (0..n)
        .map(|paragraph| Row {
            paragraph,
            glyphs: 0..1,
            up: 1,
            down: 1,
            baseline: 0,
            before: 0,
            pitch: None,
            inset: 0.,
            right: false,
            area: None,
            locked: false,
            divided_word: false,
            top_float: false,
            top_padding: None,
            exact_gap: false,
            short_display: false,
            replaces_below_display: false,
            expansion: 0,
            page_penalty: 0,
            extra: 0,
            note_rule: (0, 0),
            table: None,
        })
        .collect()
}

fn book(
    rows: &mut [Row],
    height: u32,
    wide: std::ops::Range<usize>,
    front: usize,
) -> Result<Vec<Region>, Error> {
    let mut ps = vec![Paragraph::default(); rows.len()];
    for p in &mut ps[wide] {
        p.full_width = true;
    }
    plan(rows, metrics(height), front, 0, &ps)
}

#[test]
fn balanced_columns_resume_under_a_spanning_figure_and_its_caption() {
    let mut rows = body(10);
    rows[5].locked = true;
    let layout = book(&mut rows, 12, 4..6, 0).unwrap();
    let regions: Vec<_> = layout
        .iter()
        .map(|r| (r.end, r.top, r.bottom, r.right, r.new_page))
        .collect();
    assert_eq!(
        regions,
        [
            (2, 0, 4, false, true),
            (4, 0, 4, true, false),
            (6, 4, 8, false, false),
            (8, 8, 12, false, false),
            (10, 8, 12, true, false),
        ]
    );
}

#[test]
fn repeated_panels_restart_both_columns_after_a_full_opening_page() {
    // One full opening page, then ten pages with two pairs of columns,
    // a note and two indivisible panels each.
    let mut rows = body(121);
    rows[0].up = 17;
    let mut ps = vec![Paragraph::default(); rows.len()];
    for start in (1..rows.len()).step_by(12) {
        rows[start].extra = 2;
        for panel in [start + 4, start + 10] {
            ps[panel].full_width = true;
            ps[panel + 1].full_width = true;
            rows[panel + 1].locked = true;
        }
    }
    let regions = plan(&mut rows, metrics(18), 1, 0, &ps).unwrap();
    assert_eq!(regions.len(), 1 + 10 * 6);
    assert!(regions[0].new_page && regions[0].end == 1);
    for (i, page) in regions[1..].chunks_exact(6).enumerate() {
        assert!(page[0].new_page && page[1..].iter().all(|r| !r.new_page));
        assert_eq!(page[5].end, 1 + 12 * (i + 1));
        assert_eq!((page[2].top, page[3].top, page[5].top), (6, 10, 14));
        assert_eq!(page[0].bottom, 6);
        assert!(page[1].right && page[4].right);
    }
}

#[test]
fn balance_uses_only_slack_after_the_caption_and_following_text() {
    let run = |height| {
        let mut rows = body(7);
        for r in &mut rows {
            r.up = 8;
            r.down = 2;
        }
        rows[1].before = 20;
        rows[2].extra = 16;
        rows[3].up = 17;
        rows[3].down = 3;
        rows[4].locked = true;
        let mut ps = vec![Paragraph::default(); 7];
        ps[3].full_width = true;
        ps[4].full_width = true;
        let m = Metrics {
            leading: NonZeroU32::new(17).unwrap(),
            ..metrics(height)
        };
        let regions = plan(&mut rows, m, 0, 0, &ps).unwrap();
        assert_eq!(regions.iter().filter(|r| r.new_page).count(), 1);
        assert_eq!(regions.last().unwrap().end, 7);
        (regions[0].end, regions[2].top)
    };
    // Heights 47/26 are closer than 10/43. The panel and caption need
    // 36 units, then seven units of clearance and a ten-unit text band.
    assert_eq!(run(100), (2, 47));
    assert_eq!(run(99), (1, 43));
}

#[test]
fn a_panel_that_just_misses_keeps_its_caption_and_drops_its_opening_space() {
    let run = |height| {
        let mut rows = body(6);
        rows[4].before = 1;
        rows[5].locked = true;
        book(&mut rows, height, 4..6, 0)
    };
    let exact = run(9).unwrap();
    assert_eq!(
        (exact.len(), exact[2].top, exact[2].new_page),
        (3, 5, false)
    );
    let overflow = run(8).unwrap();
    assert_eq!(
        (overflow.len(), overflow[2].top, overflow[2].new_page),
        (3, 0, true)
    );
    assert!(matches!(
        run(3),
        Err(Error::Layout(typeset::Error::NoPagination))
    ));
}

#[test]
fn notes_balance_above_a_panel_and_opening_notes_reserve_the_page_bottom() {
    let mut rows = body(8);
    rows[0].extra = 2;
    rows[1].extra = 2;
    rows[7].locked = true;
    let layout = book(&mut rows, 14, 6..8, 1).unwrap();
    assert_eq!(layout.len(), 4);
    assert_eq!((layout[0].end, layout[0].bottom), (1, 14));
    // Two rows plus a note on the left, three rows on the right.
    assert_eq!((layout[1].end, layout[1].top, layout[1].bottom), (3, 2, 8));
    assert_eq!((layout[2].end, layout[2].top, layout[2].bottom), (6, 2, 8));
    assert_eq!((layout[3].top, layout[3].bottom), (8, 12));
}

#[test]
fn a_keep_can_cross_a_width_transition_but_never_a_page_break() {
    let run = |height| {
        let mut rows = body(6);
        // Heading, panel, caption, then one body row must all stay together.
        for row in &mut rows[3..] {
            row.locked = true;
        }
        book(&mut rows, height, 3..5, 0)
    };
    let layout = run(8).unwrap();
    // A non-final page interrupted inside a text run fills its left
    // column first. The next page starts with the heading at row 2.
    let pages: Vec<_> = layout
        .iter()
        .filter(|r| r.new_page)
        .map(|r| r.end)
        .collect();
    assert_eq!(pages, [2, 3]);
    assert!(matches!(
        run(7),
        Err(Error::Layout(typeset::Error::NoPagination))
    ));
}

#[test]
fn partial_search_matches_all_legal_column_splits() {
    let n = 7;
    for divisions in 0..1 << (n - 1) {
        for locked in [0, 0b100100, 0b100010] {
            let mut rows = body(n);
            for i in 1..n {
                if divisions & (1 << (i - 1)) == 0 {
                    rows[i].paragraph = rows[i - 1].paragraph;
                }
                rows[i].locked = locked & (1 << i) != 0;
            }
            rows[2].extra = 3;
            rows[3].before = 2;
            let metrics = metrics(20);
            let layout = Layout {
                lines: Lines::measure(&mut rows, metrics).unwrap(),
                metrics,
            };
            let band = Band {
                start: 0,
                end: n,
                wide: false,
            };
            for i in 0..n {
                for room in 1..=14 {
                    let mut actual = Vec::new();
                    layout.partial(i, band, n, room, |j| actual.push(j));
                    let expected: Vec<_> = (i + 1..n)
                        .filter(|&j| {
                            !layout.locked(j)
                                && layout
                                    .fit(
                                        Band {
                                            start: i,
                                            end: j,
                                            ..band
                                        },
                                        room,
                                        false,
                                        Aim::FillLeft,
                                    )
                                    .is_some()
                        })
                        .collect();
                    assert_eq!(
                        actual, expected,
                        "paragraphs={divisions} locks={locked} start={i} room={room}"
                    );
                }
            }
        }
    }
}

#[test]
#[ignore = "set YUMARK_FONTS to the directory containing HaranoAjiMincho-Regular.otf"]
fn spanning_geometry_notes_and_position_cache_follow_the_panel() {
    use crate::typeset::pdf::{
        Settings,
        mixed::{
            BookTrace, LineCache, Object,
            book::{Book, Columns},
            layout_book, pdf_target,
        },
    };
    let dir = std::path::PathBuf::from(std::env::var_os("YUMARK_FONTS").unwrap());
    let data = [std::fs::read(dir.join("HaranoAjiMincho-Regular.otf"))
        .unwrap()
        .into()];
    let mut book = Book::symmetric(Settings {
        width: 160.,
        height: 250.,
        margin_x: 20.,
        margin_y: 20.,
        size: 10.,
        leading: 16.,
        japanese: true,
        folios: false,
        ..Settings::default()
    });
    book.columns = Some(Columns {
        start: 0,
        gutter: 20.,
        before: 0,
    });
    let mut paragraphs = vec![Paragraph::default(); 8];
    for (p, word) in paragraphs
        .iter_mut()
        .zip(["甲", "乙", "丙", "", "題", "丁", "戊", "注"])
    {
        p.text(word);
    }
    paragraphs[3] = Paragraph::display(Object {
        id: 0,
        width: 8000,
        up: 1800,
        down: 0,
    });
    paragraphs[3].keep_next = true;
    paragraphs[4].keep_whole = true;
    paragraphs[7].bottom_at = Some((0, 0));
    let mut cache = LineCache::default();
    let mut render = |wide| {
        paragraphs[3].full_width = wide;
        paragraphs[4].full_width = wide;
        let mut positions = Vec::new();
        layout_book(
            &paragraphs,
            &data,
            &book,
            0.,
            100,
            pdf_target(|_, _, _, _, _, _| {}),
            BookTrace {
                placements: Some(&mut |p| positions.push(p)),
                phase: &mut |_| {},
            },
            Some(&mut cache),
        )?;
        positions.sort_by_key(|p| p.paragraph);
        Ok::<_, Error>((positions, cache.reused_paragraphs()))
    };
    let (p, _) = render(true).unwrap();
    assert_eq!(p.len(), 8);
    assert!(p.iter().all(|g| g.page == 0));
    assert_eq!((p[3].left, p[3].right), (40., 120.));
    assert_eq!(p[7].left, p[0].left);
    // A common edge at 50.370 points is reconstructed from different
    // f32 baselines. Round back to the planner's thousandths of a point.
    let edge = |v: f32| (1000. * v).round() as u32;
    assert!(p[7].top >= p[0].bottom);
    assert_eq!(edge(p[7].bottom), edge(p[3].top));
    assert_eq!(edge(p[2].bottom), edge(p[3].top));
    assert!(p[3].bottom <= p[4].top);
    assert!(p[4].bottom <= p[5].top && p[5].left < p[6].left);
    assert_eq!(render(true).unwrap(), (p.clone(), 8));
    assert!(matches!(
        render(false),
        Err(Error::Layout(typeset::Error::TooWide { paragraph: 3, .. }))
    ));
    assert_eq!(render(true).unwrap().0, p);

    // Column starts count body paragraphs only. An index in the appended
    // notes can still be within the full paragraph slice.
    paragraphs.push(paragraphs[7].clone());
    book.columns.as_mut().unwrap().start = 8;
    let invalid = layout_book(
        &paragraphs,
        &data,
        &book,
        0.,
        100,
        pdf_target(|_, _, _, _, _, _| {}),
        BookTrace {
            placements: None,
            phase: &mut |_| {},
        },
        None,
    );
    assert!(matches!(invalid, Err(Error::Geometry)));
}
