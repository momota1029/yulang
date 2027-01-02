use super::super::super::{Flex, Glue, book::ParagraphPenalties, cuts::Goals, tests::row};
use super::super::Layout;
use super::{NonZeroU32, Paragraph, Shaped};

fn article(columns: usize) -> Layout {
    let mut layout = Layout::default();
    let page = concat!(
        "js-v1 class=article em=10 zw=9.25 cv=16 leading=16 indent=9.25 ",
        "left=50 even=50 top=60 width=400 height=630 top_skip=10 parskip=0 ",
        "title=16 rule_only=0 rule_before=0 rule_after=0 sub_before=0 sub_after=0 ",
        "above=11 below=9 above_short=0 below_short=9 headsep=0 footskip=20 ",
        "cover=false custom=false open=0"
    );
    layout
        .record(0, &format!("{page} columns={columns}"))
        .unwrap();
    layout
}

// A column has room for four lines. Feed the same group markers as the
// manuscript, including two paragraphs that can wrap independently.
fn ends(columns: usize, lines: &[usize], markers: &[(usize, &str)]) -> Vec<usize> {
    let mut layout = article(columns);
    for &(index, marker) in markers {
        layout.record(index, marker).unwrap();
    }
    let mut ps = Vec::new();
    let mut shaped = Vec::new();
    let mut rows = Vec::new();
    for (i, &count) in lines.iter().enumerate() {
        ps.push(Paragraph {
            line_pitch: NonZeroU32::new(16_000),
            composition: layout.blocks.remove(&i).unwrap_or_default(),
            ..Paragraph::default()
        });
        shaped.push(Shaped::default());
        for j in 0..count {
            let mut r = row(8_000, 2_000);
            r.paragraph = i;
            r.glyphs = j..j + 1;
            rows.push(r);
        }
    }
    layout
        .style
        .unwrap()
        .pages(
            &mut rows,
            &ps,
            &shaped,
            62_000,
            ParagraphPenalties::LATEX,
            &Goals::default(),
        )
        .unwrap()
        .into_iter()
        .map(|r| r.end)
        .collect()
}

#[test]
fn abstract_keeps_its_topsep_after_title_notes() {
    use super::{Author, Body, Date, SummaryTitle, Title};
    let distance = |columns, last, next, insertions: [u64; 3]| {
        let style = article(columns).style.unwrap();
        let ps = [Title, Author, last, next].map(|role| {
            let mut p = Paragraph {
                line_pitch: NonZeroU32::new(16_000),
                ..Paragraph::default()
            };
            p.composition.role = role;
            p
        });
        let shaped = [(); 4].map(|_| Shaped::default());
        let mut rows = [(); 4].map(|_| row(8000, 2000));
        for (i, r) in rows.iter_mut().enumerate() {
            r.paragraph = i;
            r.extra = insertions.get(i).copied().unwrap_or(0);
        }
        style.chain(&mut rows, &ps, &shaped, 200_000, true).unwrap();
        rows[3].baseline - rows[2].baseline
    };
    for last in [Author, Date] {
        for (columns, next, extra) in [(1, SummaryTitle, 8000), (2, SummaryTitle, 0), (1, Body, 0)]
        {
            let plain = distance(columns, last, next, [0; 3]);
            for notes in [[9000, 0, 0], [0, 9000, 0], [9000, 9000, 0]] {
                assert_eq!(distance(columns, last, next, notes), plain + extra);
            }
        }
    }
}

#[test]
fn opening_display_keeps_its_own_below_skip() {
    let mut style = article(1).style.unwrap();
    style.xe = 10;
    style.indent = 15.;
    style.zw = 10.;
    style.below_short = 6.;
    style.below = 10.;
    let mut ps = [(); 2].map(|_| Paragraph {
        line_pitch: NonZeroU32::new(16_000),
        ..Paragraph::default()
    });
    ps[0].composition.role = super::Display;
    let mut shaped = [(); 2].map(|_| Shaped::default());
    // At 10pt, the empty line occupies 15pt plus two 10pt quads.
    for (inset, aligned, tag, skip) in [
        (3501., false, 0., 6000),
        (3500., false, 0., 10000),
        (10000., true, 0., 10000),
        (10000., false, 4., 0),
    ] {
        ps[0].composition.ams_first = aligned;
        shaped[0].tag_offset = tag;
        let mut rows = [row(8000, 2000), row(8000, 2000)];
        rows[0].inset = inset;
        rows[1].paragraph = 1;
        style.chain(&mut rows, &ps, &shaped, 90_000, true).unwrap();
        assert_eq!(rows[1].baseline, 16_000 + super::mp(tag) + skip);
    }
}

#[test]
fn a_single_align_row_commits_its_depth_before_the_page_break() {
    let style = article(1).style.unwrap();
    let mut ps = [(); 3].map(|_| Paragraph {
        line_pitch: NonZeroU32::new(16_000),
        ..Paragraph::default()
    });
    ps[1].composition.role = super::Display;
    ps[1].composition.ams_first = true;
    let shaped = [(); 3].map(|_| Shaped::default());
    let mut rows = [row(8000, 2000), row(14000, 13000), row(8000, 2000)];
    for (i, r) in rows.iter_mut().enumerate() {
        r.paragraph = i;
    }
    let pages = style
        .pages(
            &mut rows,
            &ps,
            &shaped,
            48_000,
            ParagraphPenalties::LATEX,
            &Goals::default(),
        )
        .unwrap();
    assert_eq!(pages[0].end, 2);
    // With a 10pt top skip and 13pt final depth, the natural
    // baseline distance of 27pt must shrink by 2pt.
    assert_eq!(rows[1].baseline - rows[0].baseline, 25_000);
}

#[test]
fn a_proof_box_after_a_deep_display_can_start_the_next_page() {
    let mut layout = article(1);
    let mut ps = [(); 3].map(|_| Paragraph {
        line_pitch: NonZeroU32::new(16_000),
        ..Paragraph::default()
    });
    ps[1].composition.role = super::Display;
    ps[1].composition.ams_first = true;
    let fixed = Flex {
        order: 0,
        weight: 1,
        limit: Some(0),
    };
    let mark = Glue {
        width: 778,
        stretch: fixed,
        shrink: fixed,
        keep: true,
    };
    let p = &mut ps[2];
    layout.record(2, "qed-row").unwrap();
    p.glue(
        Glue {
            width: 1000,
            stretch: Flex {
                limit: None,
                ..fixed
            },
            ..mark
        },
        None,
    );
    layout.line_mark(2, p.text.len(), "qed 399").unwrap();
    p.glue(mark, None);
    layout.line_mark(2, p.text.len(), "end").unwrap();
    p.composition = layout.blocks.remove(&2).unwrap();
    let mut dims = [(1000., 0, 0); 2];
    p.measure_proof_boxes(&mut dims, 0.01);
    assert_eq!(dims, [(1000., 0, 0), (1000., 6750, 0)]);

    let style = layout.style.unwrap();
    let first_page = |capacity| {
        let mut rows = [row(8000, 2000), row(14000, 13000), row(dims[1].1, 0)];
        for (i, r) in rows.iter_mut().enumerate() {
            r.paragraph = i;
        }
        let shaped = [(); 3].map(|_| Shaped::default());
        style
            .pages(
                &mut rows,
                &ps,
                &shaped,
                capacity,
                ParagraphPenalties::LATEX,
                &Goals::default(),
            )
            .unwrap()[0]
            .end
    };
    // The two display skips can shrink by 8pt. The final line needs
    // 13pt depth + 1pt lineskip + 6.75pt height instead of a 16pt pitch.
    assert_eq!(first_page(59_749), 2);
    assert_eq!(first_page(59_750), 3);
}

#[test]
fn samepage_includes_wrapped_lines_and_stops_at_the_group_boundary() {
    let group = "group same";
    let end = "endgroup";
    for columns in [1, 2] {
        assert_eq!(ends(columns, &[2, 4], &[]), [4, 6]);
        assert_eq!(
            ends(columns, &[2, 4], &[(1, group), (2, end)]),
            [2, 6],
            "{columns} columns"
        );
        assert_eq!(ends(columns, &[2, 2, 2], &[(1, group), (3, end)]), [2, 6]);
        let adjacent = [(0, group), (2, end), (2, group), (3, end)];
        assert_eq!(ends(columns, &[2, 2, 2], &adjacent), [4, 6]);
        let nested = [(1, group), (2, group), (3, end), (3, end)];
        assert_eq!(ends(columns, &[2, 2, 2], &nested), [2, 6]);
        let explicit = [(0, group), (1, "next"), (2, end)];
        assert_eq!(ends(columns, &[2, 2], &explicit), [2, 4]);
    }
}

#[test]
fn oversized_samepage_can_still_fill_a_fresh_sheet() {
    for columns in [1, 2] {
        assert_eq!(
            ends(columns, &[6], &[(0, "group same"), (1, "endgroup")]),
            [4, 6]
        );
        assert_eq!(
            ends(columns, &[1; 6], &[(0, "group same"), (6, "endgroup")]),
            [4, 6]
        );
    }
}
