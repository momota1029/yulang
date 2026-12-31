use super::super::super::{book::ParagraphPenalties, cuts::Goals, tests::row};
use super::super::Layout;
use super::{NonZeroU32, Paragraph, Shaped};

// A column has room for four lines. Feed the same group markers as the
// manuscript, including two paragraphs that can wrap independently.
fn ends(columns: usize, lines: &[usize], markers: &[(usize, &str)]) -> Vec<usize> {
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
