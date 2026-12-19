use super::*;
use crate::{Area, Panel};

struct Sheet {
    area: Area,
    sites: Vec<Site>,
    index: usize,
    final_step: usize,
}

impl Sheet {
    fn page(&self) -> Page<'_> {
        Page {
            source: "AB!C",
            area: &self.area,
            sites: &self.sites,
            index: self.index,
            final_step: self.final_step,
            width_pt: 100.,
            height_pt: 100.,
        }
    }
}

fn panel(x: u32, y: u32, width: u32, height: u32) -> Panel {
    Panel {
        page: 0,
        first: 1,
        end: 3,
        x,
        y,
        width,
        height,
        wrap: true,
        source: None,
    }
}

fn sheet(wrap: bool) -> Sheet {
    let site = |range, kind, paragraph, left, right, top, bottom| Site {
        range,
        kind,
        paragraph,
        row: paragraph,
        left,
        right,
        top,
        bottom,
    };
    Sheet {
        index: 0,
        final_step: 0,
        area: Area {
            left: [0., 0.],
            width: 100.,
            bottom: 100.,
            leading: 10.,
            em: 10.,
            columns_at: None,
            gutter: 0.,
            wide: vec![],
            panels: vec![
                Panel {
                    page: 1,
                    first: 8,
                    end: 10,
                    wrap: false,
                    ..panel(0, 0, 40, 40)
                },
                Panel {
                    wrap,
                    ..panel(60, 10, 40, 30)
                },
            ],
        },
        sites: vec![
            // The enclosing command and the literal share their placement.
            site(0..4, Kind::Embedding, 0, 0., 0.1, 0.1, 0.2),
            site(0..1, Kind::Literal, 0, 0., 0.1, 0.1, 0.2),
            site(1..2, Kind::Literal, 0, 0.1, 0.2, 0.1, 0.2),
            site(2..3, Kind::Embedding, 2, 0.6, 1., 0.3, 0.4),
            site(3..4, Kind::Literal, 3, 0., 0.1, 0.3, 0.4),
        ],
    }
}

#[test]
fn fixed_picture_retains_its_pixels_and_source_when_the_next_paragraph_moves() {
    let sheet = sheet(true);
    let page = sheet.page();
    let edited = "AあいうえおB!C";
    let projection = project(&page, edited.into(), edited.find('B').unwrap(), None).unwrap();
    let lookup = |needle: &str| {
        projection
            .sites
            .iter()
            .find(|s| &edited[s.range.clone()] == needle)
            .unwrap()
    };
    assert_eq!(lookup("A").kind, Kind::Literal);
    assert_eq!(lookup("B").top, 0.2);
    assert_eq!(lookup("!").top, 0.3);
    assert_eq!(lookup("C").top, 0.4);
    let panels = Panels::on(&page, page.area, 0).unwrap();
    let check = |rect: Rect| assert!(!panels.intersects(rect), "paint over panel: {rect:?}");
    for op in projection.ops {
        match op {
            Op::Clear(rect) | Op::Text { rect, .. } => check(rect),
            Op::Copy { from, left, top } => {
                check(from);
                check(Rect {
                    left,
                    top,
                    right: left + (from.right - from.left),
                    bottom: top + (from.bottom - from.top),
                });
            }
        }
    }
}

#[test]
fn future_pictures_reserve_space_but_only_visible_overlays_block_reflow() {
    let mut sheet = sheet(true);
    sheet.final_step = 1;
    sheet.sites.retain(|site| site.paragraph != 2);
    let area = &mut sheet.area;
    // Both the picture and the overlay are revealed at the second step.
    area.panels[1].page = 1;
    let edit = "AあいうえおB!C";
    let reflow = |page: &Page| project(page, edit.into(), edit.find('B').unwrap(), None);
    let projection = reflow(&sheet.page()).unwrap();
    let b = projection
        .sites
        .iter()
        .find(|s| &edit[s.range.clone()] == "B")
        .unwrap();
    assert_eq!(b.top, 0.2);
    assert!(projection.sites.iter().all(|s| s.right <= 0.6));
    sheet.index = 1;
    assert!(reflow(&sheet.page()).is_none());
    sheet.area.panels.remove(0);
    let visible = reflow(&sheet.page()).unwrap();
    // Both the edited text and the following paragraph must stay in place.
    let positions = |p: &Projection| {
        p.sites
            .iter()
            .map(|s| (s.range.clone(), s.left, s.top, s.right, s.bottom))
            .collect::<Vec<_>>()
    };
    assert_eq!(positions(&visible), positions(&projection));
}

#[test]
fn keep_last_image_for_overlays_fixed_contents_and_colliding_following_lines() {
    assert!(project(&sheet(false).page(), "AうB!C".into(), 4, None).is_none());
    assert!(project(&sheet(true).page(), "AB?C".into(), 3, None).is_none());
    let mut sheet = sheet(true);
    // A formerly unobstructed lower line cannot be shifted into the panel.
    sheet.area.panels = vec![panel(0, 40, 40, 30)];
    assert!(project(&sheet.page(), "AあいうえおかきくけこB!C".into(), 31, None).is_none());
}

#[test]
fn openings_use_the_first_widest_gap_across_overlaps() {
    let sheet = sheet(true);
    let page = sheet.page();
    let mut area = page.area.clone();
    area.panels = vec![
        Panel {
            end: 2,
            ..panel(50, 0, 40, 10)
        },
        Panel {
            first: 2,
            ..panel(10, 0, 45, 20)
        },
    ];
    let panels = Panels::on(&page, &area, 0).unwrap();
    let line = Rect {
        left: 0.,
        right: 1.,
        top: 0.,
        bottom: 0.1,
    };
    assert_eq!(panels.band(line), (0., 0.1, Some(0.1)));
    assert_eq!(panels.band(line.shifted(0.1)), (0.55, 1., Some(0.2)));
    assert_eq!(panels.band(line.shifted(0.2)), (0., 1., None));
}

#[test]
fn a_panel_spanning_the_whole_frame_skips_to_its_bottom_or_waits_for_layout() {
    let mut sheet = sheet(true);
    let edit = "AあいうえおかきくけこB!C";
    sheet.area.panels = vec![panel(0, 20, 100, 15)];
    let projection = project(&sheet.page(), edit.into(), 31, None).unwrap();
    let b = projection
        .sites
        .iter()
        .find(|s| &edit[s.range.clone()] == "B")
        .unwrap();
    assert_eq!(b.top, 0.35);
    sheet.area.panels[0].height = 78;
    assert!(project(&sheet.page(), edit.into(), 31, None).is_none());
}

#[test]
fn measured_advances_are_per_inserted_grapheme_and_fall_back_individually() {
    let sheet = sheet(true);
    let edit = "Ae\u{301}👩‍🔬xB!C";
    let mut measured = Vec::new();
    let projection = project_with(
        &sheet.page(),
        edit.into(),
        edit.find('B').unwrap(),
        None,
        |g| {
            measured.push(g.to_owned());
            match g {
                "e\u{301}" => Some(0.25),
                "👩‍🔬" => Some(0.75),
                _ => None,
            }
        },
    )
    .unwrap();
    assert_eq!(measured, ["e\u{301}", "👩‍🔬", "x"]);
    let sites = &projection.sites;
    for (site, text) in sites[1..4].iter().zip(measured) {
        assert_eq!(&edit[site.range.clone()], text);
    }
    assert_eq!(sites[1].left, 0.1);
    assert_eq!(sites[1].right, 0.125);
    assert_eq!(sites[2].right, 0.2);
    assert!((sites[3].right - 0.257).abs() < 0.00001);
    assert_eq!(&edit[sites[4].range.clone()], "B");
}

#[test]
fn editing_a_later_paragraph_keeps_the_earlier_sites_first() {
    let sheet = sheet(true);
    let edit = "AB!XC";
    let projection = project(&sheet.page(), edit.into(), 4, None).unwrap();
    let literals: Vec<_> = projection
        .sites
        .iter()
        .filter(|s| s.kind == Kind::Literal)
        .map(|s| &edit[s.range.clone()])
        .collect();
    assert_eq!(literals, ["A", "B", "X", "C"]);
}

#[test]
fn expanding_a_command_before_its_reveal_arrives_replaces_the_entire_cluster() {
    let mut sheet = sheet(true);
    sheet.sites.drain(1..3);
    sheet.sites[0].range = 0..2;
    let edit = "A界B!C";
    let projection = project(&sheet.page(), edit.into(), 4, Some(0..5)).unwrap();
    assert_eq!(projection.sites[1].range, 1..4);
    assert!(
        projection.sites[..3]
            .iter()
            .all(|s| s.kind == Kind::Spelling)
    );
    assert!(
        projection
            .ops
            .iter()
            .any(|op| matches!(op, Op::Text { text, .. } if text == "A界B"))
    );
}

#[test]
fn invalid_utf8_boundaries_and_stale_source_maps_keep_the_last_good_frame() {
    let mut sheet = sheet(true);
    let page = sheet.page();
    let edit = "AあB!C";
    for head in [2, 3, usize::MAX] {
        assert!(project(&page, edit.into(), head, None).is_none());
    }
    for range in [2..4, 1..2, 1..usize::MAX, Range { start: 4, end: 1 }] {
        assert!(project(&page, edit.into(), 4, Some(range)).is_none());
    }
    let multi = Page {
        source: "あB",
        sites: &page.sites[1..2],
        ..page
    };
    assert!(project(&multi, "あxB".into(), 3, None).is_none());
    sheet.sites[1].range.end = usize::MAX;
    assert!(project(&sheet.page(), edit.into(), 4, None).is_none());
}

#[test]
fn editing_inside_a_ligature_redraws_the_full_cluster_and_preserves_byte_offsets() {
    let mut sheet = sheet(true);
    sheet.sites.drain(0..2);
    sheet.sites[0].range = 0..2;
    let page = Page {
        source: "fi!C",
        ..sheet.page()
    };
    let edited = "f界i!C";
    let p = project(&page, edited.into(), 4, None).unwrap();
    assert_eq!(p.removed, 0..2);
    assert_eq!(p.inserted, 0..5);
    assert!(
        p.ops
            .iter()
            .any(|op| matches!(op, Op::Text { text, .. } if text == "f界i"))
    );
    assert_eq!(
        p.sites
            .iter()
            .map(|s| &edited[s.range.clone()])
            .collect::<Vec<_>>(),
        ["f", "界", "i", "!", "C"]
    );
}

#[test]
fn caret_must_be_a_byte_boundary_even_within_a_shared_multibyte_prefix() {
    let mut sheet = sheet(true);
    sheet.sites.truncate(1);
    sheet.sites[0].range = 0..3;
    let page = Page {
        source: "界",
        ..sheet.page()
    };
    assert!(project(&page, "界x".into(), 1, None).is_none());
    assert!(project(&page, "界x".into(), 4, None).is_some());
}

#[test]
fn edited_display_preserves_hard_breaks_and_centers_each_row_with_its_caret_stops() {
    let mut sheet = sheet(true);
    sheet.area.panels.clear();
    let old = "$$:a\nx\n$$";
    let new = "$$:a\nx+2\n$$";
    sheet.sites.truncate(1);
    sheet.sites[0].range = 0..5;
    let closed = Page {
        source: "$$x$$",
        ..sheet.page()
    };
    sheet.sites = project(&closed, old.into(), 4, Some(0..old.len()))
        .unwrap()
        .sites;
    let page = Page {
        source: old,
        ..sheet.page()
    };
    let preview = project(&page, new.into(), 8, Some(0..new.len())).unwrap();
    let mut rows = preview.sites.chunk_by(|a, b| a.row == b.row);
    let mut text = vec![];
    for op in &preview.ops {
        let Op::Text { rect, text: raw } = op else {
            continue;
        };
        text.push(raw.as_str());
        let row = rows.next().unwrap();
        assert!((rect.left + rect.right - 1.).abs() < 1e-6);
        assert_eq!(row.first().unwrap().left, rect.left);
        assert_eq!(row.last().unwrap().right, rect.right);
    }
    assert_eq!(text, ["$$:a", "x+2", "$$"]);
    assert!(rows.next().is_none());
    assert_eq!(preview.shift, 0.);
}
