use super::*;
use Kind::{Embedding, Literal, Spelling};
use Step::{Boundary, Moved};

fn site(range: Range<usize>, kind: Kind, row: usize, left: f32, right: f32) -> Site {
    Site {
        range,
        kind,
        paragraph: 0,
        row,
        left,
        right,
        top: 0.125,
        bottom: 0.25,
    }
}

fn navigation(sites: &[Site]) -> Navigation {
    Navigation::new(sites.iter().enumerate().map(|(i, s)| (i, "main", 0, s)))
}

fn moved(index: usize, right: bool, through: bool, aim: Option<f32>) -> Option<Step> {
    Some(Moved {
        index,
        right,
        through,
        aim,
    })
}

#[test]
fn hit_prefers_editable_ranges_then_the_smallest_source_and_keeps_original_indices() {
    let entries = [
        site(0..1, Embedding, 0, 0., 1.),
        site(4..10, Literal, 0, 0., 0.75),
        site(4..7, Spelling, 0, 0.25, 0.75),
        site(7..10, Literal, 0, 0.75, 1.),
    ];
    assert_eq!(hit(&entries, 0.125, 0.25).unwrap().range, 4..10);
    assert_eq!(hit(&entries, 0.75, 0.125).unwrap().range, 4..7);
    assert_eq!(
        hit_index([(31, &entries[0]), (91, &entries[2])], 0.5, 0.2),
        Some(91)
    );
    assert!(hit(&entries, 0.75, 0.5).is_none());
}

#[test]
fn pin_disambiguates_a_soft_wrap_and_horizontal_steps_skip_the_shared_byte() {
    let nav = navigation(&[
        site(0..3, Literal, 0, 0.5, 0.75),
        site(3..4, Literal, 1, 0., 0.25),
    ]);
    assert_eq!(
        nav.step("main", 0, "ArrowRight", None, Some(0.5)),
        moved(0, true, false, None)
    );
    assert_eq!(
        nav.step("main", 3, "ArrowRight", Some((0, true)), None),
        moved(1, true, false, None)
    );
    assert_eq!(
        nav.step("main", 3, "ArrowLeft", Some((1, false)), None),
        moved(0, false, false, None)
    );
    // The ordinary unpinned cursor chooses the beginning of the next row.
    assert_eq!(
        nav.step("main", 3, "ArrowUp", None, None),
        moved(0, false, false, Some(0.))
    );
    assert_eq!(
        nav.step("main", 3, "ArrowUp", Some((0, true)), None),
        Some(Boundary)
    );
    assert_eq!(
        nav.step("main", 3, "ArrowDown", Some((0, true)), None),
        moved(1, true, false, Some(0.75))
    );
}

#[test]
fn a_command_rendered_as_multiple_glyphs_has_two_outer_edges() {
    let nav = navigation(&[
        site(0..1, Literal, 0, 0., 0.1),
        site(1..8, Embedding, 0, 0.1, 0.2),
        site(1..8, Embedding, 0, 0.2, 0.3),
        site(1..8, Embedding, 0, 0.3, 0.5),
        site(8..9, Literal, 0, 0.5, 0.6),
        site(9..10, Literal, 1, 0., 0.5),
    ]);
    assert_eq!(
        nav.step("main", 1, "ArrowRight", None, None),
        moved(3, true, true, None)
    );
    assert_eq!(
        nav.step("main", 8, "ArrowLeft", None, None),
        moved(1, false, true, None)
    );
    assert_eq!(
        nav.step("main", 8, "ArrowRight", Some((3, true)), None),
        moved(4, true, false, None)
    );
    assert_eq!(
        nav.step("main", 8, "ArrowDown", Some((3, true)), None),
        moved(5, true, false, Some(0.5))
    );
    assert_eq!(
        nav.step("main", 10, "ArrowUp", None, None),
        moved(3, true, false, Some(0.5))
    );
}

#[test]
fn vertical_aim_survives_a_short_row_and_resets_on_horizontal_movement() {
    let nav = navigation(&[
        site(0..1, Literal, 0, 0., 0.75),
        site(1..2, Literal, 1, 0., 0.25),
        site(2..3, Literal, 2, 0., 0.25),
        site(3..4, Literal, 2, 0.25, 0.75),
    ]);
    assert_eq!(
        nav.step("main", 1, "ArrowDown", Some((0, true)), None),
        moved(1, true, false, Some(0.75))
    );
    assert_eq!(
        nav.step("main", 2, "ArrowDown", Some((1, true)), Some(0.75)),
        moved(3, true, false, Some(0.75))
    );
    assert_eq!(
        nav.step("main", 4, "ArrowLeft", None, Some(0.75)),
        moved(3, false, false, None)
    );
}

#[test]
fn paragraph_gaps_and_file_changes_stop_before_entering_an_embedding() {
    let first = site(0..1, Literal, 0, 0., 0.5);
    let second = Site {
        paragraph: 1,
        ..site(4..7, Embedding, 0, 0., 0.5)
    };
    let chapter = site(7..10, Embedding, 0, 0., 0.5);
    let nav = Navigation::new([
        (8, "main", 0, &first),
        (9, "main", 0, &second),
        (10, "chapter", 1, &chapter),
    ]);
    assert_eq!(
        nav.step("main", 1, "ArrowRight", None, None),
        moved(9, false, false, None)
    );
    assert_eq!(
        nav.step("main", 4, "ArrowRight", None, None),
        moved(9, true, true, None)
    );
    assert_eq!(
        nav.step("main", 4, "ArrowLeft", None, None),
        moved(8, true, false, None)
    );
    assert_eq!(
        nav.step("main", 7, "ArrowRight", None, None),
        moved(10, false, false, None)
    );
    assert_eq!(
        nav.step("chapter", 7, "ArrowLeft", None, None),
        moved(9, true, false, None)
    );
}

#[test]
fn hidden_overlays_are_excluded_without_renumbering_visible_sites() {
    let one = site(10..11, Literal, 0, 0., 0.25);
    let two = site(11..12, Literal, 0, 0.25, 0.5);
    let entries = [
        (0, "main", 0, &one),
        (1, "main", 1, &one),
        (2, "main", 1, &two),
    ];
    let nav = Navigation::new(entries.into_iter().filter(|e| e.2 == 1));
    assert_eq!(
        nav.step("main", 10, "ArrowRight", None, None),
        moved(1, true, false, None)
    );
    assert_eq!(
        nav.step("main", 10, "ArrowUp", Some((0, false)), None),
        Some(Boundary)
    );
    assert_eq!(
        nav.step("main", 10, "ArrowLeft", None, None),
        Some(Boundary)
    );
    assert_eq!(
        nav.step("main", 12, "ArrowRight", None, None),
        Some(Boundary)
    );
    assert_eq!(nav.step("main", 5, "ArrowRight", None, None), None);
    assert_eq!(nav.step("other", 10, "ArrowRight", None, None), None);
    assert_eq!(nav.step("main", 10, "Tab", None, None), None);
}

#[test]
fn an_enclosing_command_does_not_add_stops_to_a_literal() {
    let nav = navigation(&[
        site(0..14, Embedding, 0, 0., 0.1),
        site(4..5, Literal, 0, 0., 0.1),
        site(5..6, Literal, 0, 0.1, 0.2),
        site(0..14, Embedding, 0, 0.1, 0.2),
    ]);
    assert_eq!(
        nav.step("main", 4, "ArrowRight", None, None),
        moved(1, true, false, None)
    );
    assert_eq!(
        nav.step("main", 5, "ArrowRight", Some((1, true)), None),
        moved(2, true, false, None)
    );
    assert_eq!(
        nav.step("main", 6, "ArrowRight", None, None),
        Some(Boundary)
    );
}

#[test]
fn an_inner_edge_wins_over_an_outer_command_in_either_display_order() {
    // A proof can generate a heading before its text or a mark after it.
    // Neither owns the caret at an inner formula or body character.
    for prefix in [false, true] {
        let mut sites = vec![
            site(20..33, Embedding, 0, 0.2, 0.4),
            site(34..37, Literal, 0, 0.4, 0.5),
        ];
        if prefix {
            sites.insert(0, site(0..60, Embedding, 0, 0., 0.2));
        } else {
            sites.push(site(0..60, Embedding, 0, 0.5, 0.7));
        }
        let nav = navigation(&sites);
        let formula = usize::from(prefix);
        for (i, through) in [(formula, true), (formula + 1, false)] {
            let range = &sites[i].range;
            assert_eq!(
                nav.step("main", range.start, "ArrowRight", None, None),
                moved(i, true, through, None)
            );
            assert_eq!(
                nav.step("main", range.end, "ArrowLeft", None, None),
                moved(i, false, through, None)
            );
        }
    }
}
