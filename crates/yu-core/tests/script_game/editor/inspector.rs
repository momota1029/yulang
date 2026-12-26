use super::{IDLE, NONE, fs, island_script, play, session, window_thread};

#[path = "inspector/edits.rs"]
mod edits;

const WAIT: (&str, &str, &str) = (NONE, NONE, IDLE);
const RIGHT: (&str, &str, &str) = (NONE, NONE, "\tright\t");
const PAUSE: (&str, &str, &str) = (NONE, NONE, "\tp\t");
const SLIME: (&str, &str, &str) = ("456 216", NONE, IDLE);

#[test]
fn inspector_rows_use_the_given_origin_width_and_order_without_a_window() {
    window_thread(|| {
        let output = play(
            r#"use std::game::*
use std::mark::drawing::drawing
my info = inspection {title:"Ball", fields:[("Speed","12"),("At","3\t4")]}
say: inspector_height info
my pic = drawing 320 200: draw_inspector(pt 20 40,200,info)
say pic.contents"#,
            |_| panic!("drawing a report must not inspect the host"),
        );
        let labels: Vec<_> = output.split('\t').filter(|s| s.starts_with("T ")).collect();
        assert!(output.starts_with("112\n"));
        assert_eq!(labels.len(), 5);
        assert!(labels[0].ends_with("start Ball"));
        assert!(labels[1].starts_with("T 34.0 102.0 ") && labels[1].ends_with("start Speed"));
        assert!(labels[2].starts_with("T 206.0 102.0 ") && labels[2].ends_with("end 12"));
        assert!(labels[4].trim_end().ends_with("end 3 4"));
    });
}

#[test]
fn pause_freezes_a_partial_step_and_inspection_never_collects_or_spends_loot() {
    window_thread(|| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("walk.map");
        let sample = include_str!("../../../../../examples/window/slime_trail.map");
        fs::write(&path, sample).unwrap();
        let mut walking = String::new();
        session(
            &island_script(),
            &path,
            "play",
            &[
                RIGHT,
                WAIT,
                PAUSE,
                SLIME,
                ("100 120", NONE, "\tspace right\t"), // Inside the card. Ignore reset and movement.
                ("360 216", NONE, IDLE),              // The chest under the destination.
                ("360 18", NONE, IDLE),               // The HUD cannot clear the selection.
                ("630 414", NONE, IDLE),              // Resume. Eleven ticks of the walk remain.
                WAIT,
                WAIT,
                WAIT,
                SLIME,
                WAIT,
                PAUSE,
                RIGHT,
                WAIT,
                WAIT,
                WAIT,
                WAIT,
                ("312 216", NONE, IDLE), // The camera has moved one tile to the right.
                (NONE, NONE, "\te\t"),
                (NONE, NONE, "\te\t"),
            ],
            &[
                (10, "tone 1120.0 100 25.0 0.0"),
                (18, "tone 480.0 90 25.0 0.0"),
            ],
            move |i, pic| {
                assert_eq!(
                    pic.contains("PAUSED"),
                    matches!(i, 2..=6 | 11..=12 | 19),
                    "frame {i}"
                );
                if i == 20 {
                    assert!(pic.contains("ISLAND EDITOR"));
                    return;
                }
                let gems = usize::from((10..18).contains(&i));
                assert!(pic.contains(&format!("GEMS   {gems}")), "frame {i}");
                let world = pic
                    .split('\t')
                    .filter(|s| s.starts_with("G ") || s.starts_with("I "))
                    .collect::<String>();
                match i {
                    1 => walking = world.clone(),
                    2..=7 => assert_eq!(world, walking),
                    _ => (),
                }
                match i {
                    3 | 4 => {
                        assert!(pic.contains("SLIME") && pic.contains("Patrol  /  turn 1"));
                        assert!(pic.contains("end Wait") && pic.contains("end Caught"));
                    }
                    5 | 6 => assert!(pic.contains("CHEST") && pic.contains("end 1 gem")),
                    11 | 12 => {
                        assert!(pic.contains("Patrol  /  turn 2") && pic.contains("end Left"));
                        assert!(pic.contains("end 8, 6") && pic.contains("end 0 gems"));
                    }
                    18 => assert!(pic.contains("Slime defeated!")),
                    19 => assert!(pic.contains("end Opened") && pic.contains("end Already taken")),
                    _ => (),
                }
            },
        )
        .unwrap();
        assert_eq!(fs::read_to_string(path).unwrap(), sample);
    });
}

#[test]
fn the_second_slime_sees_the_tile_reserved_by_the_first() {
    window_thread(|| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("crowd.map");
        let sample = include_str!("../../../../../examples/window/slime_trail.map");
        fs::write(
            &path,
            sample.replace(".......C.E.....C.......", ".......E.E............."),
        )
        .unwrap();
        session(
            &island_script(),
            &path,
            "play",
            &[
                (NONE, NONE, "\tleft\t"),
                WAIT,
                WAIT,
                WAIT,
                WAIT,
                SLIME,
                ("360 216", NONE, IDLE),
                PAUSE,
                RIGHT,
                WAIT,
                WAIT,
                WAIT,
                WAIT,
                SLIME,
            ],
            &[],
            |i, pic| match i {
                5 => {
                    // (7,6) takes (8,6). The lantern at (10,6) also blocks (9,6).
                    assert!(pic.contains("end 9, 6") && pic.contains("end Wait"));
                    assert_eq!(pic.matches("end Blocked").count(), 2);
                }
                6 => assert!(pic.contains("end 7, 6") && pic.contains("end 8, 6")),
                13 => assert!(pic.contains("end 9, 6") && pic.contains("Patrol  /  turn 3")),
                _ => (),
            },
        )
        .unwrap();
    });
}

#[test]
fn a_paused_panel_only_queries_a_rule_on_selection_or_a_new_active_revision() {
    window_thread(|| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("watch.map");
        fs::write(
            &path,
            include_str!("../../../../../examples/window/slime_trail.map"),
        )
        .unwrap();
        let args = [
            "play".into(),
            path.to_str().unwrap().to_owned(),
            "--watch".into(),
        ];
        let mut queries = Vec::new();
        super::session_with_host(
            &island_script(),
            &args,
            &[("360 216", NONE, IDLE), WAIT, WAIT, WAIT, WAIT, PAUSE],
            &[],
            move |i, req| match req {
                "watch_rules examples/window/lantern_isles" => {
                    if i == 5 {
                        assert_eq!(queries, [0, 3]);
                    }
                    [
                        "Live 1",
                        "Checking 1",
                        "Error 1",
                        "Live 2",
                        "Live 2",
                        "Live 2",
                    ][i]
                        .into()
                }
                "rule_value chest 0" => {
                    queries.push(i);
                    if i < 3 { "1" } else { "3" }.into()
                }
                _ => panic!("unexpected request {req}"),
            },
            |i, pic| {
                assert!(pic.contains("GEMS   0"));
                assert_eq!(pic.contains("end 1 gem"), i < 3);
                assert_eq!(pic.contains("end 3 gems"), matches!(i, 3 | 4));
                assert_eq!(pic.contains("PAUSED"), i < 5);
            },
        )
        .unwrap();
    });
}
