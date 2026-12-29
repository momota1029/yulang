use super::{
    IDLE, NONE, PAUSE, RIGHT, SLIME, WAIT, fs, island_script, play, session, window_thread,
};

const CHEST: (&str, &str, &str) = ("360 216", NONE, IDLE);
const OPEN: (&str, &str, &str) = ("62 247", NONE, IDLE);
const ADD: (&str, &str, &str) = ("218 247", NONE, IDLE);
const FLIP: (&str, &str, &str) = ("62 331", NONE, IDLE);

#[test]
fn inspector_buttons_keep_their_payload_and_ignore_disabled_and_outside_clicks() {
    window_thread(|| {
        let result = play(
            r#"use std::game::*
enum command = move_by int | stop
use command::*
my button = inspector_control(pt 16 50,60,"Step",just: move_by 3)
my disabled = inspector_control(pt 85 50,60,"Stop",nil)
my check p = case inspector_action_at button p:
    just (move_by n) -> say n
    _ -> say "outside"
check: pt 16 50
check: pt 75 79
check: pt 76 50
check: pt 16 80
check: pt 15 60
case inspector_action_at(disabled,pt 90 60):
    nil -> say "disabled"
    just _ -> say "unexpected""#,
            |_| panic!("inspector buttons need no host"),
        );
        assert_eq!(result, "3\n3\noutside\noutside\noutside\ndisabled\n");
    });
}

#[test]
fn edits_affect_the_next_turn_but_never_the_saved_island() {
    window_thread(|| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("trial.map");
        let sample = include_str!("../../../../../../examples/window/slime_trail.map");
        fs::write(&path, sample).unwrap();
        const RUN: [(&str, &str, &str); 34] = {
            let mut f = [WAIT; 34];
            f[0] = CHEST;
            f[1] = ("151 247", NONE, IDLE); // Cannot spend below zero.
            f[2] = ("117 247", NONE, IDLE); // Gap between buttons.
            f[3] = OPEN;
            f[4] = ADD;
            f[5] = ADD;
            f[6] = SLIME;
            f[7] = FLIP;
            f[8] = PAUSE;
            f[9] = RIGHT; // Already open. The walk must not earn a reward or play a sound.
            f[14] = SLIME;
            f[15] = ("151 331", NONE, IDLE);
            f[16] = FLIP;
            f[17] = ("496 412", NONE, IDLE); // Restore only the second pause.
            f[18] = PAUSE;
            f[19] = RIGHT; // The encounter consumes one of the two edited gems.
            f[24] = ("312 216", NONE, IDLE);
            f[25] = ("505 247", NONE, IDLE); // Right-hand panel, close the chest.
            f[26] = (NONE, NONE, "\tz\t");
            f[27] = PAUSE;
            f[28] = (NONE, NONE, "\tspace\t");
            f[29] = CHEST;
            f[30] = SLIME;
            f[31] = FLIP;
            f[32] = (NONE, NONE, "\te\t");
            f[33] = (NONE, NONE, "\ts\t");
            f
        };
        session(
            &island_script(),
            &path,
            "play",
            &RUN,
            &[(23, "tone 480.0 90 25.0 0.0")],
            |i, pic| {
                assert_eq!(
                    pic.contains("Revert edits"),
                    matches!(i,3..=7 | 15..=16 | 25 | 31),
                    "frame {i}"
                );
                if i >= 32 {
                    assert!(pic.contains("ISLAND EDITOR"));
                    return;
                }
                let gems = match i {
                    4 | 15 | 16 | 23..=27 => 1,
                    5..=14 | 17..=22 => 2,
                    _ => 0,
                };
                assert!(pic.contains(&format!("GEMS   {gems}")), "frame {i}");
                match i {
                    0..=2 | 25 | 29 => assert!(pic.contains("end Closed")),
                    3..=5 | 24 | 26 => assert!(pic.contains("end Opened")),
                    6 | 16 | 30 => assert!(pic.contains("center Face left")),
                    7 | 14 | 17 | 31 => assert!(pic.contains("center Face right")),
                    15 => assert!(pic.contains("meet_enemy 1") && pic.contains("end 0 gems")),
                    23 => assert!(pic.contains("Slime defeated!")),
                    _ => (),
                }
            },
        )
        .unwrap();
        assert_eq!(fs::read_to_string(path).unwrap(), sample);
    });
}

#[test]
fn reverting_keeps_new_rules_and_works_after_deselecting_a_chest() {
    window_thread(|| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("watch.map");
        fs::write(
            &path,
            include_str!("../../../../../../examples/window/slime_trail.map"),
        )
        .unwrap();
        let args = [
            "play".into(),
            path.to_str().unwrap().to_owned(),
            "--watch".into(),
        ];
        let mut calls = Vec::new();
        const UNDO: (&str, &str, &str) = (NONE, NONE, "\tz\t");
        super::super::session_with_host(
            &island_script(),
            &args,
            &[
                CHEST,
                ADD,
                WAIT,
                WAIT,
                UNDO,
                OPEN,
                ("340 115", NONE, IDLE),
                UNDO,
                CHEST,
                PAUSE,
            ],
            &[],
            move |i, req| match req {
                "watch_rules examples/window/lantern_isles" => {
                    if i == 9 {
                        assert_eq!(calls, [0, 1, 3, 4, 8]);
                    }
                    match i {
                        0 | 1 => "Live 1",
                        2 => "Error 1",
                        _ => "Live 2",
                    }
                    .into()
                }
                "rule_value chest 0" | "rule_value chest 1" => {
                    calls.push(i);
                    let gems = usize::from(req.ends_with('1'));
                    (gems + if i < 3 { 1 } else { 4 }).to_string()
                }
                _ => panic!("unexpected request {req}"),
            },
            |i, pic| {
                assert_eq!(pic.contains("GEMS   1"), matches!(i, 1..=3));
                assert_eq!(pic.contains("Revert edits"), matches!(i, 1..=3 | 5 | 6));
                match i {
                    1 | 2 => assert!(pic.contains("end 2 gems")),
                    3 => assert!(pic.contains("end 5 gems")),
                    4 | 8 => assert!(pic.contains("end Closed") && pic.contains("end 4 gems")),
                    5 => assert!(pic.contains("end Opened")),
                    6 | 7 => assert!(!pic.contains("CHEST")),
                    _ => (),
                }
            },
        )
        .unwrap();
    });
}
