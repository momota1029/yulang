use super::{IDLE, NONE, fs, island_script, session, session_with_host, window_thread};

const SAMPLE: &str = include_str!("../../../../../examples/window/slime_trail.map");
const WAIT: (&str, &str, &str) = (NONE, NONE, IDLE);
const RIGHT: (&str, &str, &str) = (NONE, NONE, "\tright\t");
const BACK: (&str, &str, &str) = (NONE, NONE, "\tr\t");
const NEXT: (&str, &str, &str) = (NONE, NONE, "\tf\t");
const PAUSE: (&str, &str, &str) = (NONE, NONE, "\tp\t");
const SLIME: (&str, &str, &str) = ("456 216", NONE, IDLE);
const ADD: (&str, &str, &str) = ("218 331", NONE, IDLE);
const LOOT: &str = "tone 1120.0 100 25.0 0.0";
const WIN: &str = "tone 480.0 90 25.0 0.0";

#[test]
fn a_held_walk_can_branch_at_the_chest_before_the_next_step() {
    window_thread(|| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("fork.map");
        fs::write(&path, SAMPLE).unwrap();
        const RUN: [(&str, &str, &str); 30] = {
            let mut f = [WAIT; 30];
            f[0] = RIGHT;
            f[4] = (NONE, NONE, "right\t\t"); // Start the second walk on the same frame.
            f[9] = BACK;
            f[10] = NEXT;
            f[11] = ("218 414", NONE, IDLE); // Select the first and middle marks.
            f[12] = ("338 414", NONE, IDLE);
            f[13] = SLIME;
            f[14] = ("142 414", NONE, IDLE); // Next clears the old card.
            f[15] = ("52 414", NONE, IDLE);
            f[16] = ("630 414", NONE, IDLE); // Branch, then pause before moving.
            f[17] = PAUSE;
            f[18] = NEXT;
            f[19] = PAUSE;
            f[20] = (NONE, NONE, "\tleft\t");
            f[25] = BACK;
            f[26] = NEXT;
            f[27] = PAUSE;
            f[28] = (NONE, NONE, "\tspace\t");
            f[29] = BACK;
            f
        };
        session(
            &island_script(),
            &path,
            "play",
            &RUN,
            &[(4, LOOT), (8, WIN)],
            |i, pic| {
                let gem = matches!(i, 4..=7 | 9 | 12..=13 | 15..=27);
                assert_eq!(pic.contains("GEMS   1"), gem, "frame {i}");
                assert_eq!(pic.contains("SLIME"), i == 13);
                match i {
                    9 | 12 | 13 | 15 | 25 => {
                        assert!(pic.contains("center 2 / 3") && pic.contains("-0.16 s"));
                        assert!(pic.contains("Branch"));
                    }
                    10 | 14 | 26 => assert!(pic.contains("center 3 / 3")),
                    11 => assert!(pic.contains("center 1 / 3") && pic.contains("-0.32 s")),
                    16 | 19 => assert!(pic.contains("Treasure found!")),
                    17 | 18 => assert!(pic.contains("center 2 / 2")),
                    24 => assert!(pic.contains("Find gems to defeat slimes")),
                    29 => assert!(pic.contains("PAUSED") && !pic.contains("Back")),
                    _ => (),
                }
            },
        )
        .unwrap();
        assert_eq!(fs::read_to_string(path).unwrap(), SAMPLE);
    });
}

#[test]
fn rewind_after_capture_allows_a_new_encounter_with_an_edited_inventory() {
    window_thread(|| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("caught.map");
        let empty = SAMPLE.replace(".......C.E.....C.......", ".........E.....C.......");
        fs::write(&path, &empty).unwrap();
        const RUN: [(&str, &str, &str); 29] = {
            let mut f = [WAIT; 29];
            f[0] = RIGHT;
            f[4] = RIGHT;
            f[9] = BACK;
            f[10] = SLIME;
            f[11] = ADD;
            f[12] = BACK; // Pending edits stay at the selected checkpoint.
            f[13] = (NONE, NONE, "\tz\t");
            f[14] = NEXT; // Reverting edits preserves the old future.
            f[15] = BACK;
            f[16] = SLIME;
            f[17] = ADD;
            f[18] = PAUSE;
            f[19] = RIGHT;
            f[24] = BACK;
            f[25] = BACK; // Before the edit, at the same time.
            f[26] = (NONE, NONE, "\te\t");
            f[27] = (NONE, NONE, "\te\t");
            f[28] = BACK;
            f
        };
        session(
            &island_script(),
            &path,
            "play",
            &RUN,
            &[(8, "tone 140.0 210 25.0 0.0"), (23, WIN)],
            |i, pic| {
                let gem = matches!(i, 11 | 12 | 17..=22 | 24);
                assert_eq!(pic.contains("GEMS   1"), gem, "frame {i}");
                match i {
                    8 => assert!(pic.contains("Caught!")),
                    10 | 13 | 16 => assert!(pic.contains("end Caught")),
                    11 | 12 | 17 => {
                        assert!(pic.contains("Revert edits") && pic.contains("end 0 gems"))
                    }
                    14 => assert!(pic.contains("center 3 / 3")),
                    23 => assert!(pic.contains("Slime defeated!")),
                    24 => assert!(pic.contains("center 3 / 4")),
                    25 => assert!(pic.contains("center 2 / 4")),
                    26 => assert!(pic.contains("ISLAND EDITOR")),
                    28 => assert!(!pic.contains("Back")),
                    _ => (),
                }
            },
        )
        .unwrap();
        assert_eq!(fs::read_to_string(path).unwrap(), empty);
    });
}

#[test]
fn scrubbing_a_partial_step_is_silent_and_only_play_uses_the_new_reward() {
    window_thread(|| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("partial.map");
        fs::write(&path, SAMPLE).unwrap();
        let args = [
            "play".to_string(),
            path.to_str().unwrap().to_owned(),
            "--watch".to_string(),
        ];
        let mut walk = String::new();
        let mut rewards = Vec::new();
        session_with_host(
            &island_script(),
            &args,
            &[
                RIGHT, WAIT, PAUSE, BACK, NEXT, PAUSE, WAIT, WAIT, WAIT, // Loot on frame 8.
                BACK, NEXT, BACK, PAUSE, WAIT, WAIT, WAIT, // Walk the last 11 ticks again.
            ],
            &[(8, LOOT), (15, LOOT)],
            move |i, req| match req {
                "watch_rules examples/window/lantern_isles" => {
                    if i < 9 { "Live 1" } else { "Live 2" }.into()
                }
                "rule_value chest 0" => {
                    rewards.push(i);
                    if i == 8 {
                        "1".into()
                    } else {
                        assert_eq!(rewards, [8, 15]);
                        "3".into()
                    }
                }
                _ if req.starts_with("rule_value patrol 1 ") && matches!(i, 8 | 15) => "0".into(),
                _ => panic!("frame {i} unexpected request {req}"),
            },
            move |i, pic| {
                let world = pic
                    .split('\t')
                    .filter(|s| s.starts_with("G ") || s.starts_with("I "))
                    .collect::<String>();
                match i {
                    1 => walk = world,
                    2 | 4 | 5 | 9 | 11 | 12 => assert_eq!(world, walk, "frame {i}"),
                    3 => assert!(pic.contains("-0.05 s") && world != walk),
                    10 => assert!(pic.contains("Live 2") && pic.contains("GEMS   1")),
                    15 => assert!(pic.contains("GEMS   3")),
                    _ => (),
                }
                if i == 9 {
                    assert!(pic.contains("-0.11 s"));
                }
            },
        )
        .unwrap();
    });
}

#[test]
fn a_lantern_returns_on_rewind_and_only_rings_on_a_new_crossing() {
    window_thread(|| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("lantern.map");
        fs::write(&path, SAMPLE.split_once("[objects]").unwrap().0).unwrap();
        const LIGHT: &str = "tone 840.0 120 25.0 0.0";
        const RUN: [(&str, &str, &str); 26] = {
            let mut f = [WAIT; 26];
            f[0] = RIGHT;
            f[4] = RIGHT;
            f[8] = RIGHT;
            f[12] = RIGHT;
            f[17] = BACK;
            f[18] = NEXT;
            f[19] = BACK;
            f[20] = PAUSE;
            f[21] = RIGHT;
            f
        };
        session(
            &island_script(),
            &path,
            "play",
            &RUN,
            &[(16, LIGHT), (25, LIGHT)],
            |i, pic| {
                let score = usize::from(matches!(i, 16 | 18 | 25));
                assert!(pic.contains(&format!("LIGHTS   {score} / 3")));
                assert_eq!(pic.matches("\tI 13 ").count(), 3 - score);
                if matches!(i, 17 | 19) {
                    assert!(pic.contains("-0.16 s") && pic.contains("Branch"));
                }
            },
        )
        .unwrap();
    });
}
