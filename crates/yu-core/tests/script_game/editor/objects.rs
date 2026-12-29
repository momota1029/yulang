use super::{IDLE, NONE, RunError, fs, island_script, session, tile_id, window_thread};

const WAIT: (&str, &str, &str) = (NONE, NONE, IDLE);
const RIGHT: (&str, &str, &str) = (NONE, NONE, "\tright\t");
const LEFT: (&str, &str, &str) = (NONE, NONE, "\tleft\t");
const SWITCH: (&str, &str, &str) = (NONE, NONE, "\te\t");
const SAVE: (&str, &str, &str) = (NONE, NONE, "\ts\t");
const LOOT: &str = "tone 1120.0 100 25.0 0.0";

#[test]
fn placements_survive_undo_play_and_save_but_encounters_only_change_the_run() {
    window_thread(|| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("objects.map");
        let script = island_script();
        session(
            &script,
            &path,
            "edit",
            &[
                ("161 185", NONE, "\t9\t"), // Tree.
                ("161 207", NONE, IDLE),    // Start.
                ("249 207", NONE, IDLE),    // Lantern.
                ("139 207", NONE, IDLE),    // Slime to the left.
                ("227 207", NONE, IDLE),    // Slime next to a lantern.
                ("190 373", NONE, IDLE),    // Click the chest brush.
                ("183 207", NONE, IDLE),
                ("183 207", NONE, "\t4\t"), // Water under a chest is rejected.
                ("183 207", NONE, "\tx\t"), // Erase only the object.
                SAVE,
                (NONE, NONE, "\tz\t"),
                (NONE, NONE, "\ty\t"),
                (NONE, NONE, "\tz\t"),
                SAVE,
            ],
            &[],
            |i, pic| {
                if i <= 2 {
                    assert!(pic.contains("Choose open land"));
                }
                if i == 7 {
                    assert!(pic.contains("Keep walkable"));
                }
                if matches!(i, 9 | 11 | 13) {
                    assert!(pic.contains("Saved"));
                }
                if matches!(i, 10 | 12) {
                    assert!(pic.contains("Unsaved"));
                }
                assert_eq!(tile_id(pic, 7, 6), "7", "the road stays under the chest");
            },
        )
        .unwrap();
        let saved = fs::read_to_string(&path).unwrap();
        let (ground, pieces) = saved.split_once("\n[objects]\n").unwrap();
        assert_eq!(ground.lines().count(), 13);
        assert_eq!(pieces.lines().count(), 13);
        assert_eq!(pieces.lines().nth(6), Some(".....E.C.E............."));
        assert_eq!(pieces.matches('E').count(), 2);

        // Each 16-tick walk needs four subsequent 50 ms frames. The second
        // slime must bounce off the lantern onto the player on turn two.
        const RUN: [(&str, &str, &str); 34] = {
            let mut frames = [WAIT; 34];
            frames[0] = (NONE, NONE, "\tup\t"); // Blocked. No turn.
            frames[1] = RIGHT;
            frames[7] = RIGHT;
            frames[12] = LEFT; // Already open.
            frames[17] = SWITCH;
            frames[18] = SAVE;
            frames[19] = SWITCH;
            frames[20] = LEFT; // No gem this time.
            frames[25] = RIGHT; // Caught. Must wait for Space.
            frames[26] = (NONE, NONE, "\tspace\t");
            frames[27] = RIGHT;
            frames[32] = SWITCH;
            frames[33] = SAVE;
            frames
        };
        session(
            &script,
            &path,
            "play",
            &RUN,
            &[
                (5, LOOT),
                (11, "tone 480.0 90 25.0 0.0"),
                (24, "tone 140.0 210 25.0 0.0"),
                (31, LOOT),
            ],
            |i, pic| {
                match i {
                    5 | 6 | 31 => assert!(pic.contains("Treasure found!")),
                    11 => assert!(pic.contains("Slime defeated!")),
                    17 | 18 | 32 | 33 => {
                        // Playing leaves the loaded design untouched. The
                        // first explicit save in this session is frame 18.
                        let status = if i == 17 { "Loaded" } else { "Saved" };
                        assert!(pic.contains(status), "frame {i}");
                        return;
                    }
                    _ => (),
                }
                let gems = usize::from(matches!(i, 5..=10 | 31));
                assert!(pic.contains(&format!("GEMS   {gems}")), "frame {i}");
                assert_eq!(pic.contains("Caught!"), matches!(i, 24 | 25));
            },
        )
        .unwrap();
        assert_eq!(fs::read_to_string(&path).unwrap(), saved);
    });
}

#[test]
fn object_files_reject_bad_dimensions_reserved_tiles_and_play_only_states() {
    window_thread(|| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("bad.map");
        let script = island_script();
        let sample = include_str!("../../../../../examples/window/slime_trail.map");
        let (land, pieces) = sample.split_once("\n[objects]\n").unwrap();
        fs::write(&path, sample).unwrap();
        session(&script, &path, "play", &[WAIT], &[], |_, pic| {
            assert!(pic.contains("GEMS   0"));
        })
        .unwrap();
        for (layer, why) in [
            (
                pieces.lines().skip(1).collect::<Vec<_>>().join("\n"),
                "Expected a map",
            ),
            (pieces.replacen(".......C.", "......EC.", 1), "Object needs"),
            (pieces.replacen('.', "E", 1), "Object needs"),
            (pieces.replacen('C', "O", 1), "Expected E or C"),
            (pieces.replacen('E', "L", 1), "Expected E or C"),
            (pieces.replacen('E', "?", 1), "unknown tile"),
        ] {
            let source = format!("{land}\n[objects]\n{layer}");
            fs::write(&path, &source).unwrap();
            let bad = session(&script, &path, "edit", &[], &[], |_, _| unreachable!());
            assert!(
                matches!(bad, Err(RunError::Abort(ref reason)) if reason.contains(why)),
                "{why}: {bad:?}"
            );
            assert_eq!(fs::read_to_string(&path).unwrap(), source);
        }
    });
}
