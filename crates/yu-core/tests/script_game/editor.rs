use super::{Cell, Rc, island_script, play, window_thread, with_window_host};
use std::{fs, path::Path};
use yu_core::effect::nominal::syntax::script::{PrintJob, RunError, Script};

#[path = "editor/inspector.rs"]
mod inspector;
#[path = "editor/objects.rs"]
mod objects;
#[path = "editor/rewind.rs"]
mod rewind;

#[test]
fn edits_keep_the_old_grid_and_round_trip_through_text() {
    window_thread(|| {
        let output = play(
            r#"use std::game::*
my chip = pixels [("x",ink 40 60 30)] ["xx","xx"]
my legend = [("土",chip),("草",chip)]
my before = tilemap legend ["草土","土."]
my after = replace_tile before 0 0 "."
my snapshot = tile_entries after
my more = replace_tile after 1 1 "草"
my h = remember(timeline(4,before),after)
say: tile_rows(before).join "/"
say: tile_rows(more).join "/"
say: tile_rows(rewind(h).current).join "/"
say: tile_rows(h.current).join "/"
for entry in snapshot:
    my (x,y,code) = entry
    say "%{x} %{y} %{code}"
my restored = tilemap legend: tile_rows more
for p in [pt(0,-0.1),pt 0 0,pt 2 3,pt 4 1]:
    case tile_cell restored p:
        just (x,y) -> say "%{x} %{y}"
        nil -> say "out""#,
            |_| panic!("editing a tile map should not contact the window"),
        );
        assert_eq!(
            output,
            "草土/土.\n.土/土草\n草土/土.\n.土/土.\n1 0 土\n0 1 土\nout\n0 0\n1 1\nout\n"
        );
    });
}

// Input triples are click, pointer position and key sample. Only the window
// is simulated. The native file handler reads and writes a private directory.
fn session(
    script: &Script,
    path: &Path,
    mode: &str,
    inputs: &'static [(&str, &str, &str)],
    tones: &'static [(usize, &str)],
    check: impl FnMut(usize, &str) + 'static,
) -> Result<(), RunError> {
    let args = [mode.to_owned(), path.to_str().unwrap().to_owned()];
    session_with_host(
        script,
        &args,
        inputs,
        tones,
        |_, req| panic!("unexpected request {req}"),
        check,
    )
}

fn session_with_host(
    script: &Script,
    args: &[String],
    inputs: &'static [(&str, &str, &str)],
    tones: &'static [(usize, &str)],
    mut host: impl FnMut(usize, &str) -> String + 'static,
    mut check: impl FnMut(usize, &str) + 'static,
) -> Result<(), RunError> {
    let mut frame = 0;
    let mut sounds = tones.iter();
    let closed = Rc::new(Cell::new(false));
    let done = closed.clone();
    with_window_host(
        move |req| {
            Ok(match req {
                "load_png examples/window/isles.png" => "1 64 48".into(),
                "sheet_png 1 16 16" => "2 3 4 5 6 7 8 9 10 11 12 13".into(),
                "open 720 432" => String::new(),
                "frame" if frame == inputs.len() => "closed".into(),
                "frame" => (50 * frame).to_string(),
                "poll" => inputs[frame].0.into(),
                "hover" => inputs[frame].1.into(),
                "keys" => inputs[frame].2.into(),
                tone if tone.starts_with("tone ") => {
                    assert_eq!(sounds.next().copied(), Some((frame, tone)));
                    String::new()
                }
                "close" => {
                    assert_eq!(sounds.next(), None);
                    assert_eq!(frame, inputs.len());
                    done.set(true);
                    String::new()
                }
                pic if pic.starts_with("present ") => {
                    check(frame, pic);
                    frame += 1;
                    String::new()
                }
                _ => host(frame, req),
            })
        },
        || {
            // Drawing links the typesetter. Like the CLI, keep its options
            // separate from the game's mode and map path.
            script.run_with_print_job(
                &mut Vec::new(),
                1000,
                args,
                |_| unreachable!("the editor uses no document resources"),
                PrintJob {
                    destination: &String::new(),
                    options: Ok(&[]),
                    documents: &mut Vec::new(),
                },
            )
        },
    )?;
    assert!(closed.get());
    Ok(())
}

fn tile_id(frame: &str, col: usize, row: usize) -> &str {
    frame
        .split('\t')
        .filter(|item| item.starts_with("G "))
        .nth(row)
        .unwrap()
        .split_whitespace()
        .nth(8 + col)
        .unwrap()
}

const NONE: &str = "-1 -1";
const IDLE: &str = "\t\t";

#[test]
fn edit_play_save_and_reopen_the_same_map_without_overwriting_external_changes() {
    window_thread(|| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("my island.map");
        let script = island_script();
        let file = path.clone();
        session(
            &script,
            &path,
            "edit",
            &[
                ("161 207", NONE, IDLE), // Tree on the start is rejected.
                ("580 90", NONE, IDLE),  // Pick grass.
                ("161 185", NONE, IDLE), // Remove the tree above the start.
                (NONE, NONE, "\tz\t"),
                (NONE, NONE, "\tr\t"), // A no-op must preserve redo.
                ("480 28", NONE, IDLE),
                ("660 28", NONE, IDLE), // Play without saving.
                (NONE, NONE, "\te\t"),
                ("560 28", NONE, IDLE), // Save.
                (NONE, NONE, "\tr\t"),
                (NONE, NONE, "\tz\t"),
            ],
            &[],
            move |i, pic| {
                if i < 8 {
                    assert!(!file.exists());
                }
                if i == 6 {
                    assert!(pic.contains("LIGHTS   0 / 3"));
                    assert_eq!(tile_id(pic, 6, 3), "2");
                    return;
                }
                assert!(pic.contains("ISLAND EDITOR"));
                if i == 0 {
                    assert!(pic.contains("Keep walkable"));
                }
                if matches!(i, 8 | 10) {
                    assert!(pic.contains("Saved"));
                }
                let tree = matches!(i, 0 | 1 | 3 | 4 | 9);
                assert_eq!(
                    tile_id(pic, 6, 5),
                    if tree { "4" } else { "2" },
                    "frame {i}"
                );
            },
        )
        .unwrap();
        let saved = fs::read_to_string(&path).unwrap();
        assert_eq!(saved.lines().count(), 13);
        assert_eq!(saved.lines().nth(5).unwrap(), "~~Tg=gg,ggT~~~g,gTg,g~~");
        fs::write(&path, saved.replace('\n', "\r\n")).unwrap();
        let file = path.clone();
        session(
            &script,
            &path,
            "play",
            &[
                (NONE, NONE, IDLE),
                (NONE, NONE, "\te\t"),
                (NONE, "161 185", "space\t\t"),
                (NONE, NONE, "\ts\t"),
                (NONE, NONE, "\tz\t"),
            ],
            &[],
            move |i, pic| match i {
                0 => assert_eq!(tile_id(pic, 6, 3), "2"),
                1 => assert!(pic.contains("Loaded")),
                2 => {
                    assert_eq!(tile_id(pic, 6, 5), "4");
                    fs::write(&file, "external change").unwrap();
                }
                _ => assert!(pic.contains("File changed")),
            },
        )
        .unwrap();
        assert_eq!(fs::read_to_string(&path).unwrap(), "external change");
        let bad = session(&script, &path, "edit", &[], &[], |_, _| unreachable!());
        assert!(
            matches!(bad, Err(RunError::Abort(message)) if message.starts_with("tilemap: unknown tile "))
        );
        assert_eq!(fs::read_to_string(&path).unwrap(), "external change");
    });
}
