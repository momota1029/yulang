use super::{Cell, Host, Prelude, Rc, play, with_window_host};
use yu_core::effect::nominal::syntax::script::RunError;

// The debug compiler can exceed the test thread's stack when resolving
// the drawing and tile modules together. Match the native CLI worker.
fn window_thread(test: fn()) {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(test)
        .unwrap()
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e));
}

#[test]
fn codes_and_world_points_distinguish_edges_gaps_and_outside() {
    let out = play(
        r#"use std::game::*
my dot = pixels [("x",ink 10 20 30)] ["xx","xx","xx"]
my grid = tilemap [("草",dot),("木",dot)] ["草.木","木草."]
my name v = case v:
    nil -> "out"
    just key -> key
say "%{grid.columns} %{grid.rows} %{grid.tile_width} %{grid.tile_height}"
say: name: tile_code(grid,-1,0)
say: name: tile_code grid 2 1
for p in [pt(0,-0.1),pt 0 0,pt 1.99 2.99,pt 2 1,pt 0 3,pt 6 0,pt 2 6,tile_center grid 2 0]:
    say: name: tile_at grid p"#,
        |_| panic!("lookup should be pure"),
    );
    assert_eq!(out, "3 2 2 3\nout\n.\nout\n草\n草\n.\n木\nout\nout\n木\n");
}

#[test]
fn camera_only_sends_intersecting_tiles_including_partial_cells() {
    window_thread(|| {
        let mut frames = 0;
        let closed = Rc::new(Cell::new(false));
        let done = closed.clone();
        play(
            r#"use std::game::*
my art = sprite_sheet 2 2: load_png "tiles.png"
my grid = tilemap [("a",art[0]),("b",art[1]),("c",art[2]),("d",art[3])] ["ab.c","dcba"]
my centers = [pt 4 1,pt 4.5 2,pt 50 50]
game 8 4: \f ->
    background f: ink 0 0 0
    draw_map(f,follow(zoom=2,f,centers[f.time_ms]),grid)"#,
            move |req| {
                match req {
                    "load_png tiles.png" => return "1 4 4".into(),
                    "sheet_png 1 2 2" => return "8 9 10 11".into(),
                    "open 8 4" => (),
                    "frame" => return ["0", "1", "2", "closed"][frames].into(),
                    "keys" => return "\t\t".into(),
                    "hover" | "poll" => return "-1 -1".into(),
                    "close" => {
                        assert_eq!(frames, 3);
                        done.set(true);
                    }
                    pic => {
                        let rows: Vec<_> =
                            pic.split('\t').filter(|s| s.starts_with("G ")).collect();
                        match frames {
                            0 => assert_eq!(rows, ["G 2.0 0.0 0.0 2.0 2.0 2.0 2 9 0"]),
                            1 => assert_eq!(
                                rows,
                                [
                                    "G 2.0 0.0 0.0 2.0 1.0 0.0 2 9 0 10",
                                    "G 2.0 0.0 0.0 2.0 1.0 4.0 2 10 9 8",
                                ]
                            ),
                            2 => assert!(rows.is_empty()),
                            _ => unreachable!(),
                        }
                        frames += 1;
                    }
                }
                String::new()
            },
        );
        assert!(closed.get());
    });
}

#[test]
fn mixed_tiles_keep_palette_paths_and_sheet_frames_in_order() {
    window_thread(|| {
        let out = play(
            r#"use std::game::*
use std::mark::drawing::drawing
use std::game::tiles::tile_region
my art = sprite_sheet 1 1: load_png "mix.png"
my dot = pixels [("x",ink 1 2 3)] ["x"]
my map = tilemap [("i",art[0]),("p",dot)] ["i.pi"]
my img = drawing 4 1: tile_region(map,pt 0 0,pt 4 1)
say img.contents"#,
            |req| match req {
                "load_png mix.png" => "1 2 1".into(),
                "sheet_png 1 1 1" => "6 7".into(),
                _ => panic!("{req}"),
            },
        );
        let items: Vec<_> = out.trim().split('\t').collect();
        assert_eq!(items.len(), 3);
        assert!(items[0].starts_with("I 6 ") && items[0].ends_with(" 0.5 0.5"));
        assert!(items[1].starts_with("P ") && items[1].contains(" 1 2 3 "));
        assert!(items[2].starts_with("I 6 ") && items[2].ends_with(" 3.5 0.5"));
    });
}

#[test]
fn malformed_sheets_and_legends_fail_before_drawing() {
    for (expr, message) in [
        ("sprite_sheet 0 1 dot", "positive cell dimensions"),
        ("sprite_sheet 1 3 dot", "divide the image exactly"),
        ("sprite_sheet 1 1 dot", "expected a loaded PNG"),
        (r#"tilemap [("x",dot)] ["x","xx"]"#, "uneven rows"),
        (r#"tilemap [("x",dot)] ["y"]"#, "unknown tile y"),
        (r#"tilemap [(".",dot)] ["."]"#, "single character"),
        (r#"tilemap [("x",dot),("x",dot)] ["x"]"#, "duplicate tile"),
        (r#"tilemap [("x",dot),("y",big)] ["xy"]"#, "same size"),
    ] {
        let source = format!(
            r#"use std::game::*
my palette = [("x",ink 10 20 30)]
my dot = pixels palette ["x"]
my big = pixels palette ["xx"]
my bad = {expr}"#
        );
        let script = Prelude::standard()
            .unwrap()
            .compile_script(source.into())
            .unwrap();
        let result = with_window_host(
            |_| panic!("no window request expected"),
            || script.run_with_host(&mut Vec::new(), 1000, Host::Native),
        );
        assert!(
            matches!(result, Err(RunError::Abort(ref why)) if why.contains(message)),
            "{expr}: {result:?}"
        );
    }
}

#[test]
fn lantern_isles_blocks_a_tree_crosses_the_bridge_and_lights_each_lantern_once() {
    window_thread(|| {
        let mut frame = 0;
        let mut sounds = Vec::new();
        let mut start = String::new();
        let closed = Rc::new(Cell::new(false));
        let done = closed.clone();
        play(
            include_str!("../../../../examples/window/lantern_isles.yu"),
            move |req| {
                match req {
                    "load_png examples/window/isles.png" => return "1 64 48".into(),
                    "sheet_png 1 16 16" => return "2 3 4 5 6 7 8 9 10 11 12 13".into(),
                    "open 720 432" => (),
                    "frame" if frame == 92 => return "closed".into(),
                    "frame" => return (50 * frame).to_string(),
                    "hover" | "poll" => return "-1 -1".into(),
                    "keys" => {
                        // The tree is north of the start. Four frames per step.
                        return match frame {
                            0 => "\tup\tup",
                            1..=8 => "left\t\t",
                            9..=16 => "up\t\t",
                            17..=24 | 81..=88 => "down\t\t",
                            25..=80 | 90 => "right\t\t",
                            91 => "\tspace\tspace",
                            _ => "\t\t",
                        }
                        .into();
                    }
                    voice if voice.starts_with("tone ") => sounds.push(frame),
                    "close" => {
                        assert_eq!(sounds, [17, 49, 89]);
                        assert_eq!(frame, 92);
                        done.set(true);
                    }
                    pic => {
                        assert!(pic.starts_with("present 720.0 432.0\tG "));
                        let score = match frame {
                            0..=16 | 91 => 0,
                            17..=48 => 1,
                            49..=88 => 2,
                            _ => 3,
                        };
                        assert!(
                            pic.contains(&format!("LIGHTS   {score} / 3")),
                            "frame {frame}"
                        );
                        assert_eq!(pic.matches("\tI 13 ").count(), 3 - score);
                        assert_eq!(pic.contains("Play again"), score == 3);
                        if frame == 0 {
                            start = pic.to_owned();
                        } else if frame == 91 {
                            assert_eq!(pic, start);
                        }
                        frame += 1;
                    }
                }
                String::new()
            },
        );
        assert!(closed.get());
    });
}
