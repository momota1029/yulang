//! The high-level game loop still accepts an ordinary scripted window host.
#![cfg(all(feature = "syntax", not(target_family = "wasm")))]

use std::{cell::Cell, rc::Rc};
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, Script, with_window_host},
};

#[path = "script_game/editor.rs"]
mod editor;
#[cfg(feature = "window")]
#[path = "script_game/live.rs"]
mod live;
#[path = "script_game/tiles.rs"]
mod tiles;

// Compiling full game examples in debug builds can exceed the default
// test thread's stack. Match the native CLI worker.
fn window_thread(test: fn()) {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(test)
        .unwrap()
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e));
}

fn island_script() -> Script {
    // Resolve the game's child modules next to the entry, just as the CLI does.
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/window/lantern_isles.yu");
    Prelude::standard()
        .unwrap()
        .compile_at(
            include_str!("../../../examples/window/lantern_isles.yu").into(),
            Some(&path),
            false,
        )
        .unwrap()
}

fn play(source: &str, host: impl FnMut(&str) -> String + 'static) -> String {
    let script = Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .unwrap();
    play_script(&script, host)
}

fn play_script(script: &Script, mut host: impl FnMut(&str) -> String + 'static) -> String {
    let mut output = Vec::new();
    with_window_host(
        move |message| Ok(host(message)),
        || {
            script
                .run_with_host(&mut output, 1000, Host::Native)
                .unwrap()
        },
    );
    String::from_utf8(output).unwrap()
}

#[test]
fn a_custom_loop_can_use_the_clock_and_disk_test_without_window_io() {
    let output = play(
        r#"use std::game::{frame_timing, inside_disk, point, body, ball, pt}
my hit(p:point, b:body) = inside_disk p b
my target = ball(pt 20 30,5,pt 0 0)
say: hit(pt 23 33,target)
say: hit(pt 23 34,target)
my pause = frame_timing 240 9
my resumed = frame_timing 1 pause.carry_ms
say "%{pause.steps} %{pause.carry_ms} %{resumed.steps} %{resumed.carry_ms}""#,
        |_| panic!("pure game helpers contacted a window"),
    );
    assert_eq!(output, "true\nfalse\n5 9 1 0\n");
}

#[test]
fn skipped_frames_consume_input_and_time_but_do_not_publish_partial_pictures() {
    let closed = Rc::new(Cell::new(false));
    let done = closed.clone();
    let mut times = [123, 132, 134, 284, 291, 295].into_iter();
    let mut clicks = 0;
    let mut positions = 0;
    let mut samples = 0;
    let mut pictures = 0;
    let output = play(
        r#"use std::game::*
my $count = 0
game 320 200: \f ->
    &count += 1
    say "%{f.time_ms} %{f.steps} %{f.dt}"
    background f: ink 10 20 30
    if $count == 2: next
    if $count == 6: last
    fill ink(255,160,0): circle(pt 100 80,12)
say $count"#,
        move |request| {
            match request {
                "open 320 200" => (),
                "frame" => return times.next().unwrap().to_string(),
                "keys" => {
                    samples += 1;
                    return "\t\t".into();
                }
                "hover" => {
                    positions += 1;
                    return "-1 -1".into();
                }
                "poll" => {
                    clicks += 1;
                    return "-1 -1".into();
                }
                "close" => {
                    assert_eq!((positions, clicks, pictures), (6, 6, 4));
                    assert_eq!(samples, 6);
                    done.set(true);
                }
                frame => {
                    assert!(frame.starts_with("present 320.0 200.0\t"));
                    assert!(frame.contains(" 255 160 0 "));
                    pictures += 1;
                }
            }
            String::new()
        },
    );
    assert!(closed.get());
    let mut lines = output.lines();
    for (time, steps, dt) in [
        (123, 0, 0.0),
        (132, 0, 0.009),
        (134, 1, 0.002),
        (284, 5, 0.05),
        (291, 0, 0.007),
        (295, 1, 0.004),
    ] {
        let mut fields = lines.next().unwrap().split_whitespace();
        assert_eq!(fields.next().unwrap().parse::<u32>().unwrap(), time);
        assert_eq!(fields.next().unwrap().parse::<u32>().unwrap(), steps);
        assert!((fields.next().unwrap().parse::<f64>().unwrap() - dt).abs() < 1e-9);
    }
    assert_eq!(lines.collect::<Vec<_>>(), ["6"]);
}

#[test]
fn tap_scores_the_trailing_edge_of_the_last_presented_disk() {
    let mut frames = 0;
    let scored = Rc::new(Cell::new(false));
    let hit = scored.clone();
    play(
        include_str!("../../../examples/window/tap.yu"),
        move |request| {
            match request {
                "open 640 400" | "close" => (),
                "frame" => return ["0", "50", "closed"][frames].into(),
                "keys" => return "\t\t".into(),
                "hover" => return "-1 -1".into(),
                // x = 134 is inside the displayed radius of 27 at x = 160.
                // The disk would have moved 8.7 pixels to the right by 50 ms.
                "poll" => return ["-1 -1", "134 164"][frames].into(),
                req if req.starts_with("tone ") => (),
                frame => {
                    assert!(frame.starts_with("present 640.0 400.0\t"));
                    if frames == 1 {
                        hit.set(frame.contains("STREAK   1"));
                    }
                    frames += 1;
                }
            }
            String::new()
        },
    );
    assert!(scored.get());
}

#[test]
fn tap_uses_the_click_for_scoring_and_the_current_pointer_for_highlighting() {
    let closed = Rc::new(Cell::new(false));
    let done = closed.clone();
    let mut frames = 0;
    let mut sounds = Vec::new();
    let output = play(
        include_str!("../../../examples/window/tap.yu"),
        move |request| {
            match request {
                "open 640 400" => (),
                "frame" => return ["100", "100", "150", "closed"][frames].into(),
                "keys" => return "\t\t".into(),
                "hover" => return ["480 264", "-1 -1", "0 0"][frames].into(),
                "poll" => return ["160 164", "160 164", "489 270"][frames].into(),
                "close" => {
                    assert_eq!(frames, 3);
                    assert_eq!(sounds, ["720.0", "150.0", "720.0"]);
                    done.set(true);
                }
                tone if tone.starts_with("tone ") => {
                    sounds.push(tone.split_whitespace().nth(1).unwrap().to_owned());
                }
                frame => {
                    assert!(frame.starts_with("present 640.0 400.0\t"));
                    assert!(frame.contains(["STREAK   1", "STREAK   0", "STREAK   1"][frames]));
                    assert!(frame.contains("BEST   1"));
                    assert_eq!(frame.contains(" 79 235 191 79 235 191 "), frames == 0);
                    frames += 1;
                }
            }
            String::new()
        },
    );
    assert!(closed.get());
    assert!(output.is_empty());
}

#[test]
fn key_queries_share_one_sample_and_close_drops_the_waiter() {
    let mut samples = [
        "left right\tleft right space\tspace",
        "left\t\tright",
        "closed",
    ]
    .into_iter();
    let output = play(
        r#"use std::game::*
game 300 180: \f ->
    say "%{held f "right"} %{pressed f "right"} %{released f "right"}"
    say "%{held f "space"} %{pressed f "space"} %{released f "space"}"
    say: held f "r"
    next"#,
        move |request| match request {
            "open 300 180" | "close" => String::new(),
            "frame" => "0".into(),
            "poll" | "hover" => "-1 -1".into(),
            "keys" => samples.next().unwrap().into(),
            other => panic!("unexpected request {other}"),
        },
    );
    assert_eq!(
        output,
        "true true false\nfalse true true\nfalse\nfalse false true\nfalse false false\nfalse\n"
    );
}

#[test]
fn animation_uses_game_time_and_draws_centered_pixels_in_local_axes() {
    let output = play(
        r#"use std::game::*
use std::mark::drawing::drawing
my sun = ink 240 112 7
my sky = ink 20 40 70
my a = pixels [("o",sun)] ["oo.","..o"]
my b = pixels [("x",sky)] ["x"]
my pic = drawing 90 80:
    sprite_at(angle=90,zoom=2,pt 10 20,animation_frame 200 100 [a,b])
    sprite_at(pt 30 30,animation_frame 100 100 [a,b])
say pic.contents"#,
        |_| panic!("building a picture contacted the window"),
    );
    let (a, b) = output.trim().split_once('\t').unwrap();
    assert!(a.contains(" 240 112 7 "));
    assert!(a.ends_with("M 12.0 17.0 L 12.0 21.0 L 10.0 21.0 L 10.0 17.0 Z M 10.0 21.0 L 10.0 23.0 L 8.0 23.0 L 8.0 21.0 Z"));
    assert!(b.contains(" 20 40 70 "));
    assert!(b.ends_with("M 29.5 29.5 L 30.5 29.5 L 30.5 30.5 L 29.5 30.5 Z"));
}

#[test]
fn a_camera_inverts_scroll_and_zoom_and_leaves_the_hud_alone() {
    let output = play(
        r#"use std::game::*
use std::mark::drawing::drawing
my cam = scroll(camera {center:pt 25 15,anchor:pt 80 60,zoom:2},5,-5)
my p = on_screen cam: pt 34 3
my q = in_world cam p
say "%{p.x} %{p.y} %{q.x} %{q.y}"
my pic = drawing 160 120:
    with_camera cam:
        sprite_at(pt 30 10,pixels [("x",ink 180 60 30)] ["x"])
    fill ink(10,20,30): rect(pt 0 0,pt 5 5)
say pic.contents"#,
        |_| panic!("a camera transform contacted the window"),
    );
    let (coords, picture) = output.trim().split_once('\n').unwrap();
    assert_eq!(coords, "88.0 46.0 34.0 3.0");
    let (sprite, hud) = picture.split_once('\t').unwrap();
    assert!(sprite.contains("M 79.0 59.0 L 81.0 59.0 L 81.0 61.0"));
    assert!(hud.contains("M 0.0 0.0 L 5.0 0.0 L 5.0 5.0"));
}

#[test]
fn scenes_pass_the_returned_state_to_the_next_frame_in_the_same_window() {
    let mut frames = 0;
    let output = play(
        r#"use std::game::*
enum screen_state = title | flying int | result_screen int
use screen_state::*
scenes 200 120 title: \(f,s) ->
    background f: ink 20 30 40
    case s:
        title ->
            say "title"
            if pressed f "space": flying 0 else: title
        flying n ->
            say "flight %{n}"
            if n == 0: flying 1 else: result_screen n
        result_screen n ->
            say "score %{n}"
            title"#,
        move |request| match request {
            "open 200 120" | "close" => String::new(),
            "frame" if frames == 5 => "closed".into(),
            "frame" => "0".into(),
            "poll" | "hover" => "-1 -1".into(),
            "keys" if frames == 0 => "\tspace\tspace".into(),
            "keys" => "\t\t".into(),
            picture => {
                assert!(picture.starts_with("present 200.0 120.0\t"));
                frames += 1;
                String::new()
            }
        },
    );
    assert_eq!(output, "title\nflight 0\nflight 1\nscore 1\ntitle\n");
}

#[test]
fn snapshots_trim_branch_and_replay_while_the_clock_carries_fractional_ticks() {
    let output = play(
        r#"use std::game::*
my $t = timeline 3 0
for i in 1..4:
    &t = remember $t i
&t = replay_start $t
for _ in 0..<4:
    say $t.current
    &t = replay_step $t
&t = remember(rewind $t,9)
say: replay_step($t).current
say: rewind($t).current
say: rewind(remember(timeline 1 "old","new")).current
my $carry = 0
for speed in [25,0,25,100,25,25]:
    my time = time_scale 1 speed $carry
    &carry = time.carry
    say "%{time.steps} %{time.carry}""#,
        |_| panic!("replaying stored values must not touch a window or speaker"),
    );
    assert_eq!(
        output,
        "2\n3\n4\n4\n9\n3\nnew\n0 25\n0 25\n0 50\n1 50\n0 75\n1 0\n"
    );
}

#[test]
fn seeking_clamps_to_retained_snapshots_and_a_branch_keeps_its_parent_intact() {
    let output = play(
        r#"use std::game::*
my $walk = timeline 4 0
for i in 1..6: &walk = remember $walk i
my h = seek_snapshot $walk 1
my b = branch_here h
say: seek_snapshot(h,-1000).current
say h.current
say: seek_snapshot(h,1000).current
say: replay_step(b).current
say: rewind(b).current
say: replay_step(h).current
say: rewind(remember(b,10)).current
say: seek_snapshot(timeline(1,"only"),8).current"#,
        |_| panic!("seeking and branching only manipulate stored values"),
    );
    assert_eq!(output, "3\n4\n6\n4\n3\n5\n4\nonly\n");
}

#[test]
fn a_game_record_keeps_its_type_on_both_sides_of_the_cursor() {
    let output = play(
        r#"use std::game::timeline::*
struct pose {x:int, airborne:bool}
my ground = pose {x:2,airborne:false}
my air = pose {x:5,airborne:true}
my $log = timeline 4 ground
&log = remember $log air
&log = rewind $log
say $log.current.x
&log = replay_step $log
say $log.current.airborne
&log = remember $log ground
say: replay_start($log).current.x"#,
        |_| panic!("history should not contact the window"),
    );
    assert_eq!(output, "2\ntrue\n2\n");
}

#[test]
fn night_post_replays_silently_then_rewinds_and_finishes_on_a_different_route() {
    window_thread(check_night_post_route);
}

fn check_night_post_route() {
    let mut frame = 0;
    let mut sounds = Vec::new();
    let finished = Rc::new(Cell::new(false));
    let done = finished.clone();
    play(
        include_str!("../../../examples/window/night_post.yu"),
        move |request| {
            match request {
                "open 720 420" => (),
                "frame" if frame == 190 => return "closed".into(),
                "frame" => return (frame * 50).to_string(),
                "hover" | "poll" => return "-1 -1".into(),
                "keys" => {
                    return match frame {
                        0 | 189 => "\tspace\tspace",
                        1 | 2 => "\tp\tp",
                        3 => "s\ts\t",
                        4 | 104..=107 => "left\t\t",
                        54 => "\tr\tr",
                        108..=115 | 140..=150 => "up\t\t",
                        116..=129 | 164..=172 => "down\t\t",
                        _ => "\t\t",
                    }
                    .into();
                }
                voice if voice.starts_with("tone ") => sounds.push(frame),
                "close" => {
                    assert_eq!(frame, 190);
                    assert_eq!(sounds, [28, 52, 115, 139, 163, 187]);
                    done.set(true);
                }
                picture => {
                    assert!(picture.starts_with("present 720.0 420.0\t"));
                    let expected = match frame {
                        0 => "Start flight",
                        1 => "PAUSED",
                        3 => "SLOW",
                        4 | 104 => "REWIND",
                        28 => "BEACONS    1 / 5",
                        53 | 103 => "Missed a beacon",
                        54 | 78 => "REPLAY",
                        115 => "BEACONS    2 / 5",
                        188 => "Mail delivered!",
                        189 => "BEACONS    0 / 5",
                        _ => "NIGHT POST",
                    };
                    assert!(
                        picture.contains(expected),
                        "frame {frame} expected {expected}"
                    );
                    frame += 1;
                }
            }
            String::new()
        },
    );
    assert!(finished.get());
}

#[test]
fn a_loaded_sprite_shares_the_animation_clock_and_camera_transform() {
    let closed = Rc::new(Cell::new(false));
    let done = closed.clone();
    let mut frames = ["100", "closed"].into_iter();
    let mut loaded = false;
    let mut painted = false;
    let output = play(
        r#"use std::game::*
my icon = load_png "sprites/red plane.png"
my dot = pixels [("x",ink 250 65 17)] ["xx"]
say "%{icon.width} %{icon.height} %{dot.width} %{dot.height}"
game 100 80: \f ->
    with_camera follow(zoom=2,f,pt 10 10):
        sprite_at(angle=90,zoom=2,pt 8 9,animation_frame f.time_ms 100 [dot,icon])"#,
        move |request| match request {
            "load_png sprites/red plane.png" => {
                assert!(!loaded);
                loaded = true;
                "7 6 4".into()
            }
            "open 100 80" => {
                assert!(loaded);
                String::new()
            }
            "frame" => frames.next().unwrap().into(),
            "poll" | "hover" => "-1 -1".into(),
            "keys" => "\t\t".into(),
            "close" => {
                assert!(painted);
                done.set(true);
                String::new()
            }
            _ => {
                let matrix = request.strip_prefix("present 100.0 80.0\tI 7 ").unwrap();
                let values: Vec<f32> = matrix
                    .split_whitespace()
                    .map(|value| value.parse().unwrap())
                    .collect();
                assert_eq!(values, [0., 4., -4., 0., 46., 38.]);
                painted = true;
                String::new()
            }
        },
    );
    assert!(closed.get());
    assert_eq!(output, "6 4 2 1\n");
}

#[cfg(feature = "window")]
#[test]
fn native_png_dimensions_are_available_before_opening_a_window() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("small star.png"),
        include_bytes!("../../../examples/window/star.png"),
    )
    .unwrap();
    std::fs::write(
        dir.path().join("size.yu"),
        r#"use std::game::*
my star = load_png "small star.png"
say "%{star.width} %{star.height}""#,
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_yulang"))
        .current_dir(dir.path())
        .env_remove("DISPLAY")
        .env_remove("WAYLAND_DISPLAY")
        .arg("size.yu")
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"21 21\n");
}

#[test]
fn starfield_reuses_one_image_and_ignores_a_second_click_in_place() {
    let mut frames = 0;
    let mut sounds = 0;
    let mut loads = 0;
    let closed = Rc::new(Cell::new(false));
    let done = closed.clone();
    play(
        include_str!("../../../examples/window/starfield.yu"),
        move |request| {
            match request {
                "load_png examples/window/star.png" => {
                    loads += 1;
                    return "3 21 21".into();
                }
                "open 640 360" => (),
                "frame" => return ["0", "16", "32", "48", "closed"][frames].into(),
                "keys" if frames == 3 => return "\tz\t".into(),
                "keys" => return "\t\t".into(),
                "hover" => return "420 240".into(),
                "poll" if matches!(frames, 1 | 2) => return "420 240".into(),
                "poll" => return "-1 -1".into(),
                "close" => {
                    assert_eq!((loads, frames, sounds), (1, 4, 1));
                    done.set(true);
                }
                tone if tone.starts_with("tone ") => sounds += 1,
                picture => {
                    // A preview becomes a fixed star, then a preview again after undo.
                    assert_eq!(picture.matches("\tI 3 ").count(), 6);
                    let (_, last) = picture.rsplit_once("\tI 3 ").unwrap();
                    let matrix: Vec<f32> = last
                        .split_whitespace()
                        .map(|v| v.parse().unwrap())
                        .collect();
                    assert_eq!(matrix[4..], [420., 240.]);
                    let zoom = matrix[0].hypot(matrix[1]);
                    let fixed = matches!(frames, 1 | 2);
                    assert!((zoom - if fixed { 2. } else { 3. }).abs() < 0.001);
                    frames += 1;
                }
            }
            String::new()
        },
    );
    assert!(closed.get());
}
