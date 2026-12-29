//! Native window access is granted only by the terminal host for this run.
#![cfg(all(feature = "syntax", not(target_family = "wasm")))]

use yu_core::effect::nominal::syntax::{
    Cause, Diagnostic, Prelude,
    script::{Host, RunError, Script, with_window_host},
};

fn compile(src: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap()
}

fn output(script: &Script, host: Host) -> Result<Vec<u8>, RunError> {
    let mut output = Vec::new();
    script.run_with_host(&mut output, 1000, host)?;
    Ok(output)
}

fn unavailable(script: &Script, host: Host) {
    let Err(RunError::Abort(msg)) = output(script, host) else {
        panic!("expected unsupported capability for {host:?}")
    };
    assert!(msg.contains("yulang.unsupported-host-capability"));
    assert!(msg.contains("std::window::host::surface"));
    assert!(msg.contains("exchange"));
}

#[test]
fn native_host_is_scoped_and_survives_nested_unwind() {
    let script = compile(r#"say: std::window::host::surface::exchange "frame""#);
    unavailable(&script, Host::Native);
    let mut calls = 0;
    with_window_host(
        move |request| {
            calls += 1;
            Ok(format!("{request} {calls}"))
        },
        || {
            for host in [Host::Preview, Host::MockServer, Host::Unsupported] {
                unavailable(&script, host);
            }
            assert_eq!(output(&script, Host::Native).unwrap(), b"frame 1\n");
            assert!(
                std::panic::catch_unwind(|| {
                    with_window_host(|_| unreachable!(), || panic!("unwind nested host"));
                })
                .is_err()
            );
            with_window_host(
                |_| Err("window failed".into()),
                || {
                    assert!(
                        matches!(output(&script, Host::Native), Err(RunError::Abort(msg)) if &*msg == "window failed")
                    )
                },
            );
            assert_eq!(output(&script, Host::Native).unwrap(), b"frame 2\n");
        },
    );
    unavailable(&script, Host::Native);
}

#[test]
fn catch_handles_the_bundled_act_before_any_host() {
    let script = compile(
        r#"use std::window::host::*
my answer(body: [surface] _) = catch body:
    surface::exchange text, k -> k(text + " A") + k(text + " B")
    x -> x
say: answer: surface::exchange "move""#,
    );
    with_window_host(
        |_| panic!("intercepted request reached the native host"),
        || {
            for host in [Host::Native, Host::Preview] {
                assert_eq!(output(&script, host).unwrap(), b"move Amove B\n");
            }
        },
    );
}

#[test]
fn a_local_operation_with_the_same_name_has_no_capability() {
    let source = r#"use std::window::host::*
act surface:
    our exchange: str -> str
surface::exchange "open""#;
    let lib = Prelude::standard().unwrap();
    assert!(matches!(
        lib.compile_script(source.into()),
        Err(Diagnostic {
            cause: Cause::Unhandled(_),
            ..
        })
    ));
}

#[test]
fn the_exchange_contract_checks_both_sides_without_a_window() {
    let lib = Prelude::standard().unwrap();
    for invalid in [
        "std::window::host::surface::exchange 1",
        r#"catch std::window::host::surface::exchange "click":
    std::window::host::surface::exchange _, k -> k 1
    reply -> reply"#,
    ] {
        assert!(lib.compile_script(invalid.into()).is_err());
    }
}

#[test]
fn drawing_actions_and_click_waits_are_separate_and_close_stops_the_loop() {
    use std::{cell::Cell, rc::Rc};
    let follow = compile(include_str!("../../../examples/window/follow.yu"));
    let steps = Rc::new(Cell::new(0));
    let index = steps.clone();
    with_window_host(
        move |message| {
            let n = index.get();
            index.set(n + 1);
            match n {
                0 => assert_eq!(message, "open 640 360"),
                1 | 3 | 5 => {
                    let p = ["M 332.0 180.0 ", "M 112.0 90.0 ", "M 462.0 210.0 "][n / 2];
                    assert!(message.starts_with("present 640.0 360.0\tP "));
                    assert!(message.contains(p), "{message}");
                }
                2 | 4 | 6 => {
                    assert_eq!(message, "click");
                    return Ok(["100 90", "450 210", "closed"][n / 2 - 1].to_owned());
                }
                7 => assert_eq!(message, "close"),
                _ => panic!("extra request after close: {message}"),
            }
            Ok(String::new())
        },
        || assert!(output(&follow, Host::Native).unwrap().is_empty()),
    );
    assert_eq!(steps.get(), 8);
}

#[test]
fn explicit_time_samples_and_empty_polls_do_not_need_a_display() {
    let script = compile(
        r#"use std::window::*
window 640 360:
    say: next_frame()
    case poll_click():
        nil -> say "empty"
        just _ -> say "unexpected"
    my p = click()
    say p.x
    say: next_frame()
say "done""#,
    );
    let mut responses = [
        ("open 640 360", ""),
        ("frame", "125"),
        ("poll", "-1 -1"),
        ("click", "17 40"),
        ("frame", "162"),
        ("close", ""),
    ]
    .into_iter();
    with_window_host(
        move |message| {
            let (expected, reply) = responses.next().unwrap();
            assert_eq!(message, expected);
            Ok(reply.into())
        },
        || {
            assert_eq!(
                output(&script, Host::Native).unwrap(),
                b"125\nempty\n17.0\n162\ndone\n"
            )
        },
    );
}

#[test]
fn the_eight_note_game_accepts_a_miss_and_restarts_after_a_win() {
    use std::{cell::Cell, rc::Rc};
    let play = compile(include_str!("../../../examples/window/paperbeat.yu"));
    let finished = Rc::new(Cell::new(false));
    let won = finished.clone();
    let mut hits = [
        "92 244", "-1 -1", "0 0", "180 287", "268 201", "356 158", "444 244", "532 330", "620 287",
        "708 201",
    ]
    .into_iter();
    let mut elapsed = 0;
    let mut last = String::new();
    with_window_host(
        move |message| {
            let reply = match message {
                "open 800 480" => "",
                "frame" => {
                    elapsed += 100;
                    assert!(elapsed < 2000);
                    return Ok(elapsed.to_string());
                }
                "poll" if won.get() => {
                    assert!(last.contains(" 0 / 8"));
                    "closed"
                }
                "poll" => hits.next().unwrap(),
                "click" => {
                    assert!(last.contains(" 8 / 8"));
                    assert!(last.contains(" +1.0 s"));
                    assert!(last.contains(" 1.9 s"));
                    assert!(last.contains("Complete!"));
                    won.set(true);
                    "0 0"
                }
                "close" => "",
                scene => {
                    assert!(scene.starts_with("present 800.0 480.0\t"));
                    last = scene.to_owned();
                    ""
                }
            };
            Ok(reply.into())
        },
        || assert!(output(&play, Host::Native).unwrap().is_empty()),
    );
    assert!(finished.get());
}

#[test]
fn a_game_handler_can_explore_two_inputs_without_opening_gpui() {
    let demo = compile(include_str!("../../../examples/window/replay.yu"));
    assert_eq!(output(&demo, Host::Preview).unwrap(), b"[left, right]\n");
}

#[test]
fn resuming_one_click_restores_both_the_world_and_its_sound_history() {
    let demo = compile(include_str!("../../../examples/window/futures.yu"));
    with_window_host(
        |_| panic!("simulated shots must not reach the window or audio device"),
        || {
            for host in [Host::Preview, Host::Native] {
                assert_eq!(
                    output(&demo, host).unwrap(),
                    b"pin 1   x 35.0   Hz [200.0, 440.0]\n\
                      pin 2   x 65.0   Hz [200.0, 660.0]\n\
                      pin 1   x 35.0   Hz [200.0, 440.0]\n"
                );
            }
        },
    );
}

#[test]
fn recording_preserves_the_result_and_ordered_tone_and_wav_parameters() {
    let script = compile(
        r#"use std::window::*
my check() =
    my (value,sounds) = record_sounds:
        tone(440,90)
        play_wav(gain=50,pan=-75,"sample")
        tone(gain=12,pan=30,330,15)
        42
    say value
    for event in sounds:
        if event.is_wav: say "wav %{event.data} %{event.gain} %{event.pan}"
        else: say "tone %{event.hz} %{event.ms} %{event.gain} %{event.pan}"
check()"#,
    );
    assert_eq!(
        output(&script, Host::Preview).unwrap(),
        b"42\ntone 440.0 90 25.0 0.0\nwav sample 50.0 -75.0\ntone 330.0 15 12.0 30.0\n"
    );
}

#[test]
fn sound_requests_are_interceptable_in_a_preview() {
    let script = compile(
        r#"use std::window::*
my record(body: [speaker] _) = catch body:
    speaker::strike (hz,ms,g,p), k ->
        say "%{hz} %{ms} %{g} %{p}"
        record: k()
    speaker::sample (data,g,p), k ->
        say "%{data} %{g} %{p}"
        record: k()
    _ -> ()
record:
    tone(440,90)
    play_wav(gain=50,pan=-75,"sample")"#,
    );
    assert_eq!(
        output(&script, Host::Preview).unwrap(),
        b"440.0 90 25.0 0.0\nsample 50.0 -75.0\n"
    );
}

#[test]
fn closing_on_a_sound_drops_the_current_resumption() {
    let script = compile(
        r#"use std::window::*
window 300 200:
    tone(pan=50,330,100)
    play_wav("YWJj")
    say "after close"
say "done""#,
    );
    let mut replies = [
        ("open 300 200", ""),
        ("tone 330.0 100 25.0 50.0", ""),
        ("wav 80.0 0.0 YWJj", "closed"),
        ("close", ""),
    ]
    .into_iter();
    with_window_host(
        move |message| {
            let (expected, reply) = replies.next().unwrap();
            assert_eq!(message, expected);
            Ok(reply.into())
        },
        || assert_eq!(output(&script, Host::Native).unwrap(), b"done\n"),
    );
}

#[test]
fn invalid_overlays_never_reach_the_window() {
    for (width, opacity, reason) in [
        (90, 0.5, "size"),
        (100, -0.1, "opacity"),
        (100, 1.1, "opacity"),
    ] {
        let script = compile(&format!(
            r#"use std::window::*
use std::mark::drawing::*
my tile w = drawing w 50: fill ink(90,100,200): circle(pt 20 20,5)
window 100 50:
    present_overlay(tile 100,tile {width},{opacity})"#
        ));
        with_window_host(
            |request| {
                assert_eq!(request, "open 100 50");
                Ok(String::new())
            },
            || {
                assert!(
                    matches!(output(&script, Host::Native), Err(RunError::Abort(msg)) if msg.contains(reason))
                )
            },
        );
    }
}

#[test]
fn cursor_samples_are_independent_of_clicks_and_close_discards_the_waiter() {
    let script = compile(
        r#"use std::window::*
my peek() = case hover():
    nil -> say "outside"
    just p -> say "%{p.x} %{p.y}"
window 400 300:
    peek()
    peek()
    case poll_click():
        just p -> say "%{p.x} %{p.y}"
        nil -> say "lost click"
    peek()
    say "after close"
say "done""#,
    );
    let mut replies = [
        ("open 400 300", ""),
        ("hover", "-1 -1"),
        ("hover", "225 95"),
        ("poll", "62 70"),
        ("hover", "closed"),
        ("close", ""),
    ]
    .into_iter();
    with_window_host(
        move |request| {
            let (expected, answer) = replies.next().unwrap();
            assert_eq!(request, expected);
            Ok(answer.into())
        },
        || {
            assert_eq!(
                output(&script, Host::Native).unwrap(),
                b"outside\n225.0 95.0\n62.0 70.0\ndone\n"
            );
        },
    );
}

#[test]
fn a_pin_rings_once_on_impact_even_when_presenting_the_same_instant_again() {
    use std::{cell::Cell, rc::Rc};
    let script = compile(include_str!("../../../examples/window/chimes.yu"));
    let closed = Rc::new(Cell::new(false));
    let done = closed.clone();
    let mut time = 0;
    let mut sounds = 0;
    let mut lit_frames = 0;
    with_window_host(
        move |message| {
            let reply = match message {
                "open 800 520" => "",
                "frame" => {
                    if sounds == 0 {
                        time += 50;
                        assert!(time <= 500, "no impact");
                    }
                    return Ok(time.to_string());
                }
                "poll" if lit_frames == 3 => "closed",
                "hover" => "-1 -1",
                "poll" => "-1 -1",
                "close" => {
                    assert_eq!(sounds, 1);
                    assert_eq!(lit_frames, 3);
                    done.set(true);
                    ""
                }
                req if req.starts_with("tone ") => {
                    assert!(req.starts_with("tone 587.0 320 "), "{req}");
                    sounds += 1;
                    ""
                }
                req => {
                    assert!(req.starts_with("present 800.0 520.0\t"));
                    if sounds != 0 {
                        assert!(req.contains(" 1 / 5"));
                        lit_frames += 1;
                    } else {
                        assert!(req.contains(" 0 / 5"));
                    }
                    ""
                }
            };
            Ok(reply.into())
        },
        || assert!(output(&script, Host::Native).unwrap().is_empty()),
    );
    assert!(closed.get());
}

#[test]
fn one_drop_can_light_three_pins_including_a_quiet_glancing_hit() {
    use std::{cell::Cell, rc::Rc};
    let script = compile(include_str!("../../../examples/window/chimes.yu"));
    let closed = Rc::new(Cell::new(false));
    let done = closed.clone();
    let mut elapsed = 0;
    let mut dropped = false;
    let mut pins = Vec::new();
    let mut last = String::new();
    with_window_host(
        move |message| {
            let reply = match message {
                "open 800 520" => "",
                "frame" => {
                    elapsed += 50;
                    assert!(elapsed < 2300);
                    return Ok(elapsed.to_string());
                }
                "poll" if !dropped => {
                    dropped = true;
                    "174 120"
                }
                "poll" if elapsed >= 2000 => "closed",
                "hover" => "-1 -1",
                "poll" => "-1 -1",
                "close" => {
                    assert!(last.contains(" 3 / 5"));
                    assert!(last.contains(" +3"));
                    assert_eq!(pins, [392.0, 740.0, 587.0]);
                    done.set(true);
                    ""
                }
                req if req.starts_with("tone ") => {
                    let hz: f32 = req.split_whitespace().nth(1).unwrap().parse().unwrap();
                    if hz != 145.0 {
                        pins.push(hz);
                    }
                    ""
                }
                req => {
                    assert!(req.starts_with("present 800.0 520.0\t"));
                    last = req.to_owned();
                    ""
                }
            };
            Ok(reply.into())
        },
        || assert!(output(&script, Host::Native).unwrap().is_empty()),
    );
    assert!(closed.get());
}

#[test]
fn chimes_can_pin_a_second_lane_without_dropping_or_changing_the_board() {
    use std::{cell::Cell, rc::Rc};
    let script = compile(include_str!("../../../examples/window/chimes.yu"));
    let finished = Rc::new(Cell::new(false));
    let done = finished.clone();
    let mut base = String::new();
    let mut frames = 0;
    with_window_host(
        move |message| {
            let reply = match message {
                "open 800 520" => "",
                "frame" => "0",
                // Pin the first lane while its forecast is still growing.
                "hover" if frames == 0 || frames == 12 => "174 480",
                "hover" => "625 120",
                "poll" if frames == 1 || frames == 13 => "174 480",
                "poll" if frames == 14 => "closed",
                "poll" => "-1 -1",
                "close" => {
                    done.set(true);
                    ""
                }
                req => {
                    let (board, guides) =
                        req.split_once("\tA ").expect("expected a silent preview");
                    if frames == 0 {
                        base = board.to_owned();
                    }
                    assert_eq!(base, board);
                    frames += 1;
                    assert!(frames <= 14);
                    if frames == 12 {
                        assert_eq!(guides.matches(" L ").count(), 60);
                        assert!(guides.contains(" M 174.0 126.0 L "));
                        assert!(guides.contains(" M 625.0 126.0 L "));
                    }
                    if frames == 13 {
                        assert_eq!(guides.matches(" L ").count(), 30, "same lane drawn twice");
                    }
                    if frames == 14 {
                        assert!(!guides.contains(" M 174.0 126.0 L "));
                    }
                    ""
                }
            };
            Ok(reply.into())
        },
        || assert!(output(&script, Host::Native).unwrap().is_empty()),
    );
    assert!(finished.get());
}

#[test]
fn chimes_previews_silently_then_hits_each_predicted_point_on_a_real_drop() {
    use std::{cell::Cell, rc::Rc};
    fn xy(pair: &str) -> (f64, f64) {
        let mut fields = pair.split_whitespace();
        (
            fields.next().unwrap().parse().unwrap(),
            fields.next().unwrap().parse().unwrap(),
        )
    }
    let script = compile(include_str!("../../../examples/window/chimes.yu"));
    let checked = Rc::new(Cell::new(0));
    let samples = checked.clone();
    let mut frames = 0;
    let mut elapsed = 0;
    let mut path = Vec::new();
    let mut sounds = Vec::new();
    with_window_host(
        move |message| {
            let reply = match message {
                "open 800 520" => "",
                // Freeze the live clock while aiming, then play at 40 ms a frame.
                "frame" => {
                    if !path.is_empty() {
                        elapsed += 40;
                    }
                    return Ok(elapsed.to_string());
                }
                "hover" if elapsed > 0 => "-1 -1",
                "hover" if frames == 0 => "625 200",
                "hover" => "174 120",
                "poll" if elapsed == 1200 => "closed",
                "poll" if frames == 12 => "174 120",
                "poll" => "-1 -1",
                "close" => {
                    assert_eq!(sounds, [392., 145., 740.]);
                    ""
                }
                req if req.starts_with("tone ") => {
                    assert!(elapsed > 0, "preview emitted a sound");
                    sounds.push(
                        req.split_whitespace()
                            .nth(1)
                            .unwrap()
                            .parse::<f32>()
                            .unwrap(),
                    );
                    ""
                }
                req => {
                    assert!(req.starts_with("present 800.0 520.0\t"));
                    frames += 1;
                    assert!(frames <= 42);
                    if elapsed == 0 {
                        assert!(req.contains(" 0 / 5") && req.contains(" +0"));
                        let (_, overlay) = req.split_once("\tA ").unwrap();
                        if frames == 12 {
                            let line = overlay.split('\t').nth(1).unwrap();
                            path = line
                                .split_once(" M ")
                                .unwrap()
                                .1
                                .split(" L ")
                                .map(xy)
                                .collect();
                            assert_eq!(path.len(), 31);
                            assert_eq!(path[0], (174., 126.));
                        }
                    } else {
                        assert!(!req.contains("\tA "), "stale guide outside the drawing");
                        // The coral marble's path begins at its rightmost point.
                        let ball = req
                            .split('\t')
                            .find(|p| p.contains(" 255 116 90 "))
                            .unwrap();
                        let (right, y) = xy(ball.split_once(" M ").unwrap().1);
                        let (px, py) = path[elapsed / 40];
                        assert!(
                            (right - 14. - px).abs() < 1e-6 && (y - py).abs() < 1e-6,
                            "at {elapsed} ms expected ({px}, {py}), got ({}, {y})",
                            right - 14.
                        );
                        samples.set(samples.get() + 1);
                    }
                    ""
                }
            };
            Ok(reply.into())
        },
        || assert!(output(&script, Host::Native).unwrap().is_empty()),
    );
    assert_eq!(checked.get(), 30);
}
