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
