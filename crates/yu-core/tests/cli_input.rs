#![cfg(feature = "syntax")]
//! Yulang2 run inputs share the file compiler and execution options.
use std::{
    io::Write,
    process::{Command, Output, Stdio},
};

fn cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn inline_accepts_all_spellings_and_preserves_the_source() {
    for args in [
        &["run", "-e", "my x = 40\nsay: x + 2"][..],
        &["run", "--eval", "say 42", "--depth", "1024"],
        &["run", "--eval=say 42"],
    ] {
        let out = cli(args);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"42\n");
    }
    let out = cli(&["run", "--print-roots", "-e", "-42"]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"run roots [-42]\n");
}

#[test]
fn piped_stdin_is_selected_only_if_no_source_is_given() {
    for args in [&["run"][..], &["run", "-"]] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_yulang"))
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(b"say 42\n").unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success());
        assert_eq!(out.stdout, b"42\n");
    }
}

#[test]
fn conflicting_inputs_and_failed_checks_cannot_emit_output() {
    for args in [
        &["run", "-e"][..],
        &["run", "--eval="],
        &["run", "-e", "say 1", "-"],
        &["run", "missing.yu", "--eval=say 2"],
        &["run", "-e", "say 3", "--eval", "say 4"],
        &["run", "file.yu", "second.yu"],
    ] {
        let out = cli(args);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("usage:"),
            "{out:?}"
        );
    }
    let out = cli(&["run", "-e", "say 1\nmy f x = missing"]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("<eval>.yu"));
}
