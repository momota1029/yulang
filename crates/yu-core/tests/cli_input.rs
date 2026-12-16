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

#[test]
fn unsupported_hosts_reject_only_requests_that_reach_them() {
    let out = cli(&[
        "run",
        "--host",
        "unsupported",
        "-e",
        "std::time::clock::now()",
    ]);
    assert!(!out.status.success());
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(err.contains("runtime error [yulang.unsupported-host-capability]: host capability std::time::clock is not available in this runtime"));
    assert!(err.contains(
        "    --> line 1, column 1\n    1 | std::time::clock::now()\n      | ^^^^^^^^^^^^^^^^^^^^^\n"
    ));
    assert!(err.contains("note: application occurs here\n    --> line 1, column 1\n    1 | std::time::clock::now()\n      | ^^^^^^^^^^^^^^^^^^^^^^^"));
    for src in ["std::io::console::out::write \"hi\"", "say 42"] {
        let out = cli(&["run", "--host=unsupported", "-e", src]);
        assert!(!out.status.success());
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("host capability std::io::console::out")
        );
    }
    let out = cli(&[
        "run",
        "--host",
        "native",
        "--print-roots",
        "-e",
        "(std::time::clock::now()).epoch_nanos > 0",
    ]);
    assert!(out.status.success());
    assert_eq!(out.stdout, b"run roots [true]\n");
}

fn inspect(flag: &str, source: &str) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(["check", flag, "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    cmd.stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    let result = cmd.wait_with_output().unwrap();
    assert!(result.status.success(), "{result:?}");
    result
}

#[test]
fn abbreviating_a_closed_type_preserves_the_reopened_scheme_and_argument_order() {
    let mut source = String::from(
        "struct start {v:int}\nstruct leaf {v:int}\nstruct group 'a 'b {left:'a,right:'b}\n\
         our doc () =\n    my s0 = start {v:42}\n",
    );
    for i in 0..130 {
        source.push_str(&format!(
            "    my s{} = group {{left:s{i},right:leaf {{v:1}}}}\n",
            i + 1
        ));
    }
    source.push_str(
        "    s130\nour relay () = doc()\nour right () = (relay()).right\nour small x = x\n",
    );
    let end = "right: () -> leaf\nsmall: 'a -> 'a\n";
    let short = inspect("--types", &source);
    let abbreviated = "() -> group(group(group(group(...), leaf), leaf), leaf)";
    assert_eq!(
        String::from_utf8(short.stdout).unwrap(),
        format!("doc: {abbreviated}\nrelay: {abbreviated}\n{end}")
    );
    assert!(
        String::from_utf8(short.stderr)
            .unwrap()
            .contains("check --types-full")
    );
    let full = inspect("--types-full", &source);
    let result = format!(
        "() -> {}start{}",
        "group(".repeat(130),
        ", leaf)".repeat(130)
    );
    assert_eq!(
        String::from_utf8(full.stdout).unwrap(),
        format!("doc: {result}\nrelay: {result}\n{end}")
    );
    assert!(full.stderr.is_empty());
}
