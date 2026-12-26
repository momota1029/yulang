use std::{
    fs,
    process::{Command, Stdio},
};

// No GPUI view is opened. The native window handler runs on the script
// worker, so these requests exercise the CLI and real preview children.
#[test]
fn edits_keep_the_last_working_rules_and_retry_the_failing_call() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("live.yu"),
        include_str!("../../../../examples/window/lantern_isles/live.yu"),
    )
    .unwrap();
    fs::write(
        root.join("rules.yu"),
        include_str!("../../../../examples/window/lantern_isles/rules.yu"),
    )
    .unwrap();
    fs::write(
        root.join("watch.yu"),
        r#"use std::game::{watch_rules,rule_value}

my path = std::text::path::of_bytes: std::text::str::to_bytes "rules.yu"
my edit body =
    my definitions = "pub patrol turn dx free = 0\npub meet_enemy gems = just gems\npub open_chest gems = "
    std::io::file::write_text path: definitions + body

my now() = (std::time::clock::now()).epoch_nanos
my wait_for expected =
    my deadline = now()+35000000000
    for _ in 0..:
        my state = watch_rules "."
        if state == expected:
            say state
            last
        if now() > deadline: builtin::abort "timed out waiting for %{expected}, got %{state}"

my ask request = case rule_value request:
    just n -> say n
    nil -> say "none"

ask "chest 4"
wait_for "Live 1"
ask "chest 4"
ask "enemy 0"
ask "patrol 2 1 true false"
edit "broken_name"
wait_for "Error 1"
ask "chest 4"
edit "if gems > 3: -1 else: gems+10"
wait_for "Live 2"
ask "chest 1"
ask "chest 4"
wait_for "Error 1"
edit "gems+2"
wait_for "Live 3"
ask "chest 4""#,
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .current_dir(root)
        .env_remove("DISPLAY")
        .env_remove("WAYLAND_DISPLAY")
        .arg("watch.yu")
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        "none\nLive 1\n5\n-1\n-1\nError 1\n5\nLive 2\n11\n5\nError 1\nLive 3\n6\n"
    );
}

#[test]
fn previews_reject_ambient_io_and_extra_output() {
    let dir = tempfile::tempdir().unwrap();
    for (source, message) in [
        (
            r#"my p = std::text::path::of_bytes: std::text::str::to_bytes "marker"
std::io::file::write_text p "unexpected"
say 0"#,
            "std::io::file::file",
        ),
        ("say 0\nsay 0", "expected one integer line"),
    ] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_yulang"))
            .current_dir(dir.path())
            .arg("--window-rule-preview")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        serde_json::to_writer(child.stdin.take().unwrap(), &(source, "")).unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(!out.status.success(), "{out:?}");
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(message),
            "{out:?}"
        );
        assert!(!dir.path().join("marker").exists());
    }
}
