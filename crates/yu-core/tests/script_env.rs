//! Terminal input belongs to this invocation. Tests set variables on
//! child processes and never modify the environment of the test runner.
#![cfg(all(feature = "syntax", not(target_family = "wasm")))]

use std::process::Command;
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError},
};

fn cli(src: &str) -> Command {
    let mut child = Command::new(env!("CARGO_BIN_EXE_yulang"));
    child.args(["run", "-e", src]).env("YULANG_CACHE", "off");
    child
}

fn output(child: &mut Command) -> String {
    let result = child.output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(result.stderr.is_empty());
    String::from_utf8(result.stdout).unwrap()
}

#[test]
fn empty_missing_and_unicode_values_are_distinct() {
    let src = r#"use std::io::env::get
say: get "YULANG_ENV_TEST_1"
say: get "YULANG_ENV_TEST_2"
say: std::io::env::get "YULANG_ENV_TEST_3""#;
    let mut run = cli(src);
    run.env("YULANG_ENV_TEST_1", "")
        .env_remove("YULANG_ENV_TEST_2")
        .env("YULANG_ENV_TEST_3", "🍁");
    assert_eq!(output(&mut run), "just \"\"\nnil\njust \"🍁\"\n");
}

#[cfg(unix)]
#[test]
fn invalid_unicode_is_catchable_without_exposing_the_value() {
    use std::{ffi::OsString, os::unix::ffi::OsStringExt};
    let src = r#"catch std::io::env::get "YULANG_ENV_TEST":
    env_err::failed why, _ -> say why
    _ -> say "unexpected""#;
    let value = OsString::from_vec(b"private\xff".to_vec());
    let text = output(cli(src).env("YULANG_ENV_TEST", value));
    assert!(text.contains("UTF-8"));
    assert!(!text.contains("private"));
}

#[test]
fn unsupported_and_preview_hosts_do_not_read_the_environment() {
    let lib = Prelude::standard().unwrap();
    let script = lib
        .compile_script(r#"say: std::io::env::get "YULANG_ENV_TEST""#.into())
        .unwrap();
    for host in [Host::Unsupported, Host::Preview, Host::MockServer] {
        let mut out = Vec::new();
        let err = script.run_with_host(&mut out, 1000, host).unwrap_err();
        assert!(
            matches!(err, RunError::Abort(msg) if msg.contains("yulang.unsupported-host-capability") && msg.contains("std::io::env"))
        );
        assert!(out.is_empty());
    }
}

#[test]
fn mock_resumptions_supply_independent_optional_replies() {
    let src = r#"my number name = case std::io::env::get name:
    just text -> text.len
    nil -> 10
say: catch number "test":
    std::io::env::env::lookup key, k ->
        k (result::ok (just key)) + k (result::ok nil)
    x -> x"#;
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap();
    let mut out = Vec::new();
    script.run_with_host(&mut out, 1000, Host::Preview).unwrap();
    assert_eq!(out, b"14\n");
}

#[test]
fn checking_a_handler_checks_the_payload_and_reply_without_running_it() {
    let lib = Prelude::standard().unwrap();
    let source = "pub read name = std::io::env::get name";
    let script = lib.compile_script(source.into()).unwrap();
    assert_eq!(
        script.schemes()[0].1.to_string(),
        "str -> [env, std::io::env::env_err] opt str"
    );
    for src in [
        "say: std::io::env::get 45",
        r#"catch std::io::env::get "x":
    std::io::env::env::lookup key, k -> k (result::ok (just 55))
    x -> x"#,
    ] {
        assert!(lib.compile_script(src.into()).is_err());
    }
}

#[test]
fn handler_failures_and_computed_replies_use_the_ordinary_result_path() {
    for (src, expected) in [
        (
            r#"my f response = catch std::io::env::get "test":
    std::io::env::env::lookup key, k -> k (result::err (env_err::failed response))
    x -> x
say: catch f "oops":
    env_err::failed why, _ -> why
    _ -> "never""#,
            "oops\n",
        ),
        (
            r#"my f q = catch std::io::env::get "test":
    std::io::env::env::lookup key, k ->
        my r = if q: just key else: nil
        k (result::ok r)
    x -> x
say: f true
say: f false"#,
            "just \"test\"\nnil\n",
        ),
    ] {
        let script = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .unwrap();
        let mut bytes = Vec::new();
        script
            .run_with_host(&mut bytes, 1000, Host::Preview)
            .unwrap();
        assert_eq!(bytes, expected.as_bytes());
    }
}

#[test]
fn running_the_same_file_again_uses_the_current_process_environment() {
    let project = tempfile::tempdir().unwrap();
    let file = project.path().join("main.yu");
    std::fs::write(&file, "say: std::io::env::get \"YULANG_ENV_TEST\"\n").unwrap();
    let mut run = Command::new(env!("CARGO_BIN_EXE_yulang"));
    run.arg("run")
        .arg(file)
        .env_remove("YULANG_CACHE")
        .env("HOME", project.path())
        .env("LOCALAPPDATA", project.path())
        .env("XDG_CACHE_HOME", project.path());
    for value in ["first", "second"] {
        assert_eq!(
            output(run.env("YULANG_ENV_TEST", value)),
            format!("just \"{value}\"\n")
        );
    }
    assert_eq!(output(run.env_remove("YULANG_ENV_TEST")), "nil\n");
}
