#![cfg(all(feature = "syntax", not(target_family = "wasm")))]

use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError},
};

fn run(source: &str, host: Host) -> String {
    let lib = Prelude::standard().unwrap();
    let script = lib.compile_script(source.into()).unwrap();
    let mut stdout = Vec::new();
    script.run_with_host(&mut stdout, 1000, host).unwrap();
    String::from_utf8(stdout).unwrap()
}

#[test]
fn the_invocation_not_the_image_owns_permission_to_launch() {
    let lib = Prelude::standard().unwrap();
    let script = lib
        .compile_script(
            r#"my o = std::io::process::run "missing-executable-for-test" []
say o.code"#
                .into(),
        )
        .unwrap();
    for host in [Host::Preview, Host::Unsupported, Host::MockServer] {
        let mut out = Vec::new();
        let err = script.run_with_host(&mut out, 1000, host).unwrap_err();
        assert!(
            matches!(err, RunError::Abort(msg) if msg.contains("yulang.unsupported-host-capability") && msg.contains("std::io::process"))
        );
        assert!(out.is_empty());
    }
}

#[test]
fn a_failed_spawn_is_catchable() {
    let source = r#"say: catch std::io::process::run "missing-executable-for-test" []:
    process_err::failed _, _ -> 42
    _ -> 0"#;
    assert_eq!(run(source, Host::Native), "42\n");
}

#[test]
fn the_handler_can_supply_either_exit_shape_without_starting_a_child() {
    for (code, expected) in [("just 7", "just 7"), ("nil", "nil")] {
        let source = r#"my q = catch std::io::process::run "never" ["abc"]:
    std::io::process::process::exec (exe,args), k ->
        my a = std::text::str::to_bytes exe
        my b = std::text::str::to_bytes args[0]
        k (result::ok (std::io::process::output {code:CODE, stdout:a, stderr:b}))
    x -> x
say q.code
say q.stdout.to_utf8_lossy
say q.stderr.to_utf8_lossy"#
            .replace("CODE", code);
        assert_eq!(
            run(&source, Host::Preview),
            format!("{expected}\nnever\nabc\n")
        );
    }
}

#[cfg(unix)]
#[test]
fn nonzero_status_and_raw_streams_are_not_a_spawn_failure() {
    // The script file is the executable. Its interpreter just supplies a
    // portable fixture whose stdin, stdout, stderr and status are distinct.
    use std::os::unix::fs::PermissionsExt;
    let tmp = tempfile::tempdir().unwrap();
    let program = tmp.path().join("test program");
    std::fs::write(
        &program,
        r#"#!/bin/sh
if read -r item; then exit 8; fi
printf '%s' "$1"
printf '\377\000' >&2
exit 27
"#,
    )
    .unwrap();
    std::fs::set_permissions(&program, std::fs::Permissions::from_mode(0o700)).unwrap();
    let source = r#"my q = std::io::process::run "PATH" ["a b;*.txt"]
say q.code
say q.stdout.to_utf8_lossy
say q.stderr.len
say: std::text::bytes::index_raw q.stderr 0
say: std::text::bytes::index_raw q.stderr 1"#
        .replace("PATH", program.to_str().unwrap());
    assert_eq!(
        run(&source, Host::Native),
        "just 27\na b;*.txt\n2\n255\n0\n"
    );
}

#[cfg(unix)]
#[test]
fn a_signalled_child_has_no_exit_code() {
    let source = r#"my q = std::io::process::run "/bin/sh" ["-c", "kill -TERM $$"]
say q.code"#;
    assert_eq!(run(source, Host::Native), "nil\n");
}

#[test]
fn resuming_twice_uses_the_two_distinct_streams_and_statuses() {
    let source = r#"my total = catch (std::io::process::run "mass" ["β"]).stdout.len:
    std::io::process::process::exec (exe,args), k ->
        my b = std::text::str::to_bytes args[0]
        my a = std::text::str::to_bytes exe
        my r = std::io::process::output {code:just 3, stdout:a, stderr:b}
        my s = std::io::process::output {code:nil, stdout:b, stderr:a}
        k (result::ok r) + k (result::ok s)
    n -> n
say total"#;
    assert_eq!(run(source, Host::Preview), "6\n");
}

#[test]
fn a_failed_virtual_command_reaches_the_enclosing_handler() {
    let source = r#"my s = catch (catch std::io::process::run "unused" []:
    std::io::process::process::exec _, k -> k (result::err (process_err::failed "stopped"))
    x -> x):
    process_err::failed why, _ -> why
    _ -> "unexpected"
say s"#;
    assert_eq!(run(source, Host::Preview), "stopped\n");
}

#[test]
fn the_command_and_its_wrapper_have_distinct_effects() {
    let lib = Prelude::standard().unwrap();
    let (_, types) = lib
        .inspect_script(
            r#"our call program argv = std::io::process::run program argv
our execute program argv = std::io::process::process::exec (program,argv)
()"#
            .into(),
        )
        .unwrap();
    assert_eq!(
        types[0].1.as_deref(),
        Some(
            "str -> list str -> [process, std::io::process::process_err] std::io::process::output"
        )
    );
    assert_eq!(
        types[1].1.as_deref(),
        Some(
            "str -> list str -> [process] result (std::io::process::output) std::io::process::process_err"
        )
    );
    for bad in [
        r#"our nope () = std::io::process::run "unused" [false]"#,
        r#"our nope () = std::io::process::run 42 []"#,
        r#"catch std::io::process::run "unused" []:
    std::io::process::process::exec _, k -> k (result::ok "not output")
    x -> x"#,
    ] {
        assert!(lib.compile_script(bad.into()).is_err(), "{bad}");
    }
}

#[test]
fn the_public_output_import_has_the_same_type_in_a_constructor_and_an_annotation() {
    for source in [
        r#"use std::io::process::output as info
my text = std::text::str::to_bytes "ok"
my read (v:info) = v.stdout.to_utf8_lossy
say: read (info {code:just 0, stdout:text, stderr:text})"#,
        r#"use std::io::process::*
my text = std::text::str::to_bytes "ok"
my read (v:output) = v.stdout.to_utf8_lossy
say: read (output {code:just 0, stdout:text, stderr:text})"#,
    ] {
        assert_eq!(run(source, Host::Preview), "ok\n");
    }
}
