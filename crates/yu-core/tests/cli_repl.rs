#![cfg(all(feature = "syntax", not(target_family = "wasm")))]
use std::{
    io::Write,
    process::{Command, Output, Stdio},
};

fn repl(input: &str) -> Output {
    pipe(&["repl"], input)
}

fn pipe(args: &[&str], input: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn bindings_and_roots_survive_across_inputs_without_reprinting_output() {
    let out = repl(
        "my x = 20\nmy twice n = n + n\ntwice x\nsay \"猫\"\nmy x = x + 1\ntwice x\n:quit\n0\n",
    );
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "40\n猫\n42\n");
}

#[test]
fn continued_definitions_and_colon_calls_end_on_blank_lines() {
    let out = repl(
        "my double x = // body\n    x + x\n\nsay:\n    double 21\n    \nif true:\n    1\n:cancel\n1\n",
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"42\n1\n");
}

#[test]
fn a_list_fallback_can_be_replayed_after_a_match_and_a_miss() {
    let out =
        repl("pub f(xs:list int)=case xs: [x,..rs] | [..rs,x]->rs,_->[]\nf []\nf [1,2]\nf []\n");
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(out.stdout, b"[]\n[2]\n[]\n");
}

#[test]
fn type_queries_are_local_and_never_run_the_expression() {
    let out = repl("my x = 41\n:type x + 1\n:type say x\nx");
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(out.stdout, b"int\n()\n41\n");
}

#[test]
fn blocks_preserve_indentation_and_can_be_cancelled() {
    let out = repl(
        ":{\r\nmy twice x =\r\n    my y = x + x\r\n    y\r\n:}\r\n:{\nmy twice =\n:cancel\ntwice 21\n",
    );
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(out.stdout, b"42\n");

    let unfinished = repl(":{\nsay 42\n");
    assert!(!unfinished.status.success() && unfinished.stdout.is_empty());
    assert!(String::from_utf8_lossy(&unfinished.stderr).contains(":}"));
}

#[test]
fn a_matching_brace_submits_the_block_and_preserves_local_scope() {
    let out = repl("my x = 5\n{\n    my x = 40\n\n    x + 2\n}\n:type x\nx\n");
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(out.stdout, b"42\nint\n5\n");
}

#[test]
fn only_the_outer_brace_finishes_the_entry() {
    let out = repl(
        r#"{ // first
    my n = {
        my s = "}"
        40
    }
    // }
    /*
    }
    :}
    */
    n + 2
} // end
:type 1
"#,
    );
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(out.stdout, b"42\nint\n");
}

#[test]
fn a_multiline_record_is_ready_for_the_next_command_on_close() {
    let out = repl("{\n    x: {y: 2,},\n}\n:type 1\n");
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(out.stdout, b"{x: {y: 2}}\nint\n");
}

#[test]
fn closing_braces_do_not_end_explicit_or_indented_entries() {
    let out = repl(":{\nmy x = 41\n{\n    x + 1\n}\nmy y = x + 2\n:}\ny\n");
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(out.stdout, b"42\n43\n");

    let out = repl("my f x =\n    my y = { x + 1 }\n    y + 1\n\nf 40\n");
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(out.stdout, b"42\n");
}

#[test]
fn unfinished_brace_blocks_do_not_run() {
    let out = repl("{\n    say 1\n:cancel\n42\n");
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(out.stdout, b"42\n");

    let out = repl("{\n    say 1\n");
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("Syntax"));
}

#[test]
fn compile_and_host_errors_leave_the_previous_session_usable() {
    let out =
        repl("my x = 42\nmy x = missing\nx\n:{\nsay 0\nmy x = std::time::clock::now()\n:}\nx\n");
    assert!(!out.status.success());
    assert_eq!(out.stdout, b"42\n42\n");
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(
        err.contains("missing") && err.contains("std::time::clock"),
        "{err}"
    );
}

#[test]
fn reset_discards_declarations_and_the_output_prefix() {
    let out = repl("my x = 42\nsay x\n:reset\nx\nsay 42\n");
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("Unknown(\"x\")"));
    assert_eq!(out.stdout, b"42\n42\n");
}

#[test]
fn help_and_arguments_are_handled_before_reading_input() {
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_yulang"))
            .args(args)
            .output()
            .unwrap()
    };
    let out = run(&["--help"]);
    assert!(String::from_utf8_lossy(&out.stdout).contains("yuami repl"));
    let out = run(&["repl", "--help"]);
    assert!(out.status.success() && String::from_utf8_lossy(&out.stdout).contains(":type"));
    let out = run(&["repl", "--host", "native"]);
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("usage:"));
}

#[test]
fn values_and_console_writes_keep_their_order_within_a_block() {
    let out = repl(":{\n10\nsay 20\n30\n()\n:}\n40\n");
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(out.stdout, b"10\n20\n30\n()\n40\n");
}

#[test]
fn changing_an_earlier_write_cannot_publish_just_its_suffix() {
    let out = repl("say 1\nmy say x = std::io::console::out::write \"1\\nextra\\n\"\nsay 2\n");
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("changes earlier results"));
    assert_eq!(out.stdout, b"1\n2\n");
}

#[test]
fn continue_an_indented_definition_until_a_blank_line() {
    let out = repl("my twice x =\n    my y = x + x\n    y\n\ntwice 21\n");
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(out.stdout, b"42\n");
}

#[test]
fn eof_submits_an_automatic_continuation_and_reports_missing_syntax() {
    let out = repl("my twice x =\n    x + x\ntwice 21");
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(out.stdout, b"42\n");
    let invalid = repl("my twice x =");
    assert!(!invalid.status.success());
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("Syntax"));
}

#[test]
fn queries_do_not_capture_names_or_mutate_references() {
    let out = repl(
        "my repl_query_0 = 41\nmy $x = repl_query_0\n:t repl_query_0\n:type &x = 0\n$x\n&x = $x + 1\n$x\n",
    );
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    // §7.4. The execution result is unit, but a scheme for an expression
    // that reads a local cell need not be available for public inspection.
    let check = pipe(
        &["check", "--types-full", "-"],
        "my repl_query_0 = 41\nmy $x = repl_query_0\nour change = &x = 0\n",
    );
    assert!(check.status.success(), "{check:?}");
    let expected = String::from_utf8(check.stdout).unwrap();
    let ty = expected.trim_end().strip_prefix("change: ").unwrap();
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        format!("int\n{ty}\n41\n()\n42\n")
    );
}

#[test]
fn replay_must_finish_the_previous_initializer_before_showing_more_output() {
    let out = repl(
        r#"my v = say 1
my say x = { std::io::console::out::write "1\n"; std::io::console::out::write "extra\n" }
say 2
"#,
    );
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("changes earlier results"));
    assert_eq!(out.stdout, b"1\n2\n");
}

#[test]
fn warnings_stay_on_stderr_and_are_reported_only_once() {
    let out = repl(
        ":{\nstruct user_id {raw:int}\ncast(x:user_id): int = x.raw\nmy c = false\nmy x = if c: 1 else: user_id {raw:7}\nmy n:int = x\nmy y = x\nn.say\n:}\nn\n",
    );
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"7\n7\n");
    assert_eq!(
        out.stderr,
        b"warning: `y` can be int or user_id, and no use expects one of them\n"
    );
}
