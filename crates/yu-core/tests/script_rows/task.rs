//! User-facing task operations in the ordinary standard library.
use super::*;

fn output(source: &str, expected: &str) {
    let mut out = Vec::new();
    compile(source).run(&mut out, 256).unwrap();
    assert_eq!(String::from_utf8(out).unwrap(), expected, "{source}");
}

#[test]
fn fork_appends_after_earlier_children() {
    output(
        r#"use std::control::task::*
my go label =
    say label
    yield()
    say label
run:
    if fork():
        if fork(): go "X"
        else: go "Z"
    else: go "Y""#,
        "X\nY\nZ\nX\nY\nZ\n",
    );
}

#[test]
fn a_normal_return_selects_the_next_job() {
    output(
        r#"use std::control::task::*
run:
    if fork():
        say "A1"
        yield()
        say "A2"
        yield()
        say "A3"
    else:
        say "B1"
        yield()
        say "B2""#,
        "A1\nB1\nA2\nB2\nA3\n",
    );
}

#[test]
fn nested_runs_have_distinct_queues() {
    output(
        r#"use std::control::task::*
run:
    if fork():
        run:
            if fork(): say "I"
            else: say "J"
        say "K"
    else: say "L""#,
        "I\nJ\nK\nL\n",
    );
}

#[test]
fn yield_restores_the_current_loop_index() {
    output(
        r#"use std::control::task::*
run:
    if fork():
        for i in 0..<3:
            say i
            yield()
    else:
        for i in 5..<7:
            say i
            yield()"#,
        "0\n5\n1\n6\n2\n",
    );
}

#[test]
fn other_effects_reach_the_enclosing_handler() {
    output(
        r#"use std::control::task::*
act ask:
    pub get: () -> int
my h (x:[ask] _) = catch x: ask::get(), k -> h: k 7
h:
    run:
        if fork(): say: ask::get()
        else: say: ask::get()"#,
        "7\n7\n",
    );
}

#[test]
fn a_task_annotation_preserves_the_fork_result() {
    output(
        r#"use std::control::task::*
my split(): [task] bool = fork()
run: say: split()"#,
        "true\nfalse\n",
    );
}

#[test]
fn qualified_task_operations_work_without_an_open_import() {
    output(
        r#"std::control::task::run:
    if std::control::task::fork(): say "p"
    else: say "c""#,
        "p\nc\n",
    );
}

#[test]
fn renamed_operations_keep_their_original_identity() {
    output(
        r#"use std::control::task::run as go
use std::control::task::fork as branch
go: say: branch()"#,
        "true\nfalse\n",
    );
}

#[test]
fn empty_actions_and_yielding_alone_complete() {
    output(
        "use std::control::task::*
run: ()
say: run: yield()
say 1",
        "()\n1\n",
    );
}

#[test]
fn callers_cannot_forge_completion_or_bypass_the_typed_entry() {
    let prelude = Prelude::standard().unwrap();
    for (last, name) in [
        ("task::signal true", "signal"),
        ("task::finish ()", "finish"),
        ("std::control::task::task::signal true", "signal"),
        ("schedule: ()", "schedule"),
        ("std::control::task::schedule: ()", "schedule"),
        ("run: task::signal false", "signal"),
    ] {
        let source = format!("use std::control::task::*\n{last}");
        let err = prelude.compile_script(source.into()).err().expect(last);
        assert_eq!(err.cause, Cause::Unknown(name.into()), "{last}");
    }
    for body in ["fork()", "yield()", "run: 3"] {
        let src = format!("use std::control::task::*\n{body}");
        let err = prelude.compile_script(src.into()).err().expect(body);
        if body == "run: 3" {
            assert_eq!(err.cause, Cause::InconsistentTypes);
        } else {
            assert!(matches!(err.cause, Cause::Unhandled(_)), "{err:?}");
            let hint = err.unsupported_hint().unwrap();
            assert!(hint.contains("std::control::task::run:"), "{hint}");
        }
    }
}

#[test]
fn enclosing_error_handlers_can_leave_a_suspended_task() {
    output(
        r#"use std::control::task::*
error stop:
    failed int
say: stop::wrap:
    run:
        if fork():
            yield()
            say 4
        else: (stop::failed 3).throw"#,
        "err(failed 3)\n",
    );
}

#[test]
fn a_program_effect_of_the_same_name_stays_separate() {
    output(
        r#"use std::control::task::*
act task:
    pub signal: bool -> bool
my local (x:[task] _) = catch x:
    task::signal _, k -> local: k false
local: say: task::signal true
run: say: fork()"#,
        "false\ntrue\nfalse\n",
    );
    let err = Prelude::standard()
        .unwrap()
        .compile_script(
            r#"use std::control::task::*
act task:
    pub signal: bool -> bool
task::signal true"#
                .into(),
        )
        .err()
        .unwrap();
    assert!(err.unsupported_hint().unwrap().contains("catch"));
}

#[test]
fn branches_resume_with_their_own_copy_of_the_local() {
    output(
        r#"use std::control::task::*
run:
    my $x = 1
    if fork(): &x = 2
    say $x"#,
        "2\n1\n",
    );
}
