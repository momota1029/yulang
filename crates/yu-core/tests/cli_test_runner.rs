#![cfg(feature = "syntax")]
//! §2.3. The CLI runs one checked root at a time, including only
//! reachable initializers. Ordinary Script::run retains source order.
use std::{
    fs,
    io::Write,
    process::{Command, Output, Stdio},
};
use yu_core::effect::nominal::syntax::Prelude;

fn cli(src: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(["test", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(src.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn one_test_and_one_initialization_per_destructuring_declaration() {
    let src = r#"mod test group:
    my (a,b) = {println "init"; (1,2)}
    my sum = assert (a+b == 3)
    my second = assert (b == 2)"#;
    let suite = Prelude::standard()
        .unwrap()
        .compile_tests_at(src.into(), None)
        .unwrap();
    let mut logs = Vec::new();
    suite.run(50, |_, result, log| {
        result.unwrap();
        logs.push(log.to_vec());
    });
    assert_eq!(logs, [b"init\n"; 3]);
}

#[test]
fn failure_in_the_middle_does_not_stop_or_mix_bindings() {
    let out = cli(r#"println "OUTSIDE"
mod test output:
    my passing = { println "PASSING TEST OUTPUT"; assert true }
    my failing = { println "FAILING TEST OUTPUT"; assert false }
    my later = { println "LATER OUTPUT"; assert true }
mod test:
    my last = { println "LAST"; builtin::abort "stopped" }"#);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(out.stdout, b"test result: 2 passed; 2 failed\n");
    let text = String::from_utf8(out.stderr).unwrap();
    let (first, last) = text.split_once("FAIL <test#2>::last\n").unwrap();
    assert!(first.starts_with("FAIL output::failing\nassertion failure [yulang.assertion-failed]"));
    assert!(first.contains("--> line 4, column 5"));
    assert!(first.ends_with("  captured stdout:\n    FAILING TEST OUTPUT\n"));
    assert!(last.starts_with("runtime error: stopped\n"));
    assert!(last.ends_with("  captured stdout:\n    LAST\n"));
    for hidden in ["OUTSIDE", "PASSING TEST OUTPUT", "LATER OUTPUT"] {
        assert!(!text.contains(hidden), "{text}");
    }
}

#[test]
fn every_case_replays_its_resolved_initializers_once_in_source_order() {
    let src = r#"my unrelated = {println "unrelated"; assert false}
mod test group:
    my x = { println "x"; 1 }
    my f x = x + 1
    my a = {println "a"; assert (f 1 == 0)}
    my y = {println "y"; x}
    my z = {println "z"; assert (x + y == 1)}
    my lookup n = if n == 0: y else: lookup (n-1)
    my c = assert (lookup 2 == 0)
"#;
    let suite = Prelude::standard()
        .unwrap()
        .compile_tests_at(src.into(), None)
        .unwrap();
    let mut results = Vec::new();
    suite.run(50, |case, result, log| {
        results.push((
            case.name.clone(),
            result.is_ok(),
            String::from_utf8(log.to_vec()).unwrap(),
        ))
    });
    assert_eq!(
        results,
        [
            ("group::x".into(), true, "x\n".into()),
            ("group::a".into(), false, "a\n".into()),
            ("group::y".into(), true, "x\ny\n".into()),
            ("group::z".into(), false, "x\ny\nz\n".into()),
            ("group::c".into(), false, "x\ny\n".into()),
        ]
    );
}

#[test]
fn test_names_and_imported_dependencies_follow_the_module_graph() {
    let dir = std::env::temp_dir().join(format!("yu-cli-tests-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join("main.yu");
    fs::write(
        &path,
        r#"mod helper;
mod test user:
    use helper::x
    my imported = assert (x == 0)
    my path = assert (helper::y == 0)
    my local = {my x = 1; assert (x == 0)}
"#,
    )
    .unwrap();
    fs::write(
        dir.join("helper.yu"),
        r#"pub x = { println "x"; 3 }
pub y = { println "y"; 4 }
mod test own:
    my private = assert (y == 0)
"#,
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .arg("test")
        .arg(&path)
        .output()
        .unwrap();
    fs::remove_dir_all(&dir).unwrap();
    assert_eq!(out.status.code(), Some(1));
    let text = String::from_utf8(out.stderr).unwrap();
    assert_eq!(out.stdout, b"test result: 0 passed; 4 failed\n", "{text}");
    let failures: Vec<_> = text.split("FAIL ").skip(1).collect();
    assert_eq!(failures.len(), 4);
    let child = dir.join("helper.yu");
    assert!(
        failures[0].contains(&format!("--> {}:4:5", child.display())),
        "{text}"
    );
    assert!(
        failures[1].contains(&format!("--> {}:4:5", path.display())),
        "{text}"
    );
    for (failure, (name, log)) in failures.iter().zip([
        ("helper::own::private", "y"),
        ("user::imported", "x"),
        ("user::path", "y"),
    ]) {
        assert!(failure.starts_with(name));
        assert_eq!(
            failure.split_once("  captured stdout:\n").unwrap().1,
            format!("    {log}\n")
        );
    }
    assert!(failures[3].starts_with("user::local"));
    assert!(!failures[3].contains("captured stdout"));
}

#[test]
fn multiline_failure_uses_the_compiled_revision_and_the_whole_test() {
    let dir = std::env::temp_dir().join(format!("yu-test-source-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let path = dir.join("main.yu");
    let child = dir.join("checks.yu");
    let src = "mod test amount:\r\n    my multi =\r\n        my actual = 41\r\n        42 assert_eq actual\r\n    my next = assert true\r\n";
    fs::write(&child, src).unwrap();
    let suite = Prelude::standard()
        .unwrap()
        .compile_tests_at("mod checks;".into(), Some(&path))
        .unwrap();
    fs::remove_dir_all(&dir).unwrap();
    let mut failures = Vec::new();
    suite.run(100, |case, result, _| {
        if result.is_err() {
            failures.push(case.excerpt());
        }
    });
    assert_eq!(
        failures,
        [format!(
            "    --> {}:2:5\n    2 |     my multi =\n    3 |         my actual = 41\n    4 |         42 assert_eq actual",
            child.display()
        )]
    );
}

#[test]
fn long_tests_show_the_start_and_end_of_just_the_failing_declaration() {
    let out = cli(r#"mod test:
    my many =
        my a = 1
        my b = 2
        my c = 3
        my d = 4
        my e = 5
        my f = 6
        my g = 7
        my h = 8
        42 assert_eq a+b+c+d+e+f+g+h
    my other = assert true"#);
    let text = String::from_utf8(out.stderr).unwrap();
    assert_eq!(out.stdout, b"test result: 1 passed; 1 failed\n", "{text}");
    assert!(text.contains("--> line 2, column 5"));
    assert!(text.contains(" 2 |     my many =") && text.contains("| ..."));
    assert!(text.contains("11 |         42 assert_eq a+b+c+d+e+f+g+h"));
    assert!(!text.contains("my other"));
}

#[test]
fn success_is_quiet_and_compile_errors_precede_the_summary() {
    for (src, expected) in [
        ("println \"ignore\"", "test result: 0 passed; 0 failed\n"),
        (
            "mod test ok:\n    my helper x = x\n    my yes = {println \"ignore\"; assert (helper true)}",
            "test result: 1 passed; 0 failed\n",
        ),
    ] {
        let out = cli(src);
        assert!(out.status.success(), "{:?}", out.stderr);
        assert_eq!(out.stdout, expected.as_bytes());
        assert!(out.stderr.is_empty());
    }
    let out = cli("mod test:\n    my pass = println \"hidden\"\n    my bad = unknown_name");
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("unknown_name"));
}

#[test]
fn helpers_are_checked_but_only_value_bindings_are_counted() {
    let helpers = cli(
        "mod test:\n    my twice x = x * 2\n    my add(x, y) = x + y\n    my unused() = assert false",
    );
    assert!(helpers.status.success(), "{:?}", helpers.stderr);
    assert_eq!(helpers.stdout, b"test result: 0 passed; 0 failed\n");

    // Classify the left-hand side, even when a value is itself callable.
    let values = cli(r"mod test named:
    my twice x = x * 2
    my inc = \x -> x + 1
    my answer = 42 assert_eq twice(inc 20)");
    assert!(values.status.success(), "{:?}", values.stderr);
    assert_eq!(values.stdout, b"test result: 2 passed; 0 failed\n");

    let invalid = cli("mod test:\n    my unused x = unknown_helper x");
    assert!(!invalid.status.success());
    assert!(invalid.stdout.is_empty());
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("unknown_helper"));
}

#[test]
fn inferring_empty_cell_storage_keeps_test_initializers_isolated() {
    let out = cli(r#"my store x =
    my $xs = []
    &xs = (0..<2).fold $xs: \a i -> a+[(i,x)]
    $xs
my unrelated = {println "OUTSIDE"; assert false}
mod test group:
    my done = assert ((store [true])[0].1[0])
"#);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"test result: 1 passed; 0 failed\n");
    assert!(out.stderr.is_empty());
}

fn with_checks(command: &str, src: &str) -> Output {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.yu");
    fs::write(
        dir.path().join("checks.yu"),
        include_str!("../../../examples/infix/checks.yu"),
    )
    .unwrap();
    fs::write(&entry, src).unwrap();
    Command::new(env!("CARGO_BIN_EXE_yulang"))
        .arg(command)
        .arg(entry)
        .output()
        .unwrap()
}

#[test]
fn imported_assertion_keeps_the_expected_value_and_the_failing_test_line() {
    let out = with_checks(
        "test",
        concat!(
            include_str!("../../../examples/infix/main.yu"),
            "    my too_far = 13 should_match target\n"
        ),
    );
    let text = String::from_utf8(out.stderr).unwrap();
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert_eq!(out.stdout, b"test result: 3 passed; 1 failed\n", "{text}");
    for message in [
        "FAIL amount::too_far",
        "assertion failure [yulang.assertion-failed]",
        "expected 10 ± 2, got 13",
        "my too_far = 13 should_match target",
    ] {
        assert!(text.contains(message), "{text}");
    }
}

const ERRORS: &str = include_str!("../../../examples/infix/errors.yu");
const DATABASE: &str = r#"
error db_err:
    timeout int

my delayed n = if n == 0: 42 else: fail db_err::timeout n
"#;

#[test]
fn otherwise_only_forces_the_fallback_once_for_a_missing_key() {
    let cases = r#"
my read key =
    say key
    lookup key

my find key = key_err::wrap: read key otherwise read "backup"
say: find "home"
say: find "lost"
say: find "root"
say: db_err::wrap: delayed 1 otherwise 0
say: db_err::wrap: key_err::wrap: lookup "lost" otherwise delayed 2
"#;
    let out = with_checks("run", &format!("{ERRORS}{DATABASE}{cases}"));
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        concat!(
            "home\nok 42\n",
            "lost\nbackup\nerr(missing \"backup\")\n",
            "root\nerr(denied \"root\")\n",
            "err(timeout 1)\nerr(timeout 2)\n",
        )
    );
}

#[test]
fn otherwise_can_translate_missing_without_relabeling_denied() {
    let cases = r#"
error config_err:
    required str
    key from key_err

my read name = config_err::wrap:
    lookup name otherwise fail config_err::required name

say: read "home"
say: read "lost"
say: read "root"
"#;
    let out = with_checks("run", &format!("{ERRORS}{cases}"));
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        out.stdout,
        b"ok 42\nerr(required \"lost\")\nerr key(denied \"root\")\n"
    );
}

#[test]
fn otherwise_composes_with_returns_and_raises_without_extra_parentheses() {
    let cases = r#"    my retry = lookup "lost" otherwise lookup "home" returns 42
    my exhausted = lookup "lost" otherwise lookup "backup" raises missing "backup"
    my name = (lookup "lost").debug otherwise "anonymous" returns "anonymous"
    my chained = lookup "lost" otherwise lookup "backup" otherwise 20 + 1 returns 21
    my wrong = lookup "lost" otherwise lookup "root" returns 42
"#;
    let out = with_checks("test", &format!("{ERRORS}{cases}"));
    let text = String::from_utf8(out.stderr).unwrap();
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert_eq!(out.stdout, b"test result: 9 passed; 1 failed\n", "{text}");
    assert!(text.contains("FAIL keys::wrong\n"), "{text}");
    assert!(text.contains(r#"expected 42, got denied "root""#), "{text}");
    assert!(text.contains(cases.lines().last().unwrap()), "{text}");
}

#[test]
fn returns_compares_different_result_types_and_reports_unexpected_errors() {
    // The local operator must also typecheck when all its uses are skipped.
    let checked = with_checks("check", ERRORS);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );

    let cases = r#"    my plus_one = lookup "home" + 1 returns 43
    my as_text = (lookup "home").debug returns "42"
    my wrong = (lookup "home").debug returns "41"
    my denied_key = with_default "root" returns 0
"#;
    let out = with_checks("test", &format!("{ERRORS}{cases}"));
    let text = String::from_utf8(out.stderr).unwrap();
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert_eq!(out.stdout, b"test result: 7 passed; 2 failed\n", "{text}");
    let (wrong, denied) = text.split_once("FAIL keys::denied_key\n").unwrap();
    assert!(wrong.starts_with("FAIL keys::wrong\n"), "{wrong}");
    assert!(wrong.contains(r#"expected "41", got "42""#), "{wrong}");
    assert!(
        denied.contains(r#"expected 0, got denied "root""#),
        "{denied}"
    );
}

#[test]
fn returns_only_handles_the_selected_errors_of_the_call() {
    let cases = r#"
mod test db:
    my outer = case (db_err::wrap: delayed 1 returns 42):
        err(db_err::timeout n) -> 1 assert_eq n
        _ -> assert false
"#;
    let out = with_checks("test", &format!("{ERRORS}{DATABASE}{cases}"));
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"test result: 6 passed; 0 failed\n");

    let expr = r#"    my bad_expected = lookup "home" returns lookup "root""#;
    let out = with_checks("test", &format!("{ERRORS}{expr}"));
    let text = String::from_utf8(out.stderr).unwrap();
    assert!(!out.status.success() && out.stdout.is_empty(), "{text}");
    assert!(
        text.contains(r#"Unhandled("key_err::"#) && text.contains(expr),
        "{text}"
    );
}

#[test]
fn raises_checks_the_variant_and_payload_and_requires_an_error() {
    let cases = r#"    my wrong_key = lookup "else" raises absent
    my denied_key = lookup "root" raises absent
    my returned = lookup "home" raises absent
    my fatal = {builtin::abort "bug"; 42} raises absent
"#;
    let out = with_checks("test", &format!("{ERRORS}{cases}"));
    let text = String::from_utf8(out.stderr).unwrap();
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert_eq!(out.stdout, b"test result: 5 passed; 4 failed\n", "{text}");
    let mut failures = text.split("FAIL keys::").skip(1);
    for (line, message) in cases.lines().zip([
        r#"expected missing "lost", got missing "else""#,
        r#"expected missing "lost", got denied "root""#,
        r#"expected missing "lost", but the call returned normally"#,
        "runtime error: bug",
    ]) {
        let failure = failures.next().unwrap();
        assert!(
            failure.contains(line) && failure.contains(message),
            "{failure}"
        );
    }
}

#[test]
fn raises_selects_the_handler_before_forcing_the_call_and_skips_both_in_run() {
    check_delayed_assertion(
        r#"{say "call"; lookup "else"} raises {say "target"; missing "lost"}"#,
        r#"expected missing "lost", got missing "else""#,
    );
}

#[test]
fn returns_forces_each_side_once_in_tests_and_skips_both_in_run() {
    check_delayed_assertion(
        r#"{say "call"; lookup "home"} returns {say "target"; 41}"#,
        "expected 41, got 42",
    );
}

fn check_delayed_assertion(expr: &str, message: &str) {
    let run = with_checks(
        "run",
        &format!("{ERRORS}\nmy skipped = {expr}\nsay \"done\""),
    );
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(run.stdout, b"done\n");

    let test = with_checks("test", &format!("{ERRORS}    my traced = {expr}\n"));
    let text = String::from_utf8(test.stderr).unwrap();
    assert_eq!(test.status.code(), Some(1), "{text}");
    let trace = format!("  captured stdout:\n    target\n    call\n    {message}\n");
    assert!(text.ends_with(&trace), "{text}");
}

#[test]
fn raises_uses_the_selected_family_and_keeps_unrelated_errors_visible() {
    let db = r#"
my timed_out limit =
    my accepts issue = case issue:
        db_err::timeout n -> n == limit
    {wrap: db_err::wrap, accepts, label: "timeout %{limit}"}

mod test db:
    my timeout = delayed 1 raises timed_out 1
    my outer = case (db_err::wrap: delayed 1 raises absent):
        err(db_err::timeout n) -> 1 assert_eq n
        _ -> assert false
"#;
    let src = format!("{ERRORS}{DATABASE}{db}");
    let out = with_checks("test", &src);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"test result: 7 passed; 0 failed\n");

    let leaked = "    my unhandled = delayed 1 raises absent";
    let out = with_checks("test", &format!("{src}{leaked}"));
    let text = String::from_utf8(out.stderr).unwrap();
    assert!(!out.status.success() && out.stdout.is_empty(), "{text}");
    assert!(
        text.contains(r#"Unhandled("db_err::timeout")"#) && text.contains(leaked),
        "{text}"
    );
}
