#![cfg(feature = "syntax")]
//! Public examples and playground results from the yulang2-oracle tag.
//! For ports with an explicit say, compare the displayed values.
use yu_core::effect::nominal::syntax::{
    Cause, Diagnostic, Prelude,
    script::{RunError, Script},
};

fn compile(source: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(source.into())
}

fn output(code: &str) -> String {
    let mut buf = Vec::new();
    compile(code).unwrap().run(&mut buf, 1024).unwrap();
    String::from_utf8(buf).unwrap()
}

macro_rules! example {
    ($test:ident, $path:literal, $stdout:literal) => {
        #[test]
        fn $test() {
            assert_eq!(
                output(include_str!(concat!("../../../", $path, ".yu"))),
                $stdout
            );
        }
    };
}

example!(struct_with, "examples/01_struct_with", "25\n");
example!(refs, "examples/02_refs", "(11, 21)\n");
example!(types, "examples/08_types", "42\n");
example!(
    optional_record_args,
    "examples/09_optional_record_args",
    "6\n2\n12\n12\n"
);
example!(cast, "examples/12_cast", "7\n");
example!(console, "examples/13_console", "Hello, World\n3\n");
example!(
    play_button,
    "web/playground/examples/yulang2-button",
    "<button>send</button>\n<button disabled></button>\n"
);
example!(
    play_console,
    "examples/playground/console",
    "hello from Yuami\n3\n"
);
example!(
    play_data_methods,
    "examples/playground/data-methods",
    "25\n"
);
example!(
    play_list_update,
    "examples/playground/list-update",
    "[2, 6, 4]\n"
);
example!(
    play_named_defaults,
    "web/playground/examples/yulang2-named-defaults",
    "1\n9\n12\n"
);
example!(play_types, "examples/playground/types", "(42, Yuami)\n");

#[test]
fn playground_first_edits_change_the_search_and_the_order_of_operations() {
    let dice = include_str!("../../../examples/playground/dice.yu");
    assert_eq!(
        output(dice),
        "[(1, 6), (2, 5), (3, 4), (4, 3), (5, 2), (6, 1)]\n"
    );
    assert_eq!(
        output(&dice.replace("total = 7", "total = 12")),
        "[(6, 6)]\n"
    );

    let colon = include_str!("../../../examples/playground/colon.yu");
    assert_eq!(output(colon), "7\n10\n");
    assert_eq!(output(&colon.replace("n = 2", "n = 4")), "11\n14\n");
}

#[test]
fn playground_errors_reach_type_checking() {
    for (code, cause) in [
        (
            include_str!("../../../web/playground/diagnostics/yulang2-type-mismatch.yu"),
            Cause::InconsistentTypes,
        ),
        (
            include_str!("../../../web/playground/diagnostics/yulang2-parameter-provenance.yu"),
            Cause::InconsistentTypes,
        ),
        (
            include_str!("../../../web/playground/diagnostics/yulang2-tuple-arity.yu"),
            Cause::Arity,
        ),
    ] {
        let d = compile(code).err().expect("invalid playground program");
        assert_eq!(d.cause, cause);
        assert!(!code[d.range].trim().is_empty());
    }
}

#[test]
fn failed_initializer_never_publishes_a_partial_write() {
    let code = "print \"prefix\"\nsay: 3 / 0\nsay \"unreachable\"";
    let p = compile(code).unwrap();
    for _ in 0..2 {
        let mut buf = Vec::new();
        assert!(matches!(p.run(&mut buf, 100), Err(RunError::Abort(_))));
        assert_eq!(buf, b"prefix");
    }
}

#[test]
fn ordered_initializers_and_roots() {
    let src = "my twice a = a * 2\ntwice 3\nmy q = twice 4\nsay q\nq + 2";
    let mut buf = Vec::new();
    assert_eq!(
        compile(src).unwrap().run(&mut buf, 100).unwrap(),
        ["6", "()", "10"]
    );
    assert_eq!(buf, b"8\n");
}

#[test]
fn earlier_reads_and_list_aliases_keep_the_old_value() {
    let src = "say: { my $x = [1, 2]; my before = $x; &x[0] = 5; (before, $x) }";
    assert_eq!(output(src), "([1, 2], [5, 2])\n");
}

#[test]
fn supplied_fields_do_not_run_their_defaults() {
    assert_eq!(
        output("my f {x = 1 / 0, y = x + 3} = y\nsay: f {x: 2}"),
        "5\n"
    );
}

#[test]
fn free_function_is_not_a_method() {
    assert!(matches!(
        compile("my inc a = a + 1\n(3).inc"),
        Err(Diagnostic {
            cause: Cause::Unknown(_),
            ..
        })
    ));
}

example!(for_last, "examples/03_for_last", "5\n");
example!(sub_return, "examples/04_sub_return", "5\n");
example!(local_change, "examples/playground/local-change", "15\n");
example!(first_over, "examples/playground/sub-return", "7\n");
example!(
    callback_hygiene,
    "examples/playground/callback-hygiene",
    "0\n"
);

#[test]
fn iterations_do_not_expand_code_or_consume_call_depth() {
    let sum = |n: &str| {
        compile(&format!(
            "say: {{ my $s = 0; for x in 1..{n}: &s = $s + x; $s }}"
        ))
        .unwrap()
    };
    let p = sum("100000");
    assert_eq!(p.control_words(), sum("0").control_words());
    assert_eq!(
        p.control_words(),
        sum("9999999999999999999999999999999").control_words()
    );
    let mut out = Vec::new();
    p.run(&mut out, 1).unwrap();
    assert_eq!(out, b"5000050000\n");
}

#[test]
fn both_branches_are_checked_and_only_the_selected_one_runs() {
    assert!(compile("if true: 1 else: unknown").is_err());
    assert!(compile("if false: return 1 else: 2").is_err());
    assert_eq!(
        output("say: if true: 42 else: builtin::abort \"stop\""),
        "42\n"
    );
}

#[test]
fn bound_is_saved_and_earlier_outputs_survive_abort() {
    let p = compile(
        "my $n = 3\n{for i in 1..$n: { &n = 0; say i; if i == 2: builtin::abort \"stop\" }}",
    )
    .unwrap();
    let mut out = Vec::new();
    assert!(matches!(p.run(&mut out,1),Err(RunError::Abort(m)) if &*m=="stop"));
    assert_eq!(out, b"1\n2\n");
}

#[test]
fn nested_control_does_not_capture_an_outer_exit() {
    let src = "say: sub:\n    for x in 0..:\n        for y in 0..:\n            if y == 3: last\n        if x == 7: return x + 1\n    0";
    assert_eq!(output(src), "8\n");
}

#[test]
fn comparisons_share_the_ordinary_numeric_compiler() {
    use yu_core::{
        fatal::Exit,
        recursive::branch::{Outcome, Value},
    };
    for (formula, result) in [
        ("1 / 2 < 1", true),
        ("1 > 1.5", false),
        ("1.5 > 1 / 2", true),
    ] {
        let p = Prelude::standard()
            .unwrap()
            .compile_program(formula.into())
            .unwrap();
        assert_eq!(
            p.run(0, Value::Bit(false), 3),
            Some(Exit::Return(Outcome::Value(Value::Bit(result))))
        );
        p.into_image().link().unwrap();
    }
}

#[test]
fn escape_specialization_uses_the_declared_operation_and_handler() {
    let src = include_str!("../../../lib/std/prelude.yu")
        .replace("sub", "escape")
        .replace("return", "quit");
    let module = Prelude::load(src.into()).unwrap();
    let code = module
        .compile_script("say: escape: { quit 15; 0 }".into())
        .unwrap();
    let mut out = Vec::new();
    code.run(&mut out, 1).unwrap();
    assert_eq!(out, b"15\n");
    assert!(
        module
            .compile_script("say: sub: { quit 15; 0 }".into())
            .is_err()
    );
}

#[test]
fn direct_and_callback_returns_have_distinct_handler_boundaries() {
    let source = "my leave x = return x
my inside f = sub: { f 5; 2 }
say: sub: { leave 37; 0 }
say: sub: { inside leave; 3 }
say: sub: { inside (\\x -> return x); 4 }";
    assert_eq!(output(source), "37\n5\n5\n");
    let unhandled = "my leave x = return x\nmy inside f = sub: { f 5; 2 }\ninside leave";
    assert!(matches!(
        compile(unhandled),
        Err(Diagnostic {
            cause: Cause::Unhandled(_),
            ..
        })
    ));
}

#[test]
fn labeled_sub_uses_the_lexical_binder_in_both_spellings() {
    let source = r#"say: sub 'outer: { sub 'inner: 'outer.return 31; 32 }
say: sub 'outer: { sub 'inner: return 'outer 20 + 3; 32 }
say: sub \'done -> 'done.return 44
say: sub \('done) -> 'done.return 45
say: sub 'done: { sub 'done: 'done.return 1; 46 }"#;
    assert_eq!(output(source), "31\n23\n44\n45\n46\n");
}

#[test]
fn a_label_can_escape_but_an_unrelated_handler_cannot_use_it() {
    let save = "my saved = sub 'done: 'done";
    assert_eq!(output(&format!("{save}\nsay 7")), "7\n");
    for body in [
        "saved.return 1",
        "sub 'done: saved.return 2",
        "if false: saved.return 3 else: 0",
    ] {
        let bad = compile(&format!("{save}\n{body}")).err().unwrap();
        assert!(matches!(bad.cause, Cause::Unhandled(_)), "{bad:?}");
    }
}

#[test]
fn loop_labels_target_their_own_iteration_and_exit() {
    let source = "my $once = true
for 'outer i in 1..4:
    for j in 0..3:
        if i == 2: next 'outer
        if i == 3: 'outer.last
        say j
        if $once:
            &once = false
            'outer.redo
        last
    say i
say 9";
    assert_eq!(output(source), "0\n0\n1\n9\n");
}

#[test]
fn explicit_bindings_shadow_the_prelude_glob_in_both_paths() {
    use yu_core::{
        fatal::Exit,
        recursive::branch::{Outcome, Value},
    };
    for name in ["next", "last", "redo"] {
        let src = format!("my {name} x = x - 1\n{name} 8");
        let program = Prelude::standard()
            .unwrap()
            .compile_program(src.as_str().into())
            .unwrap();
        assert_eq!(
            program.run(0, Value::Bit(false), 2),
            Some(Exit::Return(Outcome::Value(Value::Num(7.into()))))
        );
        assert_eq!(
            compile(&src).unwrap().run(&mut Vec::new(), 2).unwrap(),
            ["7"]
        );
    }
}

const PARITY: &str = "my even n = if n == 0: true else: odd (n - 1)
my odd n = if n == 0: false else: even (n - 1)";

#[test]
fn mutual_recursion_uses_runtime_calls_with_a_fixed_control_stream() {
    let parity = |n| compile(&format!("{PARITY}\nsay: even {n}\nodd {n}")).unwrap();
    let deep = parity(100_000);
    assert_eq!(deep.control_words(), parity(1).control_words());
    let mut out = Vec::new();
    assert_eq!(deep.run(&mut out, 100_002).unwrap(), ["()", "false"]);
    assert_eq!(out, b"true\n");
    assert!(matches!(
        parity(4).run(&mut Vec::new(), 5),
        Err(RunError::Timeout)
    ));
}

#[test]
fn recursive_calls_import_later_helpers_and_keep_sibling_budgets() {
    let code = "my fact n = if n == 0: 1 else: n * (fact (dec n))
my say_twice x = { say x; say x }
my dec n = n - 1
say_twice: (fact 6) + (fact 5)";
    assert_eq!(output(code), "840\n840\n");
}

#[test]
fn recursive_results_cross_guards_registers_and_label_exits() {
    let src = format!(
        "{PARITY}
my $result = false
say: sub 'done:
    for i in 1..5:
        &result = odd i
        if even i: 'done.return (i, $result)
    (0, true)"
    );
    assert_eq!(output(&src), "(2, false)\n");
    // §6.5. A join is a union until a consumer constrains it.
    let joined = format!("{PARITY}\nif true: even 0 else: 1\nif false: even 0 else: 1");
    assert_eq!(
        compile(&joined).unwrap().run(&mut Vec::new(), 100).unwrap(),
        ["true", "1"]
    );
    for wrong in [
        "even true",
        "my $n = 0\nif false: &n = odd 42",
        "my n: int = if true: even 0 else: 1\nn",
        "my n: int = if false: 1 else: even 0\nn",
        "my n: int = if true: 1 else: even 0\nn",
        "say: (odd 0) + 1",
    ] {
        assert!(compile(&format!("{PARITY}\n{wrong}")).is_err(), "{wrong}");
    }
}

#[test]
fn an_unused_recursive_body_is_checked_at_its_declaration() {
    let src = "my bad n = if n == 0: true + 1 else: bad (n - 1)\nsay 42";
    assert!(compile(src).is_ok());
    assert!(compile(&format!("{src}\nbad 3")).is_err());
    let src = "my bad n = if n == 0: (if 1: 2 else: 3) else: bad (n - 1)\nsay 42";
    let err = compile(src).err().unwrap();
    assert!(matches!(err.cause, Cause::Branch(_)));
    assert_eq!(
        &src[err.range],
        "if n == 0: (if 1: 2 else: 3) else: bad (n - 1)"
    );
}

#[test]
fn recursive_abort_and_timeout_publish_only_the_prefix() {
    let f = "my fail n = if n == 0: builtin::abort \"end\" else: fail (n - 1)";
    let script = compile(&format!("{f}\nprint \"ok\"\nsay: fail 10\nsay 1")).unwrap();
    for depth in [4, 40] {
        let mut out = Vec::new();
        let err = script.run(&mut out, depth).unwrap_err();
        if depth == 4 {
            assert!(matches!(err, RunError::Timeout));
        } else {
            assert!(matches!(err,RunError::Abort(ref m) if &**m=="end"));
        }
        assert_eq!(out, b"ok");
    }
}

#[test]
fn cli_run_depth_bounds_the_calls_and_never_controls_compilation() {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    let run = |args: &[&str]| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_yulang"))
            .args(args)
            .arg("-")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        writeln!(child.stdin.take().unwrap(), "{PARITY}\neven 100000").unwrap();
        child.wait_with_output().unwrap()
    };
    let check = run(&["check"]);
    assert!(check.status.success());
    assert!(check.stdout.is_empty());
    let short = run(&["run", "--depth", "20"]);
    assert!(!short.status.success());
    assert!(String::from_utf8_lossy(&short.stderr).contains("--depth"));
    let deep = run(&["run", "--depth", "100002", "--print-roots"]);
    assert!(deep.status.success());
    assert_eq!(deep.stdout, b"run roots [true]\n");
}

#[test]
fn tuple_result_holes_leave_the_other_components_checked() {
    assert_eq!(output("my a: (_, str) = (1, \"x\")\nsay a"), "(1, x)\n");
    assert_eq!(
        compile("my a: (_, str) = (1, true)\na")
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn tuple_roots_quote_computed_strings_and_say_emits_the_raw_text() {
    let src = r#"my s = "a" + "\n" + "\"" + "b"
("a\n\"" + "b", s)
say s"#;
    let mut stdout = Vec::new();
    let roots = compile(src).unwrap().run(&mut stdout, 16).unwrap();
    assert_eq!(roots, [r#"("a\n\"b", "a\n\"b")"#, "()"]);
    assert_eq!(stdout, b"a\n\"b\n");
}
