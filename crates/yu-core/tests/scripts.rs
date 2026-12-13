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
    "hello from Yulang\n3\n"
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
example!(play_types, "examples/playground/types", "(42, Yulang)\n");

#[test]
fn playground_errors_reach_type_checking() {
    for (code, cause) in [
        (
            include_str!("../../../web/playground/examples/yulang2-type-mismatch.yu"),
            Cause::InconsistentTypes,
        ),
        (
            include_str!("../../../web/playground/examples/yulang2-parameter-provenance.yu"),
            Cause::InconsistentTypes,
        ),
        (
            include_str!("../../../web/playground/examples/yulang2-tuple-arity.yu"),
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
