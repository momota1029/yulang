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
