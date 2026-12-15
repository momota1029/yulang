#![cfg(feature = "syntax")]
//! §5.7 and §8. Error helpers are shallow handlers in the ordinary VM.
use yu_core::effect::nominal::syntax::{
    Cause, Diagnostic, Prelude,
    script::{RunError, Script},
};

const PATH: &str = "error path_err:
    not_found str
    denied str
";
const APP: &str = "error path_err:
    not_found str
    denied str
error app_err:
    path from path_err
    other int
";

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> (Vec<String>, String) {
    let code = compile(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let mut stdout = Vec::new();
    let roots = code.run(&mut stdout, 32).unwrap();
    (roots, String::from_utf8(stdout).unwrap())
}

#[test]
fn wrapping_success_failure_and_an_explicit_value() {
    assert_eq!(run(&format!("{PATH}42")).0, ["42"]);
    assert_eq!(
        run(&format!("{PATH}path_err::wrap: 42")).0,
        ["result::ok 42"]
    );
    let src = format!(
        r#"{PATH}my e:path_err=path_err::denied "A"
my _ = say e.show
my res: result int path_err = path_err::wrap: {{say 1; e.throw; say 3; 42}}
res"#
    );
    let (roots, writes) = run(&src);
    assert_eq!(roots, [r#"result::err(path_err::denied "A")"#]);
    assert_eq!(writes, "denied \"A\"\n1\n");
    assert!(compile(&src.replace("denied \"A\"", "denied 42")).is_err());
}

#[test]
fn fail_uses_the_imported_projection_and_can_be_shadowed() {
    let src = format!(
        r#"{APP}my read path = case path: "/ok" -> "data", _ -> fail path_err::not_found path
my res:result str app_err=app_err::wrap: read "/missing"
case res: ok text -> text, err err -> "error: " + err.show
my e:path_err=path_err::denied "A"
path_err::wrap: fail e
path_err::wrap: fail (path_err::denied "A")"#
    );
    let expected = [
        r#""error: path(not_found \"/missing\")""#,
        r#"result::err(path_err::denied "A")"#,
        r#"result::err(path_err::denied "A")"#,
    ];
    assert_eq!(run(&src).0, expected);
    let text = include_str!("../../../lib/std/prelude.yu").replace("prefix(fail)", "prefix(raise)");
    let other = Prelude::load(text.into()).unwrap();
    let renamed = other
        .compile_script(src.replace("fail", "raise").into())
        .unwrap();
    assert_eq!(renamed.run(&mut Vec::new(), 32).unwrap(), expected);
    assert!(other.compile_script(src.into()).is_err());
    assert_eq!(run("my fail n = n + 1\nfail 41").0, ["42"]);
    assert!(compile(&format!("{PATH}path_err::wrap: fail 42")).is_err());
}

#[test]
fn up_and_direct_wrap_agree_even_below_a_multi_shot_handler() {
    let nested = include_str!("../../../examples/playground/error-wrap.yu");
    let both = run(nested);
    assert_eq!(both.1, "file(not_found \"missing\")\n[42]\n");
    assert_eq!(both, run(&nested.replace("app_err::up: ", "")));
    let path = format!(
        r#"{APP}my f x = if x: path_err::denied "A" else: path_err::not_found "B"
app_err::wrap: app_err::up: f true
app_err::wrap: app_err::up: f false"#
    );
    assert_eq!(
        run(&path).0,
        [
            r#"result::err app_err::path(path_err::denied "A")"#,
            r#"result::err app_err::path(path_err::not_found "B")"#
        ]
    );
    assert_eq!(run(&path), run(&path.replace("app_err::up: ", "")));
    let direct = format!(
        r#"{APP}catch (app_err::up (path_err::denied "no")):
    app_err::path e, _ -> e.show"#
    );
    assert_eq!(run(&direct).0, [r#""denied \"no\"""#]);
    assert_eq!(run(&format!("{APP}app_err::up: 42")).0, ["42"]);
}

#[test]
fn callbacks_cannot_be_intercepted_without_permission() {
    let protected = format!(
        r#"{PATH}my f g = path_err::wrap: g()
f (\() -> path_err::denied "protected")"#
    );
    assert!(matches!(
        compile(&protected).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
    let outside = protected.replace("\nf (", "\npath_err::wrap: f (");
    let allowed = protected.replace("f g", "f (g: () -> [path_err] str)");
    assert_eq!(run(&outside), run(&allowed));
    assert_eq!(
        run(&allowed).0,
        [r#"result::err(path_err::denied "protected")"#]
    );
    let other = format!("{APP}path_err::wrap: app_err::other 2");
    assert!(matches!(
        compile(&other).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn packets_preserve_record_names_and_tuple_order() {
    let src = r#"error rec_err:
    bad { path: str, hint: str }
my f=rec_err::wrap: rec_err::bad {hint:"b",path:"a"}
case f: ok v -> "OK", err e -> case e: rec_err::bad r -> r.path
f"#;
    assert_eq!(
        run(src).0,
        [
            r#""a""#,
            r#"result::err(rec_err::bad {path: "a", hint: "b"})"#
        ]
    );
    assert!(compile(&src.replace("hint:\"b\"", "hint:2")).is_err());
    assert!(compile(&src.replace("hint:\"b\",", "")).is_err());
    let pair = r#"error pair_err:
    pair int str
    empty
pair_err::wrap: pair_err::pair (3,"abc")
pair_err::wrap: pair_err::empty"#;
    assert_eq!(
        run(pair).0,
        [
            r#"result::err(pair_err::pair 3 "abc")"#,
            "result::err pair_err::empty"
        ]
    );
    assert!(compile(&pair.replace("(3,\"abc\")", "(3,4)")).is_err());
}

#[test]
fn typecheck_both_result_cases_and_the_declared_payloads() {
    for body in [
        "case (path_err::wrap 42): ok n -> n, err e -> missing",
        "case (path_err::wrap (path_err::denied \"x\")): ok x -> missing, err e -> 3",
    ] {
        assert_eq!(
            compile(&format!("{PATH}{body}")).err().unwrap().cause,
            Cause::Unknown("missing".into())
        );
    }
    let incomplete = format!("{PATH}case (path_err::wrap 42): ok n -> n");
    assert_eq!(
        compile(&incomplete).err().unwrap().cause,
        Cause::NonExhaustiveCase
    );
    for body in [
        "my x:result int path_err=path_err::wrap: \"wrong\"\nx",
        "my x:result int app_err=path_err::wrap: 1\nx",
        "catch (path_err::denied \"x\"): path_err::denied x,k -> k 1",
        "path_err::up: 1",
        "error invalid:\n    bad from missing\n42",
    ] {
        let src = format!("{APP}{body}");
        assert!(compile(&src).is_err(), "{src}");
    }
}

#[test]
fn fatal_exits_bypass_wrap_and_skip_following_effects() {
    for (body, msg) in [
        ("builtin::abort \"boom\"", "boom"),
        ("[1][2]", "index 2 out of bounds for length 1"),
    ] {
        let code = compile(&format!("{PATH}path_err::wrap: {body}\nsay 5")).unwrap();
        let mut writes = Vec::new();
        assert!(matches!(code.run(&mut writes,32), Err(RunError::Abort(s)) if s.as_ref()==msg));
        assert!(writes.is_empty());
    }
}

#[test]
fn unannotated_bindings_construct_errors_and_only_evaluate_the_payload() {
    let src = r#"error issue 'a:
    empty
    item 'a
    name str
act ask:
    our get: () -> int
our keep x =
    my e = issue::item x
    e
our read() =
    my e = issue::item (ask::get())
    e
our pure() =
    my e = issue::empty
    7
my unit_value = issue::empty
my value = (issue::name "x")
my unrelated = ()
my pair = (1, 2)
(unit_value.show, value.show, (keep 42).show, (issue::wrap: issue::empty), (issue::wrap: fail issue::empty), unrelated, pair)"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("keep".into(), Some("'a -> issue 'a".into())),
            ("read".into(), Some("() -> [ask] issue int".into())),
            ("pure".into(), Some("() -> int".into())),
        ]
    );
    assert_eq!(
        code.run(&mut Vec::new(), 100).unwrap(),
        [
            r#"("empty", "name \"x\"", "item 42", result::err issue::empty, result::err issue::empty, (), (1, 2))"#
        ]
    );
    assert!(compile("error problem:\n    msg str\nmy bad = problem::msg 1").is_err());
}

#[test]
fn generated_error_handlers_infer_open_value_and_residual_rows() {
    let source = format!(
        "{APP}\
our boom x = fail (path_err::denied x)
our raise (e: path_err) = fail e
our protect (a: [app_err, path_err] _) = app_err::wrap: a
our lift (a: [path_err] _) = app_err::up: a
our opaque f = app_err::wrap: f()
our captured x = app_err::wrap: boom x"
    );
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    let expected = [
        ("boom", "str -> [path_err] never"),
        ("raise", "path_err -> [path_err] never"),
        (
            "protect",
            "'a [app_err, path_err, 'r] -> ['r] result 'a app_err",
        ),
        ("lift", "'a [path_err, 'r] -> ['r, app_err] 'a"),
        ("opaque", "(() -> ['e] 'a) -> ['e] result 'a app_err"),
        ("captured", "str -> result never app_err"),
    ];
    assert_eq!(
        types,
        expected.map(|(name, ty)| (name.to_owned(), Some(ty.to_owned())))
    );
}

#[test]
fn an_effect_annotation_converts_only_visible_linked_errors() {
    let functions = r#"our read_path(path:str): [path_err] str = fail (path_err::denied path)
our read_as_app(path:str): [app_err] str = read_path path
our unchanged(path:str): [app_err] str = path"#;
    let source = format!("{APP}{functions}");
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.clone().into())
        .unwrap();
    assert_eq!(types[1].1.as_deref(), Some("str -> [app_err] str"));
    assert_eq!(types[2].1.as_deref(), Some("str -> str"));
    // An outer wrap would also catch path_err directly. This arm only
    // accepts the converted request, so it checks execution of the cast.
    let call = format!("{source}\ncatch (read_as_app \"x\"): app_err::path e, _ -> e.show");
    assert_eq!(run(&call).0, [r#""denied \"x\"""#]);
    let unlinked = source.replace("    path from path_err\n", "");
    assert!(matches!(
        compile(&unlinked).err().unwrap().cause,
        Cause::InconsistentTypes
    ));
}

#[test]
fn a_callback_row_is_not_a_concrete_error_to_convert() {
    let source = format!("{APP}our run_abstract(action: () -> ['e] int): ['e] int = action()");
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.clone().into())
        .unwrap();
    assert_eq!(types[0].1.as_deref(), Some("(() -> ['e] int) -> ['e] int"));
    assert_eq!(run(&format!("{source}\nrun_abstract (\\() -> 7)")).0, ["7"]);
    let call = format!("{source}\npath_err::wrap: run_abstract (\\() -> path_err::denied \"x\")");
    assert_eq!(run(&call).0, [r#"result::err(path_err::denied "x")"#]);
    let concrete = source.replace("= action()", "= path_err::denied \"x\"");
    assert!(matches!(
        compile(&concrete).err().unwrap().cause,
        Cause::InconsistentTypes
    ));
}

#[test]
fn tuple_patterns_dispatch_both_result_tags_and_their_dynamic_error_payloads() {
    let source = r#"error issue:
    closed
    bad str
my closed = issue::closed
my bad = issue::bad "other"
our choose c = if c: result::ok () else: result::err closed
our classify x y = case (x, y):
    (result::ok (), result::err issue::closed) -> 1
    _ -> 0
our nested c = classify (choose true) (result::err (if c: closed else: bad))
(classify (choose true) (choose false), classify (choose false) (choose false),
 classify (choose true) (choose true), nested false, nested true)"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(
        types[1].1.as_deref(),
        Some("result () any -> result any issue -> int")
    );
    assert_eq!(script.run(&mut vec![], 64).unwrap(), ["(1, 0, 0, 0, 1)"]);
    let wrong = source.replace(
        "my closed = issue::closed",
        "error other:\n    closed\nmy closed = other::closed",
    );
    assert!(compile(&wrong).is_err());
}
