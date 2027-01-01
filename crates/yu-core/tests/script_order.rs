#![cfg(feature = "syntax")]
//! The public script entry must preserve module typing and source order.
use std::{
    io::Write,
    process::{Command, Stdio},
};
use yu_core::effect::nominal::syntax::{
    Cause, Diagnostic, Prelude,
    script::{RunError, Script},
};

fn compile(source: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(source.into())
}

fn run(source: &str) -> (Vec<String>, String) {
    let mut output = Vec::new();
    let roots = compile(source)
        .unwrap_or_else(|e| panic!("{source}: {e:?}"))
        .run(&mut output, 100)
        .unwrap();
    (roots, String::from_utf8(output).unwrap())
}

#[test]
fn forward_declarations_and_lexical_capture_across_observations() {
    assert_eq!(run("my a = b + 1\nmy b = 2\na").0, ["3"]);
    assert_eq!(run("my a = f 1\nmy f x = x + 1\na").0, ["2"]);
    let src = "my x = 3 + 1
my f i = x + i
x
my x = x + 5
my g x = f x
say: g x
g x";
    let (roots, output) = run(src);
    assert_eq!(roots, ["4", "()", "13"]);
    assert_eq!(output, "13\n");
    assert!(run("my a = 1 + 2\nmy b = a + 1").0.is_empty());
    assert_eq!(run("my say x = x+1\nsay 41").0, ["42"]);
}

#[test]
fn a_root_cannot_run_before_a_transitive_capture_is_available() {
    let src = "my f x = g x\nmy g x = x + base\nsay: f 0\nmy base = 40+2";
    let d = compile(src).err().unwrap();
    assert_eq!(d.cause, Cause::BeforeInitialization("base".into()));
    assert_eq!(src[d.range].trim(), "base");
    assert_eq!(
        run("my f x = g x\nmy g x = x + base\nmy base = 40+2\nf 0").0,
        ["42"]
    );
}

#[test]
fn an_indexed_call_cannot_read_a_later_initializer() {
    let setup = "my compute n = n\nmy h x = x + late\nmy id x = x\n";
    for items in ["[h]", "[id, h]"] {
        let src = format!("{setup}my fs = {items}\nmy k = (fs[0]) 1\nmy late = compute 3\nsay k");
        let error = compile(&src).err().expect(&src);
        assert_eq!(error.cause, Cause::BeforeInitialization("late".into()));
        assert_eq!(src[error.range].trim(), "late");
    }
    for tail in [
        "my late = compute 3\nmy k = (fs[0]) 1\nsay k",
        "my k () = (fs[0]) 1\nmy late = compute 3\nsay: k()",
    ] {
        assert_eq!(run(&format!("{setup}my fs = [h]\n{tail}")).1, "4\n");
    }
}

#[test]
fn check_and_run_both_validate_unused_definitions_but_only_run_emits_output() {
    for args in [&["check"][..], &["run", "--print-roots"]] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_yulang"))
            .args(args)
            .arg("-")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        writeln!(
            child.stdin.take().unwrap(),
            "say 41\nmy invalid x = no_such_function x\n42"
        )
        .unwrap();
        let result = child.wait_with_output().unwrap();
        assert!(!result.status.success());
        assert_eq!(
            result.stdout,
            if args[0] == "run" {
                b"41\n".as_slice()
            } else {
                b""
            }
        );
        assert!(String::from_utf8_lossy(&result.stderr).contains("no_such_function"));
    }
    for suffix in ["", "\n42", "\nsay 42", "\n{my $a=42; $a}"] {
        assert!(compile(&format!("my bad x = true+1{suffix}")).is_ok());
        assert!(compile(&format!("my bad x = true+1{suffix}\nbad 0")).is_err());
        assert!(
            compile(&format!("my bad (x:int):int = true+1{suffix}")).is_err(),
            "{suffix}"
        );
    }
    let src = "my f x = if x: 1 else: 0\n42\nf 22\n0";
    let d = compile(src).err().unwrap();
    assert_eq!(d.cause, Cause::InconsistentTypes);
    assert_eq!(src[d.range].trim(), "f 22");
}

#[test]
fn constructors_consumers_roles_and_shallow_actions_use_the_same_entry() {
    let src = "enum maybe 'a = empty | full 'a
use maybe::*
my get v = case v: empty -> 0, full x -> x
get (full 42)
get empty
full 7
empty";
    assert_eq!(run(src).0, ["42", "0", "maybe::full 7", "maybe::empty"]);
    assert_eq!(
        run("just 7\nnil\nok false").0,
        ["opt::just 7", "opt::nil", "result::ok false"]
    );
    let src = "role Decode 'a:
    type value
    our a.decode: value
impl Decode int:
    type value = bool
    our n.decode = n == 0
(0).decode
(1).decode";
    assert_eq!(run(src).0, ["true", "false"]);
    let src = "act ask:
    our run(x: [ask] _) = catch x:
        ask::choose true, k -> k(7)
        v -> v
    our finish(x: [_] _) = catch x:
        choose b, _ -> 8
    our choose: bool -> int
(ask::choose true).run.finish
(ask::choose false).run.finish";
    assert_eq!(run(src).0, ["7", "8"]);
}

#[test]
fn list_demands_flow_back_through_earlier_reads() {
    assert_eq!(
        run("my xs = [1,2]\nxs[0]\nmy ys: list rat = xs\nys[1]").0,
        ["1/1", "2/1"]
    );
    let uses = "my b: list int = a\nmy c: list str = a\n42";
    assert_eq!(run(&format!("my a = []\n{uses}")).0, ["42"]);
    assert!(compile(&format!("my f x = []\nmy a = f 0\n{uses}")).is_err());
}

#[test]
fn output_commits_once_even_if_a_later_initializer_aborts() {
    let src = r#"print "a"
say 41
my x = builtin::abort "done"
say 42"#;
    let mut out = Vec::new();
    assert!(
        matches!(compile(src).unwrap().run(&mut out, 32), Err(RunError::Abort(msg)) if &*msg == "done")
    );
    assert_eq!(out, b"a41\n");
}

#[test]
fn primitive_operator_instances_do_not_share_a_default_domain() {
    let src = r#"my twice x = x + x
my half x = x / 2
twice 21
twice "a"
twice (half 3.0)
twice (1 / 3)
half 3
twice "b""#;
    assert_eq!(
        run(src).0,
        ["42", r#""aa""#, "3.0", "2/3", "3/2", r#""bb""#]
    );
    assert_eq!(
        run(r#"my f x = x + "!"
f "hello""#)
        .0,
        [r#""hello!""#]
    );
    assert!(
        compile(
            r#"my f x = x + "!"
f 1"#
        )
        .is_err()
    );
    assert!(compile(r#"1 + "s""#).is_err());
}

#[test]
fn script_enum_payloads_survive_handler_results_and_share_constructor_scope() {
    let src = "act failer:
    our miss: () -> never
my tryit(x: [failer] _) = catch x:
    failer::miss(), _ -> opt::nil
    v -> opt::just v
my a = tryit (3, 4, 5)
a
say a
tryit (failer::miss())
case a: nil -> 0, just (x,y,z) -> x+y+z";
    let (roots, stdout) = run(src);
    assert_eq!(roots, ["opt::just (3, 4, 5)", "()", "opt::nil", "12"]);
    assert_eq!(stdout, "just (3, 4, 5)\n");
    let local = src
        .replace("opt::just", "box::full")
        .replace("opt::nil", "box::empty")
        .replace("nil ->", "empty ->")
        .replace("just (x", "full (x");
    let user = format!("enum box 'a = empty | full 'a\nuse box::*\n{local}");
    assert_eq!(
        run(&user).0,
        ["box::full (3, 4, 5)", "()", "box::empty", "12"]
    );
    for bad in [
        src.replace("nil -> 0, ", ""),
        src.replace("opt::nil", "opt::nil 1"),
        src.replace("just (x,y,z)", "err (x,y,z)"),
        src.replace("my a =", "my a: opt int ="),
    ] {
        assert!(compile(&bad).is_err(), "{bad}");
    }
}

#[test]
fn a_payload_binder_cannot_hide_a_type_error_in_an_unused_arm() {
    use yu_core::recursive::branch::Error;
    let lib = Prelude::standard().unwrap();
    for prefix in ["", "our apply g x = g x\n"] {
        for binder in ["e", "err"] {
            for call in ["", "\nf (result::ok 3)", "\nf (result::err 2)"] {
                let src = format!(
                    "{prefix}our f r = case r: result::ok x -> x, result::err {binder} -> 1 + true{call}"
                );
                if call.is_empty() {
                    let script = compile(&src).unwrap();
                    assert!(
                        script
                            .schemes()
                            .last()
                            .unwrap()
                            .1
                            .to_string()
                            .contains("where ('b | int | bool): Add")
                    );
                    continue;
                }
                let error = lib
                    .inspect_script(src.clone().into())
                    .err()
                    .unwrap_or_else(|| panic!("accepted {src}"));
                assert!(
                    matches!(
                        error.cause,
                        Cause::InconsistentTypes | Cause::Branch(Error::Inconsistent)
                    ),
                    "{src}: {error:?}"
                );
                assert!(lib.compile_script(src.into()).is_err());
            }
        }
    }
}

#[test]
fn result_parameters_follow_declaration_order_with_or_without_apply() {
    let lib = Prelude::standard().unwrap();
    for prefix in ["", "our apply g x = g x\n"] {
        for (body, expected) in [
            (
                "result::ok x -> x, result::err err -> 0",
                "result 'a any -> ('a | int)",
            ),
            (
                "result::err e -> e, result::ok x -> 1",
                "result any 'a -> ('a | int)",
            ),
        ] {
            let src = format!("{prefix}our pick r = case r: {body}");
            let (_, types) = lib.inspect_script(src.into()).unwrap();
            let (name, scheme) = types.last().unwrap();
            assert_eq!(name, "pick");
            assert_eq!(scheme.as_deref(), Some(expected));
        }
    }
}

#[test]
fn higher_order_headers_share_the_lexical_order_of_their_callers() {
    let src = "my result = apply plus n
my n = 2
my apply f x = f x
my base = result + 2
my plus i = i + 1
my add i = base + i
my base = base + 5
apply add base";
    assert_eq!(run(src).0, ["15"]);
    let bad = "my apply f x = f x\nmy f x = g x\nmy g x = x+base\napply f 0\nmy base = 40+2";
    let err = compile(bad).err().unwrap();
    assert_eq!(err.cause, Cause::BeforeInitialization("base".into()));
    assert_eq!(&bad[err.range], "base");
}

#[test]
fn result_roots_and_display_do_not_depend_on_unrelated_declarations() {
    for suffix in ["", "\nmy h {x=0} a = a"] {
        assert_eq!(run(&format!("ok false{suffix}")).0, ["result::ok false"]);
        assert_eq!(run(&format!("err 2{suffix}")).0, ["result::err 2"]);
        let source = format!("say (ok false)\nsay (err \"bad\"){suffix}");
        assert_eq!(run(&source).1, "ok false\nerr \"bad\"\n");
    }
}

#[test]
fn unary_roots_group_only_exposed_payload_spaces() {
    let (roots, output) = run(r#"enum box 'a = empty | full 'a
use box::*
my choose b = just (if b: full 7 else: empty)
choose false
choose true
ok (full 7)
full (just (ok 7))
err (just (ok (full 7)))
ok "x y"
err (1, 2)
just [1, 2]
say (just (just 4))"#);
    assert_eq!(
        roots,
        [
            "opt::just box::empty",
            "opt::just(box::full 7)",
            "result::ok(box::full 7)",
            "box::full opt::just(result::ok 7)",
            "result::err(opt::just result::ok(box::full 7))",
            r#"result::ok "x y""#,
            "result::err (1, 2)",
            "opt::just [1, 2]",
            "()"
        ]
    );
    assert_eq!(output, "just(just 4)\n");
}

#[test]
fn constructors_use_the_same_grouping_for_roots_say_and_debug() {
    let src = r#"enum box 'a = empty | full 'a
use box::*
error path_err:
    denied str
my e = path_err::denied "A"
my choose b = just (if b: full 7 else: empty)
my items = (err e, ok false, ok (-1), choose false, choose true)
items
say items
say "%?{items}"
say (err e).debug
say (just (full 7)).debug
say "two words"
say (err "two words")"#;
    let (roots, output) = run(src);
    let all = r#"(result::err(path_err::denied "A"), result::ok false, result::ok -1, opt::just box::empty, opt::just(box::full 7))"#;
    assert_eq!(roots, [all, "()", "()", "()", "()", "()", "()"]);
    assert_eq!(
        output,
        format!(
            r#"(err(denied "A"), ok false, ok -1, just empty, just(full 7))
{all}
result::err(path_err::denied "A")
opt::just(box::full 7)
two words
err "two words"
"#
        )
    );
}

#[test]
fn constructor_packets_use_the_selected_childs_outer_spacing() {
    let source = r#"enum box:
    empty
    full int
enum pair:
    duo box int
enum parcel:
    pack pair int
my choose b = if b: box::full 7 else: box::empty
my full = pair::duo(choose true, 3)
my empty = pair::duo(choose false, 3)
full
empty
parcel::pack(full, 9)
parcel::pack(empty, 9)
say (full, empty)
say full.debug"#;
    let (roots, output) = run(source);
    assert_eq!(
        roots,
        [
            "pair::duo(box::full 7, 3)",
            "pair::duo box::empty 3",
            "parcel::pack pair::duo(box::full 7, 3) 9",
            "parcel::pack(pair::duo box::empty 3, 9)",
            "()",
            "()"
        ]
    );
    assert_eq!(
        output,
        "(duo(full 7, 3), duo empty 3)\npair::duo(box::full 7, 3)\n"
    );
}

#[test]
fn dense_arguments_keep_the_space_between_name_and_payload() {
    let source = r#"enum packet:
    vector (vec int, int)
    matrix (mat int, int)
my v=vec [1,2]
my m=mat [[3,4]]
v
m
opt::just(v)
opt::just(m)
result::ok(opt::just(v))
packet::vector(v,9)
packet::matrix(m,8)
say (opt::just(v), opt::just(m))
say (packet::vector(v,9)).debug
say (result::ok(opt::just(v))).debug"#;
    let (roots, output) = run(source);
    assert_eq!(
        roots,
        [
            "vec [1, 2]",
            "mat [[3, 4]]",
            "opt::just(vec [1, 2])",
            "opt::just(mat [[3, 4]])",
            "result::ok opt::just(vec [1, 2])",
            "packet::vector(vec [1, 2], 9)",
            "packet::matrix(mat [[3, 4]], 8)",
            "()",
            "()",
            "()",
        ]
    );
    assert_eq!(
        output,
        "(just(vec [1, 2]), just(mat [[3, 4]]))\npacket::vector(vec [1, 2], 9)\nresult::ok opt::just(vec [1, 2])\n"
    );
}

#[test]
fn dynamic_view_observation_keeps_the_selected_constructor() {
    let source = r#"my choose b = std::data::list::view_raw (if b: [7,8] else: [])
opt::just(choose true)
opt::just(choose false)
say (choose true)"#;
    let (roots, output) = run(source);
    assert_eq!(
        roots,
        [
            "opt::just(list_view::node [7] [8])",
            "opt::just list_view::empty",
            "()"
        ]
    );
    assert_eq!(output, "node [7] [8]\n");
}

#[test]
fn constructor_spacing_follows_the_rendered_record_form() {
    let source = r#"struct point (int,int)
struct named {x:int,y:int}
struct quoted {value:str,ignored:int} derives Debug via value
struct delegated {value:opt int,ignored:int} derives Debug via value
enum packet:
    pair point int
my wrap b = delegated {value:(if b: opt::just 7 else: opt::nil),ignored:0}
ok (point(3,4))
ok (named {x:3,y:4})
ok (quoted {value:"two words",ignored:0})
ok (wrap true)
ok (wrap false)
packet::pair(point(3,4),5)
say (ok (point(3,4)))
say (ok (wrap true))
say (ok (wrap false))"#;
    let (roots, output) = run(source);
    assert_eq!(
        roots,
        [
            "result::ok point(3, 4)",
            "result::ok(named { x: 3, y: 4 })",
            r#"result::ok "two words""#,
            "result::ok(opt::just 7)",
            "result::ok opt::nil",
            "packet::pair point(3, 4) 5",
            "()",
            "()",
            "()"
        ]
    );
    assert_eq!(output, "ok point(3, 4)\nok(just 7)\nok nil\n");
}

#[test]
fn error_packets_distinguish_argument_lists_from_tuple_values() {
    let src = r#"error issue:
    pair int str
    bad { path: str, hint: str }
my a = issue::wrap: issue::pair (3, "a b")
my b = issue::wrap: issue::bad {hint:"b",path:"a"}
my c = ok (3, "a b")
(a, b, c)
say (a, b, c)"#;
    let (roots, output) = run(src);
    assert_eq!(
        roots,
        [
            r#"(result::err(issue::pair 3 "a b"), result::err(issue::bad {path: "a", hint: "b"}), result::ok (3, "a b"))"#,
            "()"
        ]
    );
    assert_eq!(
        output,
        "(err(pair 3 \"a b\"), err(bad {path: \"a\", hint: \"b\"}), ok (3, \"a b\"))\n"
    );
}

#[test]
fn records_keep_names_and_custom_debug_methods_keep_priority() {
    let src = r#"struct cfg { z: int, a: int } with:
    our c.debug = "custom"
my c = cfg {z:3, a:1}
my value = (ok {z:3, a:1}, just c)
value
say value
say c.debug
say (just 1).debug
say {debug:"field",}.debug"#;
    let (roots, output) = run(src);
    assert_eq!(
        roots,
        [
            "(result::ok {a: 1, z: 3}, opt::just(cfg { z: 3, a: 1 }))",
            "()",
            "()",
            "()",
            "()"
        ]
    );
    assert_eq!(
        output,
        "(ok {a: 1, z: 3}, just(cfg { z: 3, a: 1 }))\ncustom\nopt::just 1\nfield\n"
    );
}

#[test]
fn anonymous_records_display_in_name_order_with_quoted_components() {
    assert_eq!(run("my p = {x:1, y:2}\nsay p").1, "{x: 1, y: 2}\n");
    let (_, output) = run(r#"my p = {z:"two words", a:{x:1,}}
say p
say p.show"#);
    assert_eq!(output, "{a: {x: 1}, z: \"two words\"}\n".repeat(2));
}

#[test]
fn unused_calls_need_an_arrow_even_without_record_or_list_constraints() {
    let lib = Prelude::standard().unwrap();
    for expr in [
        "() = 1 true",
        "x = 1(2)",
        "x = \"hi\" x",
        "(f: int) = f 1",
        "x = (if x: 1 else: 2) true",
        "x = (\\y -> y true) 1",
    ] {
        for prefix in ["", "my unused = {x:1,}\n"] {
            let src = format!("{prefix}our bad {expr}");
            for err in [
                lib.inspect_script(src.clone().into()).err(),
                compile(&src).err(),
            ] {
                assert_eq!(err.expect(&src).cause, Cause::InconsistentTypes, "{src}");
            }
        }
    }
    assert_eq!(run("our apply f = f 1\napply (\\x -> x)").0, ["1"]);
    assert!(compile("our mixed x = if x: 1 else: (\\y -> y)").is_ok());
}

fn run_cli(source: &str) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(["run", "--print-roots", "-e", source])
        .output()
        .unwrap()
}

#[test]
fn run_reports_an_independent_type_error_after_emitting_output_once() {
    for source in [
        "say 41\nmy bad(x:int):int = x + false\n42",
        "my bad(x:int):int = x + false\nsay 41\n42",
        "my f x = g x\nsay: f 40\nmy g x = x+1\nmy bad x = 1 2",
        "say 41\npub bad(x:int):int = x + false",
        "our id x = x\nsay: id 41\nour bad(x:int):int = id (x + false)",
        "my id x = x\nmy f x = id x\nmy bad x = f (1 2)\nsay: id 41",
        "say 41\nmy bad x = missing x",
    ] {
        let error = compile(source).err().unwrap();
        let full = Prelude::standard()
            .unwrap()
            .check_at(source.into(), None, false)
            .err()
            .unwrap();
        assert_eq!((&full.range, &full.cause), (&error.range, &error.cause));
        let result = run_cli(source);
        assert!(!result.status.success());
        assert_eq!(result.stdout, b"41\n");
        let stderr = String::from_utf8(result.stderr).unwrap();
        let location = format!("<eval>.yu:{:?}: {:?}", error.range, error.cause);
        assert!(stderr.contains(&location), "{stderr}");
    }
}

#[test]
fn run_keeps_both_an_abort_and_the_remaining_type_error() {
    let invalid = "my bad(x:int):int = x + false";
    let source = format!("say 41\nbuiltin::abort \"stopped\"\n{invalid}");
    let result = run_cli(&source);
    assert!(!result.status.success());
    assert_eq!(result.stdout, b"41\n");
    let stderr = String::from_utf8(result.stderr).unwrap();
    assert!(stderr.starts_with("stopped\n"), "{stderr}");
    assert!(stderr.contains("InconsistentTypes"), "{stderr}");
    assert!(stderr.contains("3 | my bad"), "{stderr}");

    let result = run_cli("say 41\nbuiltin::abort \"stopped\"\nmy unused x = x+1");
    assert!(!result.status.success());
    assert_eq!(result.stdout, b"41\n");
    assert_eq!(result.stderr, b"stopped\n");
}

#[test]
fn roots_dependencies_and_initializers_are_checked_before_running() {
    for source in [
        "say 41\nbad 1\nmy bad(x:int):int = x + false",
        "say 41\nmy a x = bad x\nmy bad(x:int):int = x + false\na 1",
        "say 41\nmy a x = bad x\nmy bad(x:int):int = x + false\nmy y = a 1",
        "say 41\nmy x = 1 2\nmy other x = x",
        "say 41\nmy x = 1+2\nmy bad(y:int):int = x + false",
        "say 41\nmy bad(x:int):int = x + false\nmy bad x = x",
        "say 41\nmy n = 1+2\nmy f x = x+n\nmy bad x = f (1 2)",
        "say 41\nour a x = b x\npub b x = x + false\na 1",
        "say 41\nmy id x = x\nmy cycle x = if true: id (1 2) else: cycle x\nid 42",
    ] {
        assert!(compile(source).is_err(), "{source}");
        let result = run_cli(source);
        assert!(!result.status.success(), "{source}");
        assert!(result.stdout.is_empty(), "{source}");
        assert!(!result.stderr.is_empty(), "{source}");
    }
}

#[test]
fn a_shared_provider_keeps_both_diagnostics_after_io() {
    let source = "my id x = x\nsay: id 41\nbuiltin::abort \"stop\"\nmy bad x = id (1 2)";
    let result = run_cli(source);
    assert_eq!(result.stdout, b"41\n");
    assert!(!result.status.success());
    let stderr = String::from_utf8(result.stderr).unwrap();
    assert!(stderr.starts_with("stop\n"), "{stderr}");
    assert!(stderr.contains("56..64: InconsistentTypes"), "{stderr}");
}

#[test]
fn running_does_not_repeat_earlier_roots_or_evaluate_unused_bodies() {
    let source = "my spare n = if n == 0: 0 else: spare (n - 1)
my first x = second x
my second x = x+1
say: first 41
my a = say 43
first 43";
    let result = run_cli(source);
    assert!(result.status.success(), "{:?}", result.stderr);
    assert_eq!(result.stdout, b"42\n43\nrun roots [(), 44]\n");
}

#[test]
fn run_api_distinguishes_a_preflight_error_from_an_error_after_io() {
    use yu_core::effect::nominal::syntax::script::{Host, ScriptError};
    let lib = Prelude::standard().unwrap();
    let mut out = Vec::new();
    let src = "say 41\nmy bad(x:int):int = x + false";
    let run = |source: &str, host, out: &mut Vec<u8>| {
        lib.run_at(source.into(), None, out, 100, host, &[])
    };
    assert!(matches!(
        run(&format!("{src}\nbad 0"), Host::Native, &mut out),
        Err(ScriptError::Compile(_))
    ));
    assert!(out.is_empty());
    assert!(matches!(
        run(src, Host::Unsupported, &mut out),
        Err(ScriptError::Both(RunError::Abort(msg), _)) if msg.contains("std::io::console::out")
    ));
    let mut full: &mut [u8] = &mut [];
    assert!(matches!(
        lib.run_at(src.into(), None, &mut full, 100, Host::Native, &[]),
        Err(ScriptError::Both(RunError::Io(e), _)) if e.kind() == std::io::ErrorKind::WriteZero
    ));
    assert!(out.is_empty());
    assert!(matches!(
        run(src, Host::Native, &mut out),
        Err(ScriptError::AfterRun(_))
    ));
    assert_eq!(out, b"41\n");
}

#[test]
fn repeated_records_evaluate_hidden_fields_and_keep_the_current_spread() {
    let (roots, output) = run("my make r n = {..r, value: {say n; n}, copy:n}
my a = make {value:30,} 1
my b = make {} 2
my c = make {value:40,} 3
(a.value, b.value, c.value, a.copy, b.copy, c.copy)");
    assert_eq!(roots, ["(30, 2, 40, 1, 2, 3)"]);
    assert_eq!(output, "1\n2\n3\n");
}

#[test]
fn check_only_preserves_public_types_and_warning_ranges() {
    let lib = Prelude::standard().unwrap();
    let source = "struct user_id {raw:int}
cast(x:user_id): int = x.raw
my c = false
my x = if c: 1 else: user_id {raw:7}
my n:int = x
my y = x
pub echo a = a
n.say
";
    let (image, report) = lib.inspect_at(source.into(), None).unwrap();
    assert!(!report.is_empty());
    assert_eq!(image.warnings().len(), 1);
    for show in [false, true] {
        let (warnings, types) = lib.check_at(source.into(), None, show).unwrap();
        assert_eq!(warnings, image.warnings());
        if show {
            assert_eq!(types, report);
        } else {
            assert!(types.is_empty());
        }
    }
}

#[test]
fn check_only_preserves_diagnostics_through_final_scalar_inference() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "my f x = g x\nmy g x = x + base\nsay: f 0\nmy base = 40+2",
        "say 41\nmy invalid x = no_such_function x\n42",
        "my xs:list {x?:any}=[{}, {x:1,}]\ncase xs[1]: {x=0}->x+1",
    ] {
        let expected = compile(source).err().expect(source);
        for show in [false, true] {
            let diagnostic = lib.check_at(source.into(), None, show).unwrap_err();
            assert_eq!(diagnostic, expected, "{source}");
        }
    }
}

#[test]
fn check_only_validates_the_linked_image_for_deferred_text() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            let source = r#"use std::mark::format::*
use std::mark::typeset::*
my prefix = args::get()[0]
my id = builtin::defer_text (\() -> prefix + (layout::here()).show)
say id.show"#;
            let lib = Prelude::standard().unwrap();
            let (image, report) = lib.inspect_at(source.into(), None).unwrap();
            let (warnings, types) = lib.check_at(source.into(), None, true).unwrap();
            assert_eq!(warnings, image.warnings());
            assert_eq!(types, report);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn run_demands_a_method_by_owner_and_name_and_checks_its_peers_afterward() {
    use yu_core::effect::nominal::syntax::script::{Host, ScriptError};
    let lib = Prelude::standard().unwrap();
    let defs = "struct left { v: int } with:
    our x.pick = x.v+1
    our x.next = x.pick+1
struct right { v: int } with:
    our x.pick = 1 2";
    for (expr, late) in [
        ("say: (left {v:40}).pick", true),
        ("say: (left {v:39}).next", true),
        ("say: (left {v:19}).pick + (left {v:19}).next", true),
        ("say: (left {v:19}).pick + (left {v:20}).pick", true),
        ("my f (x:left) = x.next\nsay: f (left {v:39})", true),
        ("say 41\nsay: (right {v:0}).pick", false),
        (
            "say 41\nmy f (x:right) = x.pick\nsay: f (right {v:0})",
            false,
        ),
    ] {
        let text = format!("{defs}\n{expr}");
        let err = lib
            .check_at(text.clone().into(), None, false)
            .err()
            .unwrap();
        assert_eq!(&text[err.range.clone()], "1 2");
        let mut out = Vec::new();
        let result = lib.run_at(text.clone().into(), None, &mut out, 100, Host::Native, &[]);
        let actual = match result {
            Err(ScriptError::AfterRun(e)) if late => e,
            Err(ScriptError::Compile(e)) if !late => e,
            other => panic!("{text}: {other:?}"),
        };
        assert_eq!(out, if late { b"41\n".as_slice() } else { b"" }, "{text}");
        assert_eq!(actual.range, err.range, "{text}");
        assert_eq!(actual.cause, err.cause, "{text}");
        let result = run_cli(&text);
        assert_eq!(result.stdout, out, "{text}");
        assert!(!result.status.success());
    }
}

#[test]
fn run_demands_a_method_from_a_universal_impl() {
    let defs = "pub role Test 's:
    pub s.good = s+1
    pub s.broken = 1 2
impl Test 's";
    for (expr, expected) in [
        ("say: (40).good", "41\n"),
        ("my f (x:int) = x.good\nsay: f 40", "41\n"),
        ("say 41\nsay: (40).broken", ""),
        ("say 41\nmy f (x:int) = x.broken\nsay: f 40", ""),
    ] {
        let text = format!("{defs}\n{expr}");
        let out = run_cli(&text);
        assert!(!out.status.success(), "{expr}");
        assert_eq!(out.stdout, expected.as_bytes(), "{expr}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("InconsistentTypes"),
            "{expr}"
        );
    }
}

#[test]
fn a_separate_impl_can_read_a_universal_method_before_execution() {
    let source = "pub role Test 's:
    pub s.good = s+1
impl Test 's
role R 'r:
    our r.go: int
impl R int:
    our r.go = r.good
say 41";
    let out = run_cli(source);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"41\nrun roots [()]\n");
}

#[test]
fn a_wave_can_select_a_universal_method_and_its_dependency_in_either_order() {
    for (expr, expected) in [
        ("say: ((40).good,(40).next)", "(41, 42)\nrun roots [()]\n"),
        ("say: ((40).next,(40).good)", "(42, 41)\nrun roots [()]\n"),
    ] {
        let text = format!(
            "pub role Test 's:
    pub s.next = s.good+1
    pub s.good = s+1
impl Test 's
{expr}"
        );
        let out = run_cli(&text);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.stdout, expected.as_bytes());
    }
}

#[test]
fn a_struct_method_keeps_its_provider_but_unused_functions_can_wait() {
    for (expr, expected) in [
        ("my unused x = 1 2\nsay: (left {v:40}).pick", "41\n"),
        (
            "say: (left {v:40}).pick\nmy unused (x:left) = x.broken",
            "41\n",
        ),
        (
            "say 41\nmy unused (x:left) = x.broken\nsay: unused (left {v:0})",
            "",
        ),
    ] {
        let text = format!(
            "struct left {{v:int}} with:
    our x.pick = add x.v
    our x.broken = 1 2
my add n = n+1
{expr}"
        );
        let out = run_cli(&text);
        assert!(!out.status.success(), "{expr}");
        assert_eq!(
            out.stdout,
            expected.as_bytes(),
            "{expr}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("InconsistentTypes"),
            "{expr}"
        );
    }
}

#[test]
fn an_expression_selected_method_cannot_hide_a_deferred_function() {
    let source = "struct box {v:int} with:
    our x.pick = x.v+1
    our x.other = x.v+2
say: (box {v:40}).pick
my bad x = 1 2";
    let out = run_cli(source);
    assert_eq!(out.stdout, b"41\n");
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("InconsistentTypes"));
}

#[test]
fn a_layout_query_does_not_consume_the_shared_providers_of_the_outer_run() {
    let source = "my helper x = x+1
my $p:list any=[..(1..3),(4,5),true]
for i in 0..2: &p[i] = $p[i+1]
say: helper 40
my bad x = helper (1 2)";
    let out = run_cli(source);
    assert_eq!(out.stdout, b"41\n");
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("InconsistentTypes"), "{stderr}");
}
