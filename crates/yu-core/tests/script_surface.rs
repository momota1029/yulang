#![cfg(feature = "syntax")]
//! §3.9 and §3c. Sugar uses ordinary application and control boundaries.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> (Vec<String>, String) {
    let code = compile(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let mut out = Vec::new();
    let roots = code.run(&mut out, 100).unwrap();
    (roots, String::from_utf8(out).unwrap())
}

#[test]
fn literal_symbol_case_checks_dead_arms_without_running_them() {
    let src = r#"our result() = case (:ready):
    :waiting -> {say 99; 2}
    :ready -> 7
    _ -> {say 98; 5}
result()"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types, [("result".into(), Some("() -> [out] int".into()))]);
    let mut out = Vec::new();
    assert_eq!(code.run(&mut out, 100).unwrap(), ["7"]);
    assert!(out.is_empty());

    let invalid = src.replace("{say 98; 5}", "{my v: int = true; v}");
    assert_eq!(
        compile(&invalid).err().unwrap().cause,
        Cause::InconsistentTypes
    );

    let guard_only = src
        .replace(":waiting -> {say 99; 2}", ":waiting if {say 99; true} -> 2")
        .replace("{say 98; 5}", "5");
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(guard_only.into())
        .unwrap();
    assert_eq!(types, [("result".into(), Some("() -> [out] int".into()))]);
    let mut out = Vec::new();
    assert_eq!(code.run(&mut out, 100).unwrap(), ["7"]);
    assert!(out.is_empty());
    assert_eq!(
        run(&src.replace(":ready -> 7", ":ready -> {say 7; 7}")),
        (vec!["7".into()], "7\n".into())
    );
}

#[test]
fn pipe_passes_the_left_computation_to_the_last_argument() {
    assert_eq!(run("my inc x = x+1\n41 | inc").0, ["42"]);
    assert_eq!(run("my add x y = x+y\n1+1 | add 20 | add 20").0, ["42"]);
    assert_eq!(run("my f {a=0} x = a+x\n2 | f(a=40)").0, ["42"]);
    assert_eq!(run("my f x = if x: 1 else: 0\ntrue and false | f").0, ["0"]);
    assert_eq!(run("(return 42) | sub").0, ["42"]);
    assert_eq!(
        run("my f x y = x+y\n({say 2; 2}) | f ({say 1; 40})").1,
        "1\n2\n"
    );
}

#[test]
fn a_do_callback_owns_the_remaining_statements() {
    assert_eq!(run("my give k = k 41\n{my x = give do; x+1}").0, ["42"]);
    assert_eq!(
        run("my give k = k 20\nmy double x = x+x\n{my x = double(give do); x+1}").0,
        ["42"]
    );
    assert_eq!(
        run("my give k = k 3\n{my x = give do; my y = give(do); x+y}").0,
        ["6"]
    );
    assert_eq!(
        run("my give k = k (1,2)\n{my (x,y) = give do; x+y}").0,
        ["3"]
    );
    let (roots, out) = run("my twice k = (k 1)+(k 2)\n{my x = twice do; say x; x+10}");
    assert_eq!(roots, ["23"]);
    assert_eq!(out, "1\n2\n");
    let (roots, out) = run("my skip k = 42\n{my x = skip do; say 2; x}");
    assert_eq!(roots, ["42"]);
    assert_eq!(out, "");
}

#[test]
fn a_do_callback_inside_a_list_is_an_argument_of_the_inner_call() {
    let src = r#"my do n = 30
my skip k = 11
my give k = k 7
our ignored() = {my x = [skip do]; say 99; 25}
our forced() = {my x = [give(do)]; say x; x*2}
(ignored(), forced())"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("ignored".into(), Some("() -> list int".into())),
            ("forced".into(), Some("() -> [out] list int".into())),
        ]
    );
    let mut out = Vec::new();
    assert_eq!(code.run(&mut out, 100).unwrap(), ["([11], [14])"]);
    assert_eq!(out.as_slice(), b"7\n");
}

#[test]
fn list_continuation_lookup_respects_argument_positions_and_scopes() {
    let src = r#"my do n = n+20
my skip k = 11
my list k = [11]
{my x = [do]; say 99; 25}
{my x = [do 5]; say x[0]; 25}
{my x = [\u -> skip do]; say 98; 25}
{my x = [{my y = skip do; say y; y}]; say x[0]; 25}
{my x = [..list do]; say x[0]; 25}"#;
    let (roots, out) = run(src);
    assert_eq!(roots, ["25", "25", "25", "25", "25"]);
    assert_eq!(out, "99\n25\n98\n11\n11\n");
}

#[test]
fn range_endpoints_can_be_negative_empty_or_computed_once() {
    for (range, count) in [
        ("0..10", "11"),
        ("0..<10", "10"),
        ("-3..<0", "3"),
        ("0..<0", "0"),
        ("1..<0", "0"),
    ] {
        let src = format!("my $n=0\nfor i in {range}: &n = $n+1\n$n");
        assert_eq!(run(&src).0, ["()", count]);
    }
    let src = "my $limit = 3\nmy $n = 0\nfor i in 0..<$limit: {&n = $n+1; &limit=0}\n$n";
    assert_eq!(run(src).0, ["()", "3"]);
    let image = |n| {
        compile(&format!("for i in 0..<{n}: say i"))
            .unwrap()
            .control_words()
    };
    assert_eq!(image(1), image(1_000_000_000));
}

const PICK: &str = "my pick c &a &b = if c: &a else: &b\nmy $x = 1\nmy $y = 2\n";

#[test]
fn aliases_pass_through_functions_and_keep_the_selected_location() {
    assert_eq!(run("my $a = 1\nmy &b = &a\n&b=42\n$a").0, ["()", "42"]);
    assert_eq!(run("{my $a=1; my &b = &a; &b=42; $a}").0, ["42"]);
    assert_eq!(
        run("my $a=[1,2]\nmy &b = &a\n&b[0]=42\n$a").0,
        ["()", "[42, 2]"]
    );
    assert_eq!(
        run("my incr &r = &r = $r+1\nmy read = \\&r -> $r\nmy $a=41\nincr &a\nread &a").0,
        ["()", "42"]
    );
    let src = format!("{PICK}my $c=true\nmy &r = pick $c &x &y\n&c=false\n&r=42\n($x,$y,$r)");
    assert_eq!(run(&src).0, ["()", "()", "(42, 2, 42)"]);
    let src = format!("{PICK}my &r = pick false &x &y\n&r=42\n($x,$y,$r)");
    assert_eq!(run(&src).0, ["()", "(1, 42, 42)"]);
    let src =
        format!("{PICK}for i in 1..3:\n    my &r = pick (i < 3) &x &y\n    &r = $r+1\n($x,$y)");
    assert_eq!(run(&src).0, ["()", "(3, 3)"]);
}

#[test]
fn using_an_alias_requires_a_live_owner_and_compatible_slots() {
    for src in [
        "my &b = {my $a=1; &a}\n$b",
        "my &b = {my $a=1; &a}\n&b=2",
        "my $a=1\nmy f = {my $a=2; \\x -> $a+x}\nf 40",
    ] {
        assert_eq!(compile(src).err().unwrap().cause, Cause::UnhandledReference);
    }
    assert!(compile("my &r = 42\n$r").is_err());
    assert!(compile("my a = 1\nmy &r = &a\n$r").is_err());
    assert!(compile(&format!("{PICK}my &r = pick true &x &y\n&r = false")).is_err());
}

#[test]
fn interpolation_uses_character_positions_and_preserves_the_prefix() {
    let src = r#"my text = "abcdef"
my side = "right"
my quoted = "text"
say "%8.3{text}"
say "%*>8{side}"
say "%#x{255}"
say "%+#08x{255}"
say "%?{quoted}"
my text = "🍓あbc"
say "%🍎^7.2{text}"
say "%-06{42}"
say "%_<5.2{text}"
say "%#X{255}"
say "%x{123456789012345678901234567890}"
say "%0>6x{255}""#;
    assert_eq!(
        run(src).1,
        concat!(
            "     abc\n***right\n0xff\n+0x000ff\n\"text\"\n",
            "🍎🍎🍓あ🍎🍎🍎\n000042\n🍓あ___\n0XFF\n18ee90ff6c373e0ee4e3f0ad2\n0000ff\n"
        )
    );
}

#[test]
fn a_suspended_field_replays_only_its_suffix() {
    let src = r#"act ask:
    our get: () -> int
my both(a:[ask] _) = catch a:
    ask::get(), k -> k 11 + k 12
my word n = {say n; n}
my work() = "%x{word 10}=%#04x{ask::get()}%X{word 13}"
both (work())"#;
    let (results, out) = run(src);
    assert_eq!(results, ["\"a=0x0bDa=0x0cD\""]);
    assert_eq!(out, "10\n13\n13\n");
}

#[test]
fn hex_requires_an_integer_and_valid_markers() {
    for bad in ["false", "1.0", "1/2", "[1]", "if true: 1 else: false"] {
        let src = format!(r#""%x{{{bad}}}""#);
        assert_eq!(
            compile(&src).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
    for bad in ["q", "8x#", ".", "Xx", "##x", "184467440737095516160x"] {
        let src = format!(r#""%{bad}{{2}}""#);
        assert!(compile(&src).is_err(), "{src}");
    }
}

#[test]
fn reference_callbacks_leave_the_return_shape_to_the_caller() {
    let do_case =
        include_str!("../../../tests/yulang/regressions/runtime/do_binding_state_protocol.yu");
    let lambda_case = include_str!(
        "../../../tests/yulang/regressions/runtime/lambda_my_binder_state_protocol.yu"
    );
    assert_eq!(
        run(do_case).0,
        [r#"((20, 2), ((("A!", "BA"), "BA"), "A!"))"#]
    );
    assert_eq!(
        run(lambda_case).0,
        [r#"((20, 2), (("A!", "BA"), "A!", "BA"))"#]
    );
    assert_eq!(
        run("my apply f={my $x=1; f &x}\n{my &x=apply do; &x=42; $x}").0,
        ["42"]
    );
    assert!(compile("my apply f=f 1\n{my &x=apply do; $x}").is_err());
}

#[test]
fn do_in_an_open_function_infers_the_suffix_as_a_callback() {
    let src = r#"act ask:
    our get: () -> int
my apply x k = k x
my ignore x k = x
our nested x =
    my n = apply(x, do)
    my m = apply(n, do)
    m
our drop() =
    my n = ignore(4, do)
    ask::get()
our force() =
    my n = apply(4, do)
    ask::get()
(nested 8, drop())"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("nested".into(), Some("'a -> 'a".into())),
            ("drop".into(), Some("() -> int".into())),
            ("force".into(), Some("() -> [ask] int".into())),
        ]
    );
    assert_eq!(code.run(&mut Vec::new(), 100).unwrap(), ["(8, 4)"]);
    let demand = "my apply x k = k x\nour bad() = {my n = apply(false,do); n+1}";
    assert!(compile(demand).is_ok());
    assert!(compile(&format!("{demand}\nbad()")).is_err());
}

#[test]
fn explicit_buffer_references_commit_only_after_the_callback_returns() {
    let direct = include_str!(
        "../../../tests/yulang/regressions/runtime/file_mock_public_ref_view_commit.yu"
    );
    let wrapped = include_str!(
        "../../../tests/yulang/regressions/runtime/file_mock_text_with_function_commit.yu"
    );
    for src in [direct, wrapped] {
        assert_eq!(run(src).0, [r#"(("start", "start!"), "start!")"#]);
    }
    let branches = include_str!(
        "../../../tests/yulang/regressions/runtime/file_mock_text_with_nondet_branch_buffers.yu"
    );
    assert_eq!(
        run(branches).0,
        [r#"[((" A", "start A"), "start A"), ((" B", "start B"), "start B")]"#]
    );
    let rollback = include_str!(
        "../../../tests/yulang/regressions/runtime/file_mock_text_with_rollback_on_error.yu"
    );
    assert_eq!(
        run(rollback).0,
        [r#"(result::err edit_err::abort, "start")"#]
    );
    let update =
        include_str!("../../../tests/yulang/regressions/runtime/ref_update_local_buffer_public.yu");
    assert_eq!(run(update).0, [r#""start!""#]);
    let edits =
        include_str!("../../../tests/yulang/regressions/runtime/ref_str_mutating_methods_local.yu");
    assert_eq!(run(edits).0, [r#"("done: one", "keep done tail")"#]);
}

#[test]
fn repeated_syntax_rebinds_do_operands_and_interpolation() {
    let (_, output) = run(r#"my give n k = k n
my report n = {
    my x = give n do
    my y = x + 2 * 3
    say "input %{x} gives %{y}"
}
report 5
report 8"#);
    assert_eq!(output, "input 5 gives 11\ninput 8 gives 14\n");
}

#[test]
fn reference_annotation_holes_preserve_the_reference_contents() {
    for ty in ["ref _ _", "std::prelude::ref _ _"] {
        let src = format!(r#"{{my $buffer = ("start",); my r: {ty} = &buffer; r.get()}}"#);
        assert_eq!(run(&src).0, ["(\"start\",)"]);
        let update = |value| {
            format!(r#"{{my $cell = 7; my r: {ty} = &cell; r.update(\v -> {value}); $cell}}"#)
        };
        assert_eq!(run(&update("8")).0, ["8"]);
        assert_eq!(
            compile(&update("true")).err().unwrap().cause,
            Cause::InconsistentTypes
        );
        let src = format!("{{my r: {ty} = 7; r}}");
        assert_eq!(compile(&src).err().unwrap().cause, Cause::InconsistentTypes);
    }

    let src = r#"{my $cell = 7; my r: absent::ref _ _ = &cell; r.get()}"#;
    assert_eq!(
        compile(src).err().unwrap().cause,
        Cause::Unknown("absent".into())
    );
}

#[test]
fn local_tuple_reference_annotations_keep_the_exact_contents() {
    let pair = r#"{my $cell=(7,"s"); my r: ref _ (int,str) = &cell; my alias = r; alias.update(\v -> (v.0+1,"t")); (r.get(),$cell)}"#;
    assert_eq!(run(pair).0, [r#"((8, "t"), (8, "t"))"#]);
    let singleton = r#"{my $cell = ("s",); my r: std::prelude::ref _ (str,) = &cell; r.update(\_ -> ("t",)); r.get()}"#;
    assert_eq!(run(singleton).0, [r#"("t",)"#]);

    for bad in [
        pair.replace(r#"(7,"s")"#, r#"(7,"s",true)"#),
        pair.replace("(int,str)", "(str,int)"),
        pair.replace("v.0+1", "false"),
        pair.replace(r#"(v.0+1,"t")"#, r#"(v.0+1,"t",true)"#),
        singleton.replace(r#"= ("s",)"#, r#"= "s""#),
        r#"{my $c=(7,"s"); my r: ref _ (str,int) = &c; 0}"#.to_owned(),
        r#"{my r: ref _ (int,str)=ref {run: \f -> {my next = f (7,"s"); my name: int = next.1; ()}}; 0}"#.to_owned(),
    ] {
        assert!(
            matches!(
                compile(&bad).err().unwrap().cause,
                Cause::Arity | Cause::InconsistentTypes
            ),
            "{bad}"
        );
    }
}

#[test]
fn local_tuple_reference_representation_matches_its_center() {
    let direct = r#"pub observed() = {my $c=(7.0,"s"); my r: ref _ (float,str) = &c; r.get()}
observed()"#;
    let custom = r#"pub observed() = {my r: ref _ (float,str) = ref {run: \f -> {f (7,"s"); ()}}; r.get()}
observed()"#;
    for source in [direct, custom] {
        assert_eq!(run(source).0, [r#"(7.0, "s")"#]);
    }
    for bad in [
        direct.replace("7.0", "7"),
        custom.replace("r.get()", r#"r.update(\_ -> ("bad","s"))"#),
    ] {
        assert_eq!(
            compile(&bad).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{bad}"
        );
    }
}

#[test]
fn tuple_reference_error_names_the_annotation_and_the_stored_initializer() {
    use yu_core::effect::nominal::syntax::OriginKind;

    for (source, stored) in [
        (
            r#"pub observed() = {my $c=(7,"s"); my r: ref _ (float,str) = &c; r.get()}
observed()"#,
            r#"(7,"s")"#,
        ),
        (
            r#"my pair()=(7,"s")
pub observed() = {my $c=pair(); my r: ref _ (float,str) = &c; r.get()}
observed()"#,
            "pair()",
        ),
        (
            r#"pub observed(flag: bool) = {my $a=(1.0,"a"); my $b=(2,"b"); my r: ref _ (float,str) = if flag: &b else: &a; r.get()}
observed true"#,
            r#"(2,"b")"#,
        ),
    ] {
        let err = compile(source).err().unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes, "{source}");
        let origins = err
            .origins
            .unwrap_or_else(|| panic!("no witnesses: {source}"));
        let expected = &origins.expected;
        let actual = &origins.actual;
        assert_eq!(expected.kind, OriginKind::TypeAnnotation);
        assert_eq!(actual.kind, OriginKind::Expression);
        assert_eq!(&source[expected.range.clone()], "(float,str)");
        assert_eq!(&source[actual.range.clone()], stored);
        assert_eq!(expected.ty, "(float, str)");
        assert_eq!(actual.ty, "(int, str)");
        // The computed initializer is the call, not the function declaration.
        assert_eq!(actual.range.start, source.rfind(stored).unwrap());
    }
}

#[test]
fn returned_annotated_tuple_reference_has_closed_contents() {
    let src = r#"pub make() = {my r: ref _ (float,str) = ref {run: \f -> {f (7,"s"); ()}}; r}
make().get()"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [("make".into(), Some("() -> ref '[] (float, str)".into()))]
    );
    assert_eq!(code.run(&mut Vec::new(), 100).unwrap(), [r#"(7.0, "s")"#]);
    assert_eq!(
        compile(&src.replace("make().get()", r#"make().update(\_ -> (false,"s"))"#))
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}
