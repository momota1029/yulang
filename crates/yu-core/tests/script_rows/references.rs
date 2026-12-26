use super::*;

#[test]
fn explicit_handler_applies_the_supplied_function_to_a_fresh_reference() {
    let src = r#"pub read &r = $r + 1
pub incremented() = &a::run 0 (\&a ->
    &a = $a + 1
    $a)
pub two x = &left::run x (\&b -> &right::run $b (\&r -> {&b = "left"; $r}))
incremented()
&a::run 7 read
&count::run(7, read)
&unit::run() (\&r -> $r)
&count::run 7: \&other -> {$other + 1}
two "right"
{my $a = 12; &a::run 7 (\&r -> $a + $r)}"#;
    assert_eq!(
        compile(src).run(&mut Vec::new(), 100).unwrap(),
        ["1", "8", "8", "()", "8", "\"right\"", "19"]
    );
}

#[test]
fn explicit_handler_evaluates_each_argument_once_and_keeps_outer_operations() {
    let src = r#"act ask:
    our get: () -> int
my initial() = {say "init"; 8}
my choose() = {say "choose"; \&r -> {say "body"; &r += 1; $r}}
pub inner() = &a::run 7 (\&r -> $r + ask::get())
say: &a::run (initial()) (choose())
say: catch inner(): ask::get(), k -> k 2
say: 1 + &長い名前 ::run(2, \&a -> $a) + &b::run 3 (\&b -> $b)
say: &a::run 7:
    \&item -> $item"#;
    check(src, &[("inner", "() -> [ask] int")]);
    let mut out = Vec::new();
    compile(src).run(&mut out, 100).unwrap();
    assert_eq!(out, b"init\nchoose\nbody\n9\n9\n6\n7\n");
}

#[test]
fn explicit_handler_keeps_the_label_and_only_masks_the_local_row() {
    check(
        r"pub leak() = &here::run 7 (\&r -> &r)
pub later() = &n::run 7 (\&r -> \x -> $r)
pub value() = &a::run 7 (\&r -> $r)",
        &[
            ("leak", "() -> ref '[&here] int"),
            ("later", "() -> any -> [&n] int"),
            ("value", "() -> int"),
        ],
    );
    for src in [
        r"my &outside = &a::run 4 (\&r -> &r)
say $outside",
        r"my read = &a::run 4 (\&r -> \() -> $r)
say: &a::run 8 (\&a -> read())",
    ] {
        let lib = Prelude::standard().unwrap();
        let err = lib.compile_script(src.into()).err().expect(src);
        assert_eq!(err.cause, Cause::UnhandledReference, "{src}");
    }
    // Preserve the original lambda's diagnostic including the ordinary
    // leading trivia owned by its IdentifierExpression.
    let lib = Prelude::standard().unwrap();
    let direct = r"my f = \&r -> $missing";
    let expected = lib.inspect_script(direct.into()).err().expect(direct);
    assert_eq!(expected.cause, Cause::Unknown("$missing".into()));
    for src in [
        r"my n = &長い名前::run 1 (\&r -> $missing)",
        r"my n = &長い名前::run(1, \&r -> $missing)",
    ] {
        let error = lib.inspect_script(src.into()).err().expect(src);
        assert_eq!(error.cause, expected.cause);
        assert_eq!(&src[error.range], &direct[expected.range.clone()]);
    }
}

#[test]
fn reads_expose_the_reference_row_and_local_aliases_discharge_it() {
    let src = "pub read &r = $r
pub alias x = {my $a=x; my &r = &a; read &r}
pub update () = {my $xs=[1,2]; &xs[1]=3; $xs}
alias 1
update()";
    check(
        src,
        &[
            ("read", "ref 'e 'a -> ['e] 'a"),
            ("alias", "'a -> 'a"),
            ("update", "() -> list int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 100).unwrap(),
        ["1", "[1, 3]"]
    );
}

#[test]
fn a_same_named_cell_cannot_discharge_an_escaped_reference() {
    check(
        "pub leak () = {my $x=0; &x}
pub caller () = {my $x=1; my &y = leak(); $y}
pub later () = {my $x=0; \\_ -> $x}",
        &[
            ("leak", "() -> ref '[&x] int"),
            ("caller", "() -> [&x] int"),
            ("later", "() -> any -> [&x] int"),
        ],
    );
}

#[test]
fn unused_code_checks_both_directions_of_the_reference_contents() {
    for source in [
        "pub useit &r = if $r: 1 else: 0\npub bad () = {my $x=1; useit &x}",
        "pub bad () = {my $x: int = 0; &x = true; $x}",
        "pub set &r = &r = true\npub bad () = {my $x: int = 0; set &x; $x}",
    ] {
        let prelude = Prelude::standard().unwrap();
        let d = prelude.inspect_script(source.into()).err().expect(source);
        assert_eq!(d.cause, Cause::InconsistentTypes, "{source}");
        assert_eq!(
            prelude
                .compile_script(source.into())
                .err()
                .expect(source)
                .cause,
            d.cause
        );
    }
}

#[test]
fn root_observation_does_not_apply_reference_methods() {
    let src = "my $n = 0\n&n.get\n&n.run\n$n.add 1";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 100).unwrap(),
        ["<closure>", "<closure>", "1"]
    );
}

#[test]
fn saved_get_reads_the_live_cell_only_on_unit_application() {
    let src = r"pub save (r: ref 'e int) = r.get
my $n = 1
my read = &n.get
my from_arg = save &n
&n = 2
read()
&n += 5
(read(), from_arg(), &n.get(), &n.get (), (&n.get)(), &n.get(()))";
    check(src, &[("save", "ref 'e int -> () -> ['e] int")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 100).unwrap(),
        ["()", "2", "()", "(7, 7, 7, 7, 7, 7)"]
    );
    let lib = Prelude::standard().unwrap();
    for (src, expected) in [
        (
            "my $n = 1\nmy read = &n.get\nread 1",
            Cause::InconsistentTypes,
        ),
        (
            "my read = {my $n = 3; &n.get}\nread()",
            Cause::UnhandledReference,
        ),
    ] {
        assert_eq!(
            lib.compile_script(src.into()).err().expect(src).cause,
            expected,
            "{src}"
        );
    }
}

#[test]
fn saved_get_preserves_the_custom_run_and_its_latent_row() {
    let src = r#"pub act ask:
    pub get: () -> int
pub make () = ref {run: \f -> {say "read"; f (ask::get()); f 0; ()}}
pub reader () = (make()).get
pub go () = (reader())()
my choose() = {say "receiver"; make()}
my read = (choose()).get
say "saved"
say: catch read(): ask::get(), k -> k 42
say: catch read(): ask::get(), k -> k 43"#;
    let mut out = Vec::new();
    compile(src).run(&mut out, 100).unwrap();
    assert_eq!(out, b"receiver\nsaved\nread\n42\nread\n43\n");
    check(
        r"pub act ask:
    pub get: () -> int
pub reader () = (ref {run: \f -> {f (ask::get()); ()}}).get
pub go () = (reader())()
pub later () = {my $n = 1; &n.get}",
        &[
            ("reader", "() -> () -> [ask] int"),
            ("go", "() -> [ask] int"),
            ("later", "() -> () -> [&n] int"),
        ],
    );
}

#[test]
fn run_field_keeps_the_constructor_pure_and_the_read_effectful() {
    check(
        r"pub act ask:
    pub get: () -> int
pub make () = ref {run: \f -> { f (ask::get()); () }}
pub read () = (make()).get()",
        &[
            ("make", "() -> ref '[ask] int"),
            ("read", "() -> [ask] int"),
        ],
    );
    let src = r"pub both () = ref {run: \f -> {f true; f 7; ()}}
pub first () = (both()).get()
first()";
    check(
        src,
        &[
            ("both", "() -> ref '[] (int | bool)"),
            ("first", "() -> int | bool"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 100).unwrap(), ["true"]);
}

#[test]
fn reading_escapes_before_storing_and_a_missed_callback_aborts() {
    let src = r"pub go () = {
        my $a = 0
        my &r = ref {run: \f -> {&a = f $a; &a = $a + 1}}
        &r = 41
        my observed = $r
        (observed,$a)
    }
go()";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 100).unwrap(),
        ["(42, 42)"]
    );
    let ignored = compile(
        r"my r = ref {run: \_ -> ()}
r.get()",
    );
    assert!(
        matches!(ignored.run(&mut Vec::new(),100), Err(yu_core::effect::nominal::syntax::script::RunError::Abort(msg)) if &*msg=="ref.get: run returned without calling the callback")
    );
}

#[test]
fn run_field_and_update_share_the_contents_and_open_a_fresh_callback_row() {
    let src = r"pub act ask:
    pub get: () -> int
pub step &r f = (&r).update f
pub go () = {
    my $x = 1
    my &r = ref {run: \f -> &x = f $x}
    my change = (&x).run
    change (\_ -> 5)
    my first = $r
    step &r (\_ -> ask::get())
    (first,$x)
}
catch go(): ask::get(), k -> k 9";
    check(
        src,
        &[
            (
                "step",
                "ref 'e ('a | 'b) -> (('a | 'b) -> ['e1] 'b) -> ['e, 'e1] ()",
            ),
            ("go", "() -> [ask] (int, int)"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 100).unwrap(), ["(5, 9)"]);
    for method in ["run", "update"] {
        let src = format!(r"pub bad () = {{my $x:int=1; (&x).{method} (\_ -> true); $x}}");
        let err = Prelude::standard()
            .unwrap()
            .inspect_script(src.into())
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes);
    }
}

#[test]
fn a_record_read_is_immutable_across_a_whole_cell_write() {
    let src = "our change () =
    my $p = { x: 1, y: 2 }
    my old = $p
    &p = {y: $p.x, x: $p.y}
    (old, $p)
change()";
    check(
        src,
        &[("change", "() -> ({x: int, y: int}, {x: int, y: int})")],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        ["({x: 1, y: 2}, {x: 2, y: 1})"]
    );
}

#[test]
fn record_updates_replace_only_required_fields_after_the_rhs() {
    let src = "my $p = {x:1,}\n&p.x = 5\n$p.x";
    assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), ["()", "5"]);
    let src = "our change () =
    my $p = {a:{x:1,}, y:2}
    my old = $p
    my &r = &p
    &r.a.x = {&p.y = $p.y + 1; 5}
    (old,$p)
change()";
    check(
        src,
        &[(
            "change",
            "() -> ({a: {x: int}, y: int}, {a: {x: int}, y: int})",
        )],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 100).unwrap(),
        ["({a: {x: 1}, y: 2}, {a: {x: 5}, y: 3})"]
    );
    for src in [
        "our bad () = {my $p = {z:1,}; &p.x=5; $p}",
        "our bad () = {my $p: {x:int} = {x:1,}; &p.x=true; $p}",
        "our set &r = &r.x=5\nour bad () = {my $p={z:1,y:2}; set &p; $p}",
    ] {
        let err = Prelude::standard()
            .unwrap()
            .inspect_script(src.into())
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes);
    }
}

#[test]
fn annotated_structural_field_writes_keep_the_declared_scalar_layout() {
    let src = r#"type measure = float
type reading = {x:measure,y:int}
pub revise(p:{a:reading}) = {
    my $r = p
    my &alias = &r
    my before = $r
    &alias.a.x = {say "rhs"; &r.a.y = 5; 2}
    (before.a.x,before.a.y,$r.a.x,$r.a.y)
}
revise({a:{x:1.5,y:0},})"#;
    let script = compile(src);
    let mut stdout = Vec::new();
    assert_eq!(script.run(&mut stdout, 128).unwrap(), ["(1.5, 0, 2.0, 5)"]);
    assert_eq!(stdout, b"rhs\n");

    let src = "my $r:{x:rat,y:int}={x:1/2,y:0}\n&r.x=2\n($r.x,$r.y)";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        ["()", "(2/1, 0)"]
    );
}

#[test]
fn top_level_structural_writes_reuse_the_selected_cells_written_layout() {
    let src = r#"type reading={x:float,y:int}
my $p:{a:reading}={a:{x:1.5,y:1},}
my $q:{a:reading}={a:{x:3.5,y:2},}
my $choose=true
my &r = if $choose: &p else: &q
&r.a.x={say "rhs"; &p.a.y=5; 2}
($p.a.x,$p.a.y,$q.a.x,$q.a.y)"#;
    let mut stdout = Vec::new();
    assert_eq!(
        compile(src).run(&mut stdout, 128).unwrap(),
        ["()", "(2.0, 5, 3.5, 2)"]
    );
    assert_eq!(stdout, b"rhs\n");
    let alternate = src.replace("$choose=true", "$choose=false");
    let mut stdout = Vec::new();
    assert_eq!(
        compile(&alternate).run(&mut stdout, 128).unwrap(),
        ["()", "(1.5, 5, 2.0, 2)"]
    );
    assert_eq!(stdout, b"rhs\n");

    let wrong = src.replace("; 2}", "; false}");
    let err = Prelude::standard()
        .unwrap()
        .compile_script(wrong.into())
        .err()
        .expect("the declared float does not accept bool");
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn incompatible_writes_to_annotated_structural_fields_fail_while_dormant() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "pub bad(p:{x:float,y:int})={my $r=p; &r.x=false; $r.x}\n42",
        "pub bad(p:{a:{x:float,y:int}})={my $r=p; &r.a.x=\"wrong\"; $r.a.x}\n42",
        "cast(x:bool): float = 7.0\npub bad(p:{x:float,y:int})={my $r=p; &r.x=false; $r.x}\n42",
    ] {
        let err = lib.inspect_script(src.into()).err().expect(src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn structural_field_writes_still_require_every_part_of_the_path() {
    let lib = Prelude::standard().unwrap();
    for ty in ["{a?:{x:float,y:int}}", "{a:{x?:float,y:int}}"] {
        for tail in ["42", "bad({a:{x:1.5,y:0},})", "bad({})"] {
            let src = format!("pub bad(p:{ty})={{my $r=p; &r.a.x=2.0; $r}}\n{tail}");
            let err = lib.inspect_script(src.clone().into()).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
    let missing = "my $r:{x:float,y:int}={x:1.5,y:0}\n&r.z=2.0\n$r";
    let err = lib.inspect_script(missing.into()).err().expect(missing);
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn struct_writes_preserve_the_owner_and_check_the_declared_slot() {
    let src = "struct pt {x:int, y:int}
my $p = pt {x:1, y:2}
&p.x = 5
($p.x, $p.y)";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        ["()", "(5, 2)"]
    );
    let src = "struct pt {x:float,y:int}
our change () =
    my $p = pt {x:1, y:2}
    my before = $p
    &p.x = {&p.y = 3; 5}
    (before,$p)
change()";
    check(src, &[("change", "() -> (pt, pt)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 100).unwrap(),
        ["(pt { x: 1.0, y: 2 }, pt { x: 5.0, y: 3 })"]
    );
    let nested = "struct pt 'a {x:'a,y:int}
our update () =
    my $p = {a:pt {x:1, y:2},}
    &p.a.x = 5
    $p.a
update()";
    check(nested, &[("update", "() -> pt int")]);
    assert_eq!(
        compile(nested).run(&mut Vec::new(), 100).unwrap(),
        ["pt { x: 5, y: 2 }"]
    );
}

#[test]
fn a_concrete_generic_field_write_uses_the_written_parameter_slot() {
    let src = "struct row 'a 'b {target:'b, untouched:'a, shared:'b}
pub revise (p:row int float) = {
    my $r = p
    my &alias = &r
    my before = $r
    &alias.target = {say \"rhs\"; &r.untouched = 10; 2}
    (before.target, before.untouched, $r.target, $r.untouched, $r.shared)
}
revise (row {target:1.5, untouched:9, shared:4.5})";
    let lib = Prelude::standard().unwrap();
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types,
        [(
            "revise".into(),
            Some("row(int, float) -> [out] (float, int, float, int, float)".into())
        )]
    );
    let mut stdout = Vec::new();
    assert_eq!(
        script.run(&mut stdout, 128).unwrap(),
        ["(1.5, 9, 2.0, 10, 4.5)"]
    );
    assert_eq!(stdout, b"rhs\n");
}

#[test]
fn a_dormant_generic_field_write_reports_the_concrete_annotation() {
    let lib = Prelude::standard().unwrap();
    let source = "struct pt 'a {x:'a,y:int}
pub dormant(p:pt int) = {my $r=p; &r.x = false; $r}";
    let err = lib.inspect_script(source.into()).err().unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
    let origins = err.origins.unwrap();
    assert_eq!(origins.expected.ty, "int");
    assert_eq!(origins.actual.ty, "bool");
    assert_eq!(
        origins.expected.range.start,
        source.find("pt int").unwrap() + 3
    );
    assert_eq!(&source[origins.expected.range], "int");
    assert_eq!(&source[origins.actual.range], "false");
    assert_eq!(
        origins.expected.kind,
        yu_core::effect::nominal::syntax::OriginKind::TypeAnnotation
    );
    let missing = source.replace("&r.x = false", "&r.missing = 2");
    assert_eq!(
        lib.inspect_script(missing.into()).err().unwrap().cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn a_dormant_structural_field_write_reports_the_written_leaf() {
    let lib = Prelude::standard().unwrap();
    let src = "pub bad(p:{a:{x:float,y:int}})={my $r=p; &r.a.x=false; $r.a.x}\n42";
    let err = lib.inspect_script(src.into()).err().expect(src);
    assert_eq!(err.cause, Cause::InconsistentTypes);
    let origins = err
        .origins
        .expect("the written field and the supplied operand");
    assert_eq!(origins.expected.ty, "float");
    assert_eq!(origins.expected.range.start, src.find("float").unwrap());
    assert_eq!(&src[origins.expected.range], "float");
    assert_eq!(origins.actual.ty, "bool");
    assert_eq!(origins.actual.range.start, src.find("false").unwrap());
    assert_eq!(&src[origins.actual.range], "false");
    assert_eq!(
        origins.expected.kind,
        yu_core::effect::nominal::syntax::OriginKind::TypeAnnotation
    );
}

#[test]
fn concrete_generic_field_writes_do_not_open_an_implicit_cast_boundary() {
    let lib = Prelude::standard().unwrap();
    for (declaration, nominal) in [
        ("struct pt {x:float,y:int}", "pt"),
        ("struct pt 'a {x:'a,y:int}", "pt float"),
    ] {
        for operand in ["false", "same false"] {
            let src = format!(
                "cast(x:bool): float = 7.0
{declaration}
my same x = x
pub dormant(p:{nominal}) = {{my $r=p; &r.x = {operand}; $r}}"
            );
            let err = lib
                .inspect_script(src.clone().into())
                .err()
                .unwrap_or_else(|| panic!("{src}"));
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn unused_writes_cannot_add_fields_change_fixed_types_or_open_private_data() {
    for src in [
        "struct pt {x:int,y:int}\nour bad () = {my $p = pt {x:1,y:2}; &p.z = 5; $p}",
        "struct pt {x:int,y:int}\nour bad () = {my $p = pt {x:1,y:2}; &p.x = true; $p}",
        "our bad (b: std::text::bytes::bytes) = {my $p = b; &p.data = [1]}",
    ] {
        let err = Prelude::standard()
            .unwrap()
            .inspect_script(src.into())
            .err()
            .unwrap_or_else(|| panic!("{src}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn a_function_cell_keeps_the_initializer_type_and_latent_effects() {
    let src = r#"my loud() = {say "loud"; 1}
my silent() = 2
pub from_name() = {my $r = silent; $r()}
pub from_lambda() = {my $r = \() -> true; $r()}
pub select(c:bool) =
    my $r = loud
    if c: &r = silent
    $r()
pub deferred(): [] int = {my $r = loud; 7}
(from_name(), from_lambda(), select true, select false, deferred())"#;
    check(
        src,
        &[
            ("from_name", "() -> int"),
            ("from_lambda", "() -> bool"),
            ("select", "bool -> [out] int"),
            ("deferred", "() -> int"),
        ],
    );
    let mut out = Vec::new();
    assert_eq!(
        compile(src).run(&mut out, 128).unwrap(),
        ["(2, true, 2, 1, 7)"]
    );
    assert_eq!(out, b"loud\n");
}

#[test]
fn callback_cell_reads_cannot_hide_wrong_values_or_effects() {
    for src in [
        "my zero() = 0\npub bad(): bool = {my $r = zero; $r()}",
        "act ask:\n    our get: () -> int\nmy read() = ask::get()\npub bad(): [] int = {my $r = read; $r()}",
    ] {
        let lib = Prelude::standard().unwrap();
        let err = lib
            .inspect_script(src.into())
            .err()
            .unwrap_or_else(|| panic!("{src}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn a_selected_reference_still_reads_the_initialized_function() {
    let src = r#"my zero() = 0
my seven() = 7
pub select(c:bool) =
    my $r = zero
    my $s = seven
    my &picked = if c: &r else: &s
    $picked()
(select true, select false)"#;
    check(src, &[("select", "bool -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["(0, 7)"]);
}

#[test]
fn a_function_cell_does_not_quantify_its_contents_on_each_read() {
    for second_name in ["r", "alias"] {
        let src = format!(
            "my identity x = x
pub shared() =
    my $r = identity
    my &alias = &r
    my n: int = $r 41
    my b: bool = ${second_name} true
    (n,b)"
        );
        let lib = Prelude::standard().unwrap();
        let err = lib
            .inspect_script(src.clone().into())
            .err()
            .unwrap_or_else(|| panic!("{src}"));
        assert!(
            matches!(
                err.cause,
                Cause::InconsistentTypes
                    | Cause::Branch(yu_core::recursive::branch::Error::Inconsistent)
            ),
            "{src}: {err:?}"
        );
        assert!(lib.compile_script(src.into()).is_err());
    }

    let src = "my identity x = x
pub together() =
    my $r = identity
    my &alias = &r
    $r 40 + $alias 2
pub independent() =
    my $r = identity
    my $s = identity
    my &alias = &s
    my n: int = $r 41
    my b: bool = $alias true
    (n,b)
(together(), independent())";
    check(
        src,
        &[
            ("together", "() -> int"),
            ("independent", "() -> (int, bool)"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(42, (41, true))"]
    );
}

#[test]
fn a_cell_opens_its_function_once_without_changing_ordinary_value_aliases() {
    let src = r#"act ask:
    our get: () -> int
my response() = ask::get()
my identity x = x
pub read() = {my $r = response; $r()}
pub bare() = {my $r = ask::get; $r()}
pub reuses_value() = {my local = identity; (local 1, local false)}
catch read(): ask::get(), k -> k 42
catch bare(): ask::get(), k -> k 43
reuses_value()"#;
    check(
        src,
        &[
            ("read", "() -> [ask] int"),
            ("bare", "() -> [ask] int"),
            ("reuses_value", "() -> (int, bool)"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["42", "43", "(1, false)"]
    );
    let computed = r#"my build() = {say "make"; \() -> 5}
pub reads() = {my $r = build(); ($r(), $r())}
reads()"#;
    check(computed, &[("reads", "() -> [out] (int, int)")]);
    let mut out = Vec::new();
    assert_eq!(compile(computed).run(&mut out, 128).unwrap(), ["(5, 5)"]);
    assert_eq!(out, b"make\n");
}

#[test]
fn compound_assignment_keeps_the_expanded_constraints() {
    let lib = Prelude::standard().unwrap();
    for (decl, lhs, op, rhs) in [
        ("my $x = 2", "x", "+", "true"),
        ("my $xs = [1]", "xs[0]", "*", "false"),
        ("my $r = {v:1,}", "r.v", "-", "true"),
    ] {
        // An unannotated dormant body retains an open role constraint.
        // Both spellings must expose it and reject the actual call.
        let short = format!("pub bad () = {{{decl}; &{lhs} {op}= {rhs}}}");
        let long = format!("pub bad () = {{{decl}; &{lhs} = ${lhs} {op} {rhs}}}");
        let scheme = |s: &str| compile(s).schemes()[0].1.to_string();
        assert_eq!(scheme(&short), scheme(&long));
        for src in [short, long] {
            let call = format!("{src}\nbad()");
            let error = lib.compile_script(call.into()).err().expect(&src);
            assert_eq!(error.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn compound_assignment_checks_dormant_annotations_and_rejects_argument_labels() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "pub bad () = {my $x:int = 2; &x += true}",
        "pub bad () = {my $xs:list int = [1]; &xs[0] *= false}",
        "pub bad () = {my $r:{v:int} = {v:1,}; &r.v -= true}",
    ] {
        let err = lib.compile_script(source.into()).err().expect(source);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{source}");
    }
    assert!(
        lib.compile_script("my pick {x} = x\npick(x+=2)".into())
            .is_err()
    );
}
