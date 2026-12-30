//! The row belongs to the function stored by the constructor.
use super::*;

const NODE: &str = "act ask:
    our get: () -> int
enum node:
    number int
    inject (() -> [ask] node)
our force (n: node) =
    case n:
        node::number x -> node::number x
        node::inject f -> f()
our make () = node::number (ask::get())
our build () = node::inject make
";

#[test]
fn storage_and_selection_do_not_invoke_the_callback() {
    for (body, want) in [
        ("case build(): node::inject f -> 42, _ -> 0", "42"),
        (
            "catch force (build()): ask::get(), k -> k 41",
            "node::number 41",
        ),
    ] {
        let src = format!("{NODE}{body}");
        check(
            &src,
            &[
                ("force", "node -> [ask] node"),
                ("make", "() -> [ask] node"),
                ("build", "() -> node"),
            ],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), [want]);
    }
}

#[test]
fn unused_constructor_checks_latent_row_and_nominal_result() {
    for (body, cause) in [
        ("other::number 1", Cause::InconsistentTypes),
        (
            "node::number (bad::get())",
            Cause::UndeclaredEffect("bad".into()),
        ),
        ("1", Cause::InconsistentTypes),
    ] {
        let src = format!(
            "enum other = number int\nact bad:\n    our get: () -> int\n{}1",
            NODE.replace("node::number (ask::get())", body)
        );
        let issue = Prelude::standard()
            .unwrap()
            .inspect_script(src.clone().into())
            .err()
            .unwrap();
        assert_eq!(issue.cause, cause, "{src}");
        assert_eq!(&src[issue.range], "node::inject make");
    }
}

#[test]
fn parentheses_do_not_hide_the_bounds_of_an_unused_positional_callback() {
    let lib = Prelude::standard().unwrap();
    for (ty, cause) in [
        ("() -> [ask] bool", Cause::InconsistentTypes),
        ("() -> [] int", Cause::UndeclaredEffect("ask".into())),
    ] {
        let src = format!(
            "act ask:\n    our get: () -> int\nenum task = defer int (({ty}))\nmy read()=ask::get()\nmy g()=task::defer 7 read\n7"
        );
        let issue = lib.inspect_script(src.clone().into()).err().unwrap();
        assert_eq!(issue.cause, cause, "{src}");
        assert_eq!(&src[issue.range], "task::defer 7 read");
    }
}

#[test]
fn recursive_walk_keeps_its_dictionary_and_the_row_of_the_injection() {
    check(
        "act mark:
    our note: str -> ()
enum node:
    text str
    inject (() -> [mark] node)
    paragraph (list node)
role Handle 'a:
    our a.handle: (() -> [mark] str) -> str
role Render 'a:
    where 'a: Handle
    our a.render: str -> str
our walk(b: 'b, n: node): [mark] str =
    where 'b: Render
    case n:
        node::text v -> b.render v
        node::inject f -> walk b (f())
        node::paragraph children -> \"p\"
1",
        &[(
            "walk",
            "'a -> node -> [mark] str where 'a: Render, 'a: Handle",
        )],
    );
}

const READER: &str = "struct reader {read: int -> int -> float}
my store read = reader {read:read}
my get m = m.read 0 0
";

#[test]
fn a_generic_consumer_cannot_hide_a_stored_operation() {
    let lib = Prelude::standard().unwrap();
    for update in ["println \"side\"", "&a += 1"] {
        for row in ["int -> int -> float", "int -> [] int -> [] float"] {
            let source = format!(
                "{}my trial () =
    my $a = 0
    my observe k i j =
        {update}
        1.0*(k+i+j)
    my r = store (observe 1)
    get r
trial ()",
                READER.replace("int -> int -> float", row)
            );
            let issue = lib.compile_script(source.clone().into()).err().unwrap();
            assert_eq!(issue.cause, Cause::InconsistentTypes, "{source}");
        }
    }
}

#[test]
fn only_the_remaining_stages_must_be_pure() {
    let source = format!(
        r#"{READER}my observe k = {{println "once"; \i j -> 1.0*(k+i+j)}}
my trial () =
    my r = store (observe 1)
    my s = store: \i j -> {{my $x=1; &x+=1; 1.0*$x}}
    (get r,get s,get r)
trial ()"#
    );
    let mut log = Vec::new();
    let values = compile(&source).run(&mut log, 64).unwrap();
    assert_eq!(values, ["(1.0, 2.0, 1.0)"]);
    assert_eq!(log, b"once\n");
}

#[test]
fn a_named_field_effect_is_permitted_only_at_its_declared_stage() {
    let source = r#"act ask:
    our get: () -> float
struct reader {read:int -> int -> [ask] float}
my store read = reader {read:read}
my fetch m = m.read 0 0
my observe k i j = 1.0*(i+j) + ask::get()
my trial () =
    my r = store (observe 1)
    fetch r
catch trial (): ask::get(), k -> k 4.0"#;
    assert_eq!(compile(source).run(&mut Vec::new(), 64).unwrap(), ["4.0"]);
    let wrong = source.replace("int -> [ask] float", "[ask] int -> float");
    let issue = Prelude::standard()
        .unwrap()
        .compile_script(wrong.into())
        .err()
        .unwrap();
    assert_eq!(issue.cause, Cause::InconsistentTypes);
}

#[test]
fn a_fixed_callback_bound_survives_more_than_one_constructor_wrapper() {
    let src = r"act ask:
    our get: () -> int
act other:
    our get: () -> int
struct Reader {read:int -> int -> [ask] int}
my store f=Reader {read:f}
my wrap f=store f
my fetch (r:Reader)=r.read 1 2
my observe i j=i+j+ask::get()
my trial ()=fetch (wrap observe)
catch trial (): ask::get(), k -> k 4";
    for call in ["fetch (wrap observe)", "(wrap observe).read 1 2"] {
        let program = src.replace("fetch (wrap observe)", call);
        assert_eq!(compile(&program).run(&mut Vec::new(), 128).unwrap(), ["7"]);
    }
    let lib = Prelude::standard().unwrap();
    let unused = src.split("my trial").next().unwrap().to_owned() + "my unused ()=wrap observe\n42";
    for bad in [
        unused.replace("i+j+ask::get()", "i+j+other::get()"),
        unused.replace("int -> [ask] int", "[ask] int -> int"),
        unused.replace("[ask] int", "int"),
    ] {
        let issue = lib.compile_script(bad.as_str().into()).err().unwrap();
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{bad}");
    }
}

#[test]
fn a_curried_callback_contributes_only_when_applied_by_the_reader() {
    let lib = Prelude::standard().unwrap();
    for (function, reads) in [
        ("feed", true),
        ("ignored", false),
        (r"(\f i j -> f (i+j))", true),
        (r"(\f i j -> 1.0*(i+j))", false),
    ] {
        let source = format!(
            r#"{READER}my feed f i j = f (i+j)
my ignored f i j = 1.0*(i+j)
my bad x = {{println "side"; 1.0*x}}
my trial () =
    my r = store ({function} bad)
    get r
trial ()"#
        );
        let result = lib.compile_script(source.clone().into());
        if reads {
            assert_eq!(
                result.err().unwrap().cause,
                Cause::InconsistentTypes,
                "{source}"
            );
        } else {
            let mut log = Vec::new();
            assert_eq!(result.unwrap().run(&mut log, 64).unwrap(), ["0.0"]);
            assert!(log.is_empty());
        }
    }
}

#[test]
fn the_same_lambda_can_capture_different_functions_on_successive_calls() {
    let lib = Prelude::standard().unwrap();
    let source = format!(
        r#"{READER}my wrap f = store (\i j -> f (i+j))
my good k = 1.0*k
my bad k = {{println "side"; 1.0*k}}
my trial () =
    my a = wrap good
    my b = wrap good
    (get a,get b)
trial ()"#
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["(0.0, 0.0)"]
    );
    for key in ["a", "b"] {
        let bad = source.replace(&format!("{key} = wrap good"), &format!("{key} = wrap bad"));
        let issue = lib.compile_script(bad.into()).err().unwrap();
        assert_eq!(issue.cause, Cause::InconsistentTypes);
    }
}
