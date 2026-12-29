#![cfg(feature = "syntax")]
//! §4.7. A recursive use may instantiate a complete signature anew.
//! §5.2. Shared code retains the caller's prompts and live values.
use yu_core::effect::nominal::syntax::{
    Cause, Diagnostic, Prelude,
    script::{RunError, Script},
};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> (Vec<String>, String) {
    let code = compile(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let mut stdout = Vec::new();
    let roots = code.run(&mut stdout, 32).unwrap();
    (roots, String::from_utf8(stdout).unwrap())
}

const DEPTH: &str = r#"my depth(x: 'a, n: int): int =
    if n == 0: 1
    else: depth((x, x), n - 1) + 1
depth(1, 2)
"#;

#[test]
fn growing_argument_shapes_share_one_finite_body() {
    let src = include_str!("../../../examples/playground/polymorphic-depth.yu");
    assert_eq!(run(src).1, "3\n5\n7\n");
    assert_eq!(run(DEPTH).0, ["3"]);
    let longer = DEPTH.replace("1, 2", "true, 20");
    let code = compile(&longer).unwrap();
    assert_eq!(
        code.control_words(),
        compile(DEPTH).unwrap().control_words()
    );
    assert_eq!(run(&longer).0, ["21"]);
    assert!(matches!(
        code.run(&mut Vec::new(), 2),
        Err(RunError::Timeout)
    ));
    for incomplete in ["n", "n: _"] {
        assert!(compile(&DEPTH.replace("n: int", incomplete)).is_err());
    }
    assert!(compile(&DEPTH.replace("): int =", ") =")).is_err());
}

#[test]
fn a_rigid_result_must_originate_at_the_promised_argument() {
    assert_eq!(
        run("my id(x:'a):'a=x\n(id 4,id true,id (4,5))").0,
        ["(4, true, (4, 5))"]
    );
    assert_eq!(
        run("my f(x:'a,n:int):'a=if n==0: x else: f(x,n-1)\nf([1,2],3)").0,
        ["[1, 2]"]
    );
    assert_eq!(run("my id(x:'a):'a=x\nmy copy=id\ncopy 42").0, ["42"]);
    for src in [
        "my wrong(x:'a):int=x\n42",
        "my wrong(x:'a):int=x\nwrong 42",
        "my wrong(x:'a):'a=42\nwrong 42",
        "my wrong(x:'a,y:'b):'a=y\n42",
        "my f(x:'a,n:int):'a=if n==0: x else: f((x,x),n-1)\nf(42,10)",
    ] {
        assert_eq!(
            compile(src).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn evaluation_survives_erasure_and_skips_uncalled_bodies() {
    assert_eq!(
        run("my f(x:'a):int={say 1;42}\n3"),
        (vec!["3".to_string()], String::new())
    );
    assert_eq!(
        run("my f(x:'a,n:int):int=n+1\nf({say 1;false},{say 2; 42})").1,
        "1\n2\n"
    );
    assert_eq!(run(&DEPTH.replace("(x, x)", "{say n; (x,x)}")).1, "2\n1\n");
    let fatal = DEPTH.replace("(x, x)", "(builtin::abort \"bad\")");
    assert!(
        matches!(compile(&fatal).unwrap().run(&mut Vec::new(),32), Err(RunError::Abort(msg)) if &*msg == "bad")
    );
}

#[test]
fn a_shared_request_retains_the_local_send_or_the_importing_call() {
    let body = "act ask:
    our load: () -> int
pub f(x:'a, n:int):int = if n == 0: 0 else: ask::load()+f(x,n-1)
";
    let call = "f(true,1)";
    for code in [call, "catch (f(true,1)): ask::load(), k -> k 10"] {
        let src = format!("{body}{code}");
        let err = compile(&src).err().unwrap();
        assert!(matches!(err.cause, Cause::Unhandled(_)), "{err:?}");
        assert_eq!(err.range.start, body.find("ask::load").unwrap());
        assert_eq!(&src[err.range], "ask");
    }
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.yu");
    std::fs::write(dir.path().join("ops.yu"), body).unwrap();
    let src = format!("use mod ops::*\n{call}");
    let err = Prelude::standard()
        .unwrap()
        .compile_at(src.clone().into(), Some(&entry), false)
        .err()
        .unwrap();
    assert!(matches!(err.cause, Cause::Unhandled(_)), "{err:?}");
    assert_eq!(&src[err.range], "(true,1)");
}

#[test]
fn each_resume_restores_the_recursive_suffix_but_not_the_handler() {
    let once = r#"act ask:
    our get: () -> int
my both(a:[ask] _) = catch a:
    ask::get(), k -> k 2 + k 3
my depth(x:'a,n:int):int = if n==0: ask::get() else: depth((x,x),n-1)+1
both (depth("x",2))"#;
    assert_eq!(run(once).0, ["9"]);
    let many = once.replace("+1", "+ask::get()");
    assert!(matches!(
        compile(&many).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
    let wrapped = many.replace("k 2 + k 3", "both (k 2) + both (k 3)");
    assert_eq!(run(&wrapped).0, ["60"]);
}

#[test]
fn visibility_is_per_invocation_of_the_same_body() {
    let private = r#"act ask:
    our get: () -> int
my relay(x:'a):int=ask::get()
my inner f=catch f():
    ask::get(), k -> k 1
my outer(a:[ask] _) = catch a:
    ask::get(), k -> k 2
outer (inner (\() -> relay true))"#;
    assert_eq!(run(private).0, ["2"]);
    assert_eq!(
        run(&private.replace("inner f", "inner (f: () -> [ask] int)")).0,
        ["1"]
    );
}

#[test]
fn tail_transfer_stages_overlapping_sources_and_retains_the_outer_handler() {
    let src = r#"act ask:
    our get: () -> int
my both(a:[ask] _) = catch a:
    ask::get(), k -> k 2 + k 3
my swap(x:'a,n:int,a:int,b:int):int =
    if n==0: a + ask::get()
    else: swap((x,x),n-1,b,a)
both (swap(0,10001,1,10))"#;
    let result = compile(src).unwrap().run(&mut Vec::new(), 2).unwrap();
    assert_eq!(result, ["25"]);
}

#[test]
fn a_group_shares_one_row_in_both_declaration_orders() {
    let prelude = r#"act ask:
    our get: () -> int
my both(a:[ask] _) = catch a:
    ask::get(), k -> k 2 + k 3
"#;
    let left = "my even(x:'a,n:int):int = if n==0: 7 else: odd((x,x),n-1)+1";
    let right = "my odd(x:'b,n:int):int = if n==0: ask::get() else: even((1,x),n-1)+10";
    for pair in [format!("{left}\n{right}"), format!("{right}\n{left}")] {
        let src = format!("{prelude}{pair}\n");
        let both = format!("{src}both (even(0,3))\nboth (odd(true,2))");
        assert_eq!(run(&both).0, ["29", "27"]);
        let unhandled = format!("{src}even(0,3)");
        assert!(matches!(
            compile(&unhandled).err().unwrap().cause,
            Cause::Unhandled(_)
        ));
        let many = format!("{src}both (even(0,3))")
            .replace("odd((x,x),n-1)+1", "odd((x,x),n-1)+ask::get()");
        assert!(matches!(
            compile(&many).err().unwrap().cause,
            Cause::Unhandled(_)
        ));
        let wrapped = many.replace("k 2 + k 3", "both (k 2) + both (k 3)");
        assert_eq!(run(&wrapped).0, ["140"]);
    }
}

#[test]
fn forward_calls_use_the_callee_window_and_check_unused_definitions() {
    let mutual = r#"my even(x:'a,n:int):bool = if n==0: true else: odd((x,x),n-1)
my odd(x:'b,n:int):bool = if n==0: false else: even((1,x),n-1)
(even(1,8), odd("x",42))"#;
    let code = compile(mutual).unwrap();
    assert!(matches!(
        code.run(&mut Vec::new(), 32),
        Err(RunError::Timeout)
    ));
    assert_eq!(code.run(&mut Vec::new(), 64).unwrap(), ["(true, false)"]);
    let forward = r#"my f(x:'a,n:int):int=g(x,n)+2
my g(x:'a,n:int):int=n
f(1,3)"#;
    assert_eq!(run(forward).0, ["5"]);
    let bad = forward.replace("int=n\nf(1,3)", "int=x\n42");
    assert_eq!(compile(&bad).err().unwrap().cause, Cause::InconsistentTypes);
}

#[test]
fn a_callee_row_is_ready_before_an_enclosing_handler() {
    let src = r#"act ask:
    our get: () -> int
my both(a:[ask] _) = catch a:
    ask::get(), k -> k 2 + k 3
my wrap(x:'a):int = both (send(x))
my send(x:'b):int=ask::get()
wrap 42"#;
    let reverse = r#"act ask:
    our get: () -> int
my both(a:[ask] _) = catch a:
    ask::get(), k -> k 2 + k 3
my send(x:'b):int=ask::get()
my wrap(x:'a):int = both (send(x))
wrap 42"#;
    for p in [src, reverse] {
        assert_eq!(run(p).0, ["5"]);
    }
}

#[test]
fn complete_signatures_are_available_before_specialization() {
    let source = "our id(x:'a):'a=x
our z=id 1
our wrap v = {
    my keep(x:'a):'a=x
    (keep v,keep 42)
}
our f(x:'a,n:int):'a=if n==0: x else: f(x,n-1)";
    let (program, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(program.schemes().len(), 4);
    assert_eq!(
        types,
        [
            ("id".into(), Some("'a -> 'a".into())),
            ("z".into(), Some("int".into())),
            ("wrap".into(), Some("'a -> ('a, int)".into())),
            ("f".into(), Some("'a -> int -> 'a".into())),
        ]
    );
}

#[test]
fn changing_value_instances_keep_the_recursive_effect_row() {
    let even = "our even(x:'a,n:int):int=if n==0: 0 else: odd((x,x),n-1)";
    let odd = "our odd(x:'b,n:int):int=if n==0: ask::get() else: even([x],n-1)";
    for (a, b) in [(even, odd), (odd, even)] {
        let src = format!("act ask:\n    our get: () -> int\n{a}\n{b}");
        let (_, types) = Prelude::standard()
            .unwrap()
            .inspect_script(src.into())
            .unwrap();
        assert_eq!(types.len(), 2);
        for (_, ty) in types {
            assert_eq!(ty.as_deref(), Some("any -> int -> [ask] int"));
        }
    }
}

#[test]
fn repeated_callback_parameter_uses_each_callers_handler() {
    let src = r#"act ask:
    our get: () -> int
my invoke (f: () -> [_] int) = f()
my first () = catch invoke (\_ -> ask::get()):
    ask::get(), k -> k 10
my second () = catch invoke (\_ -> ask::get()):
    ask::get(), k -> k 32
(first(), second(), first())"#;
    assert_eq!(run(src).0, ["(10, 32, 10)"]);
}

#[test]
fn a_shared_result_type_does_not_choose_the_returned_argument() {
    let src = r#"our choose(flag:bool,x:'a,y:'a):'a = if flag: x else: y
our second(x:'a,y:'a):'a = y
choose true 1 2
choose false "first" "second"
second (true,1) (false,2)
my pick = choose false
pick {say 1; 3} {say 2; "x"}"#;
    let (roots, output) = run(src);
    assert_eq!(roots, ["1", r#""second""#, "(false, 2)", r#""x""#]);
    assert_eq!(output, "1\n2\n");
    for bad in [
        "our fake(x:'a,y:'a):'a = 1",
        "our fake(x:'a,y:'a,z:'b):'a = z",
        "our second(x:'a,y:'a):'a = y\nmy n:int = second true 3",
    ] {
        assert_eq!(compile(bad).err().unwrap().cause, Cause::InconsistentTypes);
    }
}
