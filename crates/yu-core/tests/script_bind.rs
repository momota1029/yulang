#![cfg(feature = "syntax")]
//! Recursive callers can be inside a first-class continuation. The
//! same code may also be active at the point that resumes it.
use yu_core::effect::nominal::syntax::{
    Cause, Prelude,
    script::{RunError, Script},
};

const PROGRAM: &str = include_str!("../../../examples/playground/fair-bind.yu");
const SAVE: &str = r"act ask:
    our get: () -> int
my add n x = if n==0: ask::get() else: x + add (n-1) (x+1)
my suspend(action: [ask] _) = catch action:
    ask::get(), k -> k
    x -> (\y -> x)
my again = suspend(add 3 1)
again 10
again 100";

fn compile(src: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
}

fn trace(src: &str, depth: usize) -> String {
    let mut stdout = Vec::new();
    compile(src).run(&mut stdout, depth).unwrap();
    String::from_utf8(stdout).unwrap()
}

#[test]
fn demand_reaches_new_rows_and_advances_existing_ones() {
    assert_eq!(
        trace(PROGRAM, 4),
        "[0]\n[10]\n[1]\n[20]\n[2]\n[11]\n[3]\n[30]\n"
    );
    let nested = PROGRAM.replace(
        "naturals 0",
        r"fair_bind(naturals 0, \n -> naturals(n*100, ()))",
    );
    assert_eq!(
        trace(&nested, 16),
        "[0]\n[1000]\n[1]\n[10]\n[2]\n[1001]\n[3]\n[2000]\n"
    );
}

#[test]
fn a_finite_input_can_skip_rows_and_exhaust_the_last_one() {
    let src = PROGRAM
        .replace("naturals 0", "append(pure 1, append(pure 2, pure 3))")
        .replace("naturals(n * 10, ())", "if n==2: empty() else: n");
    assert_eq!(trace(&src, 8), "[1]\n[3]\n[]\n[]\n[]\n[]\n[]\n[]\n");
    let one = PROGRAM.split_once("my b =").unwrap().0.replace(
        "naturals 0",
        r#"append(pure 8, \() -> builtin::abort "too early")"#,
    );
    assert_eq!(trace(&one, 8), "[80]\n");
}

#[test]
fn replay_keeps_the_live_recursion_limit_and_restores_parallel_arguments() {
    let script = compile(SAVE);
    assert!(matches!(
        script.run(&mut Vec::new(), 3),
        Err(RunError::Timeout)
    ));
    assert_eq!(script.run(&mut Vec::new(), 4).unwrap(), ["16", "106"]);
    let swapped = SAVE
        .replace("n x =", "n x y =")
        .replace("x + add (n-1) (x+1)", "x + add (n-1) y x")
        .replace("add 3 1", "add 3 1 20");
    assert_eq!(
        compile(&swapped).run(&mut Vec::new(), 4).unwrap(),
        ["32", "122"]
    );
    assert_eq!(
        script.control_words(),
        compile(&SAVE.replace("add 3 1", "add 3000 1")).control_words()
    );
}

#[test]
fn replay_restores_the_locals_and_keeps_writes_to_the_shared_cell() {
    let src = r"act ask:
    our get: () -> int
my $count = 0
my add n x = if n==0: ask::get() else:
    my v = add (n-1) (x+1)
    say x
    &count = $count + 1
    x+v
my suspend(action: [ask] _) = catch action:
    ask::get(), k -> k
    x -> (\y -> x)
my again = suspend(add 3 1)
again 10
$count
again 100
$count";
    let mut stdout = Vec::new();
    assert_eq!(
        compile(src).run(&mut stdout, 4).unwrap(),
        ["16", "3", "106", "6"]
    );
    assert_eq!(stdout, b"3\n2\n1\n3\n2\n1\n");
}

#[test]
fn an_unhandled_recursive_request_keeps_the_send_site_after_resumption() {
    let pre = "act ask:
    our load: () -> int
my f n = if n == 0: 0 else: ask::load()+f(n-1)
";
    for tail in [
        "f 1",
        "say: catch (f 1):\n    ask::load(), k -> k 10",
        "my g n = catch (f n): ask::load(), k -> k 10\ng 2",
    ] {
        let src = format!("{pre}{tail}");
        let err = Prelude::standard()
            .unwrap()
            .compile_script(src.clone().into())
            .err()
            .unwrap();
        assert!(matches!(err.cause, Cause::Unhandled(_)), "{src}: {err:?}");
        assert_eq!(err.operation.as_deref(), Some("ask::load"));
        let start = pre.find("ask::load").unwrap();
        assert_eq!(err.range, start..start + "ask".len(), "{src}");
    }
    let wrapped = format!("{pre}my h(a:[ask] _) = catch a: ask::load(), k -> h (k 10)\nh (f 3)");
    assert_eq!(compile(&wrapped).run(&mut Vec::new(), 8).unwrap(), ["30"]);
}

#[test]
fn recursive_requests_still_require_reinstallation_if_another_can_follow() {
    let twice = r"act ask:
    our get: () -> int
my add n x = if n==0: ask::get() else: ask::get() + add (n-1) (x+1)
catch (add 3 1): ask::get(), k -> (k 10)+(k 100)";
    let err = Prelude::standard()
        .unwrap()
        .compile_script(twice.into())
        .err()
        .unwrap();
    assert!(matches!(err.cause, Cause::Unhandled(_)), "{err:?}");
    let wrapped = twice.split_once("catch (add").unwrap().0.to_owned()
        + "my h(a:[ask] _) = catch a: ask::get(), k -> h(k 10)\nh(add 3 1)";
    assert_eq!(compile(&wrapped).run(&mut Vec::new(), 4).unwrap(), ["40"]);
}

#[test]
fn reentry_cannot_make_a_protected_callback_visible_to_an_inner_handler() {
    let src = r"act ask:
    our get: () -> int
my add(n, x, f: _ -> _) = if n==0: f x else: x + add (n-1) (x+1) f
my inside(g: _ -> _) = catch (add 3 1 g): ask::get(), _ -> 111
catch (inside (\x -> ask::get())): ask::get(), k -> k 100";
    assert_eq!(compile(src).run(&mut Vec::new(), 4).unwrap(), ["106"]);
    let exposed = src.replace("-> _", "-> [ask] _");
    assert_eq!(compile(&exposed).run(&mut Vec::new(), 4).unwrap(), ["111"]);
}

#[test]
fn repeated_delimiters_respect_the_original_permission_inside_a_wrapper() {
    let src = r"act ask:
    our get: () -> int
my walk(n, f: _ -> [ask] _) = if n==0: f 0 else: catch (walk (n-1) f): ask::get(), _ -> 1
my outer(g: _ -> _) = walk 1 (\n -> g n)
catch (outer (\n -> ask::get())): ask::get(), _ -> 2";
    // The same boundary also applies to requests inside a continuation
    // captured before entering the recursive function.
    let saved = src
        .replace(
            "my walk",
            r"my suspend(a:[ask] _) = catch a:
    ask::get(), k -> k
    x -> (\y -> x)
my later = suspend (ask::get()+ask::get())
my walk",
        )
        .replace(r"outer (\n -> ask::get())", "outer later");
    for src in [src, saved.as_str()] {
        let exposed = src.replace("g: _ -> _", "g: _ -> [ask] _");
        for n in [0, 1, 2, 12] {
            let run = |text: &str| {
                let program = text.replace("walk 1", &format!("walk {n}"));
                compile(&program).run(&mut Vec::new(), 16).unwrap()
            };
            assert_eq!(run(src), ["2"]);
            assert_eq!(run(&exposed), [if n == 0 { "2" } else { "1" }]);
            assert_eq!(run(&exposed.replace("f: _ -> [ask] _", "f: _ -> _")), ["2"]);
        }
    }
}

#[test]
fn the_outer_handler_observes_exactly_the_rows_and_elements_demanded() {
    let src = PROGRAM.replace("my naturals", "act log:\n    our put: int -> ()\nmy capture(a: [log] _) = catch a: log::put n, k -> {say n;capture(k())}\nmy naturals")
        .replace("if search::pick(): n else: naturals(n + 1, ())",
            "{log::put n; if search::pick(): n else: naturals(n + 1, ())}");
    let (head, body) = src.split_once("my rows").unwrap();
    let body = body.trim_end().replace('\n', "\n    ");
    let src = format!("{head}my test () =\n    my rows{body}\ncapture (test())");
    assert_eq!(
        trace(&src, 16),
        "0\n0\n[0]\n1\n10\n[10]\n1\n[1]\n2\n20\n[20]\n2\n[2]\n11\n[11]\n3\n[3]\n3\n30\n[30]\n"
    );
}

#[test]
fn a_recursive_callback_can_skip_inner_handlers_and_reach_an_outer_one() {
    let src = r"act tick:
    our ping: () -> ()
    our pong: () -> ()
my strip(a: [tick] _) = catch a:
    tick::ping(), k -> strip(k ())
    v -> v
my count(a: [tick] _) = catch a:
    tick::ping(), k -> 1 + count(k ())
    _ -> 0
my bounce(n: int, f, x) = if n == 0: x else: strip: f (f (bounce(n - 1, f, x)))
count: bounce(3, \x -> { tick::ping(); x + 1 }, 0)";
    let run = |text: &str| compile(text).run(&mut Vec::new(), 32).unwrap();
    for n in [0, 1, 3, 8] {
        let program = src.replace("bounce(3", &format!("bounce({n}"));
        assert_eq!(run(&program), [(n * 2).to_string()]);
    }
    assert_eq!(run(&src.replace("tick::ping();", "();")), ["0"]);
    assert_eq!(run(&src.replace("strip: f", "strip: strip: f")), ["6"]);
    assert_eq!(
        run(&src.replace("int, f, x", "int, f: int -> [tick] int, x")),
        ["0"]
    );
    assert_eq!(
        run(&src.replace("count: bounce", "count: strip: bounce")),
        ["0"]
    );
    for bad in [
        src.replace(
            "count: bounce",
            r"my outer g = count: g()
outer: \() -> bounce",
        ),
        src.replace("1 + count(k ())", "1 + k ()"),
        src.replace("ping(), k -> 1", "pong(), k -> 1"),
        src.replace("count: bounce", "bounce"),
    ] {
        let err = Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .err()
            .unwrap();
        assert!(matches!(err.cause, Cause::Unhandled(_)), "{err:?}");
    }
}

#[test]
fn conditional_recursive_argument_preserves_the_original_callback() {
    let source = r#"pub go(n:int, f) = if n == 0: f() else:
    go(n - 1, if ({say n; n == 1}): f else: f)
go(3, \() -> 7)"#;
    let lib = Prelude::standard().unwrap();
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(
        types,
        [(
            "go".into(),
            Some("int -> (() -> ['e] 'a) -> ['e, out] 'a".into())
        )]
    );
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 128).unwrap(), ["7"]);
    assert_eq!(out, b"3\n2\n1\n");

    let protected = r#"act ask:
    our get: () -> int
our run(n:int, action:[ask] _) = catch action:
    ask::get(), k -> run(n, k n)
    v -> v
our go(n:int, f) = if n == 0: run(1, f() * 10 + ask::get()) else:
    go(n - 1, if ({say n; n == 1}): f else: f)
run(9, go(3, \() -> ask::get()))"#;
    let script = lib.compile_script(protected.into()).unwrap();
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 128).unwrap(), ["91"]);
    assert_eq!(out, b"3\n2\n1\n");

    let two_captures = r#"pub get(b:bool, n:int) = {
    my first() = n
    my second() = n + 1
    (if b: first else: second)()
}
(get(true, 7), get(false, 7))"#;
    let script = lib.compile_script(two_captures.into()).unwrap();
    assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["(7, 8)"]);
}
