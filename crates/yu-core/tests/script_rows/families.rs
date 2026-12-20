//! §5.1a–b. Open family rows before specialization, also at a new SCC.
use super::*;
use yu_core::recursive::branch::Error;

const STATE: &str = "act state 'a:
    our put: 'a -> ()
    our get: () -> 'a";
const HANDLER: &str = "our h n (a:[state _] _) = catch a:
    state::put v,k -> h v (k())
    state::get(),k -> h n (k n)";
const H: &str = "'a -> 'b [state('a | 'c), 'r] -> ['r] 'b";

pub(super) fn conflict(src: &str) {
    reject(src, Cause::Branch(Error::Inconsistent));
}

fn reject(src: &str, expected: Cause) {
    let p = Prelude::standard().unwrap();
    for err in [
        p.inspect_script(src.into()).err(),
        p.compile_script(src.into()).err(),
    ] {
        assert_eq!(
            err.unwrap_or_else(|| panic!("{src}")).cause,
            expected,
            "{src}"
        );
    }
}

#[test]
fn updated_and_original_state_flow_to_the_same_list() {
    let src = format!(
        "{STATE}
{HANDLER}
our put x = state::put x
our get () = state::get()
our work x = {{put x; [get()]}}
our run n x = h n (work x)"
    )
    .replace("h v (k())", "h v (k()) + h n (k())");
    let expected = [
        (
            "h",
            "'a -> 'b [state('a | 'c), 'r] -> ['r] 'b where 'b: Add",
        ),
        ("put", "'a -> [state 'a] ()"),
        ("get", "() -> [state 'a] 'a"),
        ("work", "'a -> [state('a | 'b)] array 'b"),
        ("run", "'a -> 'b -> list ('a | 'b)"),
    ];
    check(&src, &expected);
    let called = format!("{src}\nrun 2 7");
    check(&called, &expected);
    assert_eq!(
        compile(&called).run(&mut Vec::new(), 64).unwrap(),
        ["[7, 2]"]
    );
}

#[test]
fn sharing_depends_on_the_arms() {
    let work = r#"our work x = {state::put x; my v:int=state::get(); v}"#;
    let independent = format!(
        "{STATE}
our h (a:[state _] _) = catch a:
    state::put v,k -> h (k())
    state::get(),k -> h (k 1)
{work}
our run x=h(work x)
run \"ok\""
    );
    check(
        &independent,
        &[
            ("h", "'a [state('b | int), 'r] -> ['r] 'a"),
            ("work", "'a -> [state('a | 'b & int)] int"),
            ("run", "any -> int"),
        ],
    );
    assert_eq!(
        compile(&independent).run(&mut Vec::new(), 64).unwrap(),
        ["1"]
    );
    let shared = format!("{STATE}\n{HANDLER}\n{work}\nour run x=h 0 (work x)");
    check(
        &shared,
        &[
            ("h", H),
            ("work", "'a -> [state('a | 'b & int)] int"),
            ("run", "int -> int"),
        ],
    );
    reject(
        &format!("{shared}\nour bad () = run \"ok\""),
        Cause::InconsistentTypes,
    );
    conflict(&shared.replace("h n (k n)", "h n (k \"ok\")"));
}

#[test]
fn recursive_writes_and_partial_subtraction() {
    let src = format!(
        "{STATE}
{HANDLER}
our walk (n:int) = if n==0: state::get() else:
    state::put n
    walk (n-1)
our run n=h 0 (walk n)
run 60"
    );
    check(
        &src,
        &[
            ("h", H),
            ("walk", "int -> [state('a | int)] 'a"),
            ("run", "int -> int"),
        ],
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 2048).unwrap(), ["1"]);
    check(
        &format!(
            "{STATE}
our h (a:[state _] _) = catch a: state::get(), k -> h(k 1)
our run x= h {{state::put x; state::get()}}"
        ),
        &[
            ("h", "'a ['r[state int]] -> ['r] 'a"),
            ("run", "'a -> [state 'a] int"),
        ],
    );
}

#[test]
fn protected_callback_does_not_feed_a_local_listener() {
    let src = r#"act flow 'a:
    our echo: 'a -> 'a
our h(a:[flow _] _) = catch a: flow::echo x,k -> h(k (x+1))
our wrap f = h(f 0)
our run ()=wrap (\x -> flow::echo "ok")"#;
    check(
        src,
        &[
            ("h", "'a [flow('b | int & float), 'r] -> ['r] 'a"),
            ("wrap", "(int -> ['e] 'a) -> ['e] 'a"),
            ("run", "() -> [flow('a | str)] ('a | str)"),
        ],
    );
    conflict(&src.replace("wrap f =", "wrap (f:int -> [flow _] _) ="));
    conflict(
        r#"act flow 'a:
    our echo: 'a -> 'a
our h(a:[flow _] _) = catch a: flow::echo v,k -> h(k v)
our echo x=flow::echo x
our bad ()=h {my a:int=echo 1; my b:str=echo "s";a}"#,
    );
}

#[test]
fn one_row_atom_can_stand_for_two_callback_invocations() {
    let src = r#"act channel 'a:
    our ask: () -> 'a
our inner(a:[channel _] _) = catch a: channel::ask(),k -> k 1
our outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k "s")
our twice (f: _ -> [channel _] _) = {f(); f()}
our run ()=outer (inner (twice (\_ -> channel::ask())))"#;
    let once = src.replace("f(); f()", "f()");
    for (s, result, root) in [(src, "() -> int | str", "s"), (&*once, "() -> int", "1")] {
        check(
            s,
            &[
                ("inner", "'a ['r[channel int]] -> ['r] 'a"),
                ("outer", "'a [channel str, 'r] -> ['r] 'a"),
                ("twice", "(() -> ['e[channel _]] 'a) -> ['e] 'a"),
                ("run", result),
            ],
        );
        assert_eq!(
            compile(&format!("{s}\nrun ()"))
                .run(&mut Vec::new(), 64)
                .unwrap(),
            [root]
        );
    }
    reject(
        &format!("{src}\nour bad ():int = run ()"),
        Cause::InconsistentTypes,
    );
}

const ESCAPE: &str = r#"pub act esc 'a:
    pub ret: 'a -> never
    pub run(x: [_] 'a): 'a = catch x:
        ret a, _ -> a
        a -> a
my expose (h: _ -> [_] _) = esc::run:
    h 0
    "inner"
my apply f x = f x
my cb = \i -> esc::ret (i + 7)
"#;

#[test]
fn polymorphic_protection_survives_later_callback_grants() {
    let src = format!(
        r#"{ESCAPE}
our through() = apply expose cb
our bad() = esc::run:
    apply expose (\i -> esc::ret (i + 7))
    "outer"
our vals() = [bad(), "a"]
say vals()"#
    );
    check(
        &src,
        &[
            ("through", "() -> [esc int] str"),
            ("bad", "() -> int | str"),
            ("vals", "() -> array (int | str)"),
        ],
    );
    let mut output = Vec::new();
    compile(&src).run(&mut output, 64).unwrap();
    assert_eq!(output, b"[7, a]\n");
    let e = Prelude::standard()
        .unwrap()
        .compile_script(format!("{src}\nsay through()").into())
        .err()
        .unwrap();
    assert!(matches!(e.cause, Cause::Unhandled(_)), "{e:?}");
    assert!(
        Prelude::standard()
            .unwrap()
            .inspect_script(format!("{src}\nour fixed(): str = bad()").into())
            .is_err()
    );
}

#[test]
fn protection_follows_the_actual_argument_not_the_returned_function() {
    let helpers = r"my app2 (f, x) = f x
my appr r = r.f r.x
my id x = x
my get() = expose
my aware f (h: _ -> [_] _) = f h";
    for (call, protected) in [
        ("app2 (expose, cb)", true),
        ("appr {f: expose, x: cb}", true),
        ("cb | apply expose", true),
        ("(apply expose) cb", true),
        (r"apply (\h -> expose h) cb", true),
        ("apply apply expose cb", true),
        (r"(\h -> expose h) cb", true),
        (r#"(\h -> esc::run {h 0; "inner"}) cb"#, true),
        ("(id expose) cb", false),
        ("expose (id cb)", false),
        ("get() cb", false),
        (r"(\f -> f cb) expose", false),
        ("aware expose cb", false),
    ] {
        let src = format!(
            "{ESCAPE}{helpers}\nour test() = esc::run:\n    {call}\n    \"outer\"\nsay test()"
        );
        let (ty, value) = if protected {
            ("() -> int | str", "7\n")
        } else {
            ("() -> str", "outer\n")
        };
        check(&src, &[("test", ty)]);
        let mut out = Vec::new();
        compile(&src).run(&mut out, 64).unwrap();
        assert_eq!(out, value.as_bytes(), "{call}");
    }
}
