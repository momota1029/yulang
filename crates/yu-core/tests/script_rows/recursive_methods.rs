//! §6.2–4. The open signature selects a method once. Re-entry passes
//! arguments at run time, including through another selected member.
use super::*;
use yu_core::effect::nominal::syntax::script::RunError;

const STEP: &str = "role Step 'c 'k:
    type value
    our c.walk: 'k -> value
struct counter {n:int} with:
    impl Step int:
        type value=int";
const GO: &str = "'a -> 'b -> 'c where 'a: Step('b, value = 'c)";

fn recursive(rhs: &str, n: usize) -> String {
    format!(
        "{STEP}
        our p.walk i=if i == 0: p.n else: {rhs}
our go c i=c.walk i
go (counter {{n:7}}) {n}"
    )
}

#[test]
fn tail_method_threads_a_new_nominal_receiver_and_has_a_fixed_image() {
    let rhs = "(counter {n:p.n + i}).walk (i - 1)";
    let small = compile(&recursive(rhs, 3));
    let large = compile(&recursive(rhs, 10000));
    assert_eq!(small.control_words(), large.control_words());
    assert_eq!(small.run(&mut Vec::new(), 16).unwrap(), ["13"]);
    assert_eq!(large.run(&mut Vec::new(), 16).unwrap(), ["50005007"]);
    let swap = "role Step 'c 'k:
    type value
    our c.walk: 'k -> value
struct counter {n:int,m:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: (counter {n:p.m,m:p.n}).walk (i - 1)
our go c i=c.walk i
go (counter {n:7,m:3}) 10001";
    assert_eq!(compile(swap).run(&mut Vec::new(), 16).unwrap(), ["3"]);
}

#[test]
fn member_calls_have_return_addresses_and_preserve_the_callers_fields() {
    let src = recursive("(counter {n:p.n+i}).walk (i - 1) + p.n", 3);
    // The receivers on the way down have fields 7, 10, 12, 13.
    assert_eq!(compile(&src).run(&mut Vec::new(), 32).unwrap(), ["42"]);
    let twice = compile(&recursive("p.walk (i - 1) + p.walk (i - 1)", 3));
    assert_eq!(twice.run(&mut Vec::new(), 32).unwrap(), ["56"]);
    let deep = compile(&recursive("p.walk (i - 1) + i", 100));
    assert!(matches!(
        deep.run(&mut Vec::new(), 8),
        Err(RunError::Timeout)
    ));
    assert_eq!(deep.run(&mut Vec::new(), 256).unwrap(), ["5057"]);
}

#[test]
fn mutual_recursion_distinguishes_members_and_dictionary_entries() {
    for (src, answer) in [
        (
            "role Step 'c 'k:
    type value
    our c.walk: 'k -> value
    our c.step: 'k -> value
struct counter {n:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: p.step (i - 1)
        our p.step i=if i == 0: p.n + 1 else: p.walk (i - 1)
our go c i=c.walk i
go (counter {n:7}) 13",
            "8",
        ),
        (
            "role Step 'c 'k:
    type value
    our c.walk: 'k -> value
struct counter {n:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: p.walk true
    impl Step bool:
        type value=int
        our p.walk b=if b: p.walk 0 + 1 else: 0
our go c i=c.walk i
(go (counter {n:7}) 1,go (counter {n:4}) false)",
            "(8, 0)",
        ),
    ] {
        check(src, &[("go", GO)]);
        assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), [answer]);
    }
}

#[test]
fn a_concrete_key_survives_a_recursive_function_or_an_intermediate_helper() {
    let nested = "role Step 'c 'k:
    type value
    our c.walk: 'k -> value
struct counter {n:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: p.walk (i - 1)
our go c i=if i == 0: c.walk 1 else: c.walk i + go c (i - 1)
go (counter {n:7}) 3";
    assert_eq!(compile(nested).run(&mut Vec::new(), 64).unwrap(), ["28"]);
    let helper = recursive("go p (i - 1)", 8);
    assert_eq!(compile(&helper).run(&mut Vec::new(), 64).unwrap(), ["7"]);
    let bracket = "role Index 'c 'k:
    type value
    our c.index: 'k -> value
struct counter {n:int} with:
    impl Index int:
        type value=int
        our p.index i=if i == 0: p.n else: p[i - 1]
our go c i=c.index i
go (counter {n:7}) 10000";
    assert_eq!(compile(bracket).run(&mut Vec::new(), 16).unwrap(), ["7"]);
}

#[test]
fn each_use_instantiates_the_receiver_and_its_recursive_result() {
    let src = r#"role Step 'c 'k:
    type value
    our c.walk: 'k -> value
struct counter 'a {n:'a} with:
    impl Step int:
        type value='a
        our p.walk i=if i == 0: p.n else: p.walk (i - 1)
our go c i=c.walk i
(go (counter {n:7}) 3, go (counter {n:"ok"}) 3,go (counter {n:[1,2]}) 3)"#;
    check(src, &[("go", GO)]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 16).unwrap(),
        [r#"(7, "ok", [1, 2])"#]
    );
}

const ASK: &str = "act ask:
    our get: () -> int
role Step 'c 'k:
    type value
    type effects
    our c.walk: 'k -> [effects] value
struct counter {n:int} with:
    impl Step int:
        type value=int
        type effects=[ask]
        our p.walk i=if i == 0: ask::get() else: p.walk (i - 1) + i
our go c i=c.walk i
our work n=go (counter {n:7}) n";

#[test]
fn a_callback_permission_controls_replay_of_a_recursive_method() {
    for (callback, expected) in [("f", "21"), ("(f: _ -> [ask] _)", "39")] {
        let source = format!(
            "{ASK}
my inner {callback} = catch f(): ask::get(), k -> k 4 + k 5
my action () = work 5
catch inner action: ask::get(), k -> k 6"
        );
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 64).unwrap(),
            [expected]
        );
    }
}

#[test]
fn the_associated_row_reaches_both_shots_of_the_recursive_suffix() {
    let src = &format!("{ASK}\ncatch work 5: ask::get(),k -> k 4 + k 5");
    check(
        src,
        &[
            (
                "go",
                "'a -> 'b -> ['e] 'c where 'a: Step('b, value = 'c, effects = 'e)",
            ),
            (
                "work",
                "'a -> ['e] 'b where counter: Step('a, value = 'b, effects = 'e)",
            ),
        ],
    );
    // Each shot restores the entire pending sum 5+4+3+2+1.
    assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), ["39"]);
    let unused = src
        .split_once("\nour go")
        .unwrap()
        .0
        .replace("effects=[ask]", "effects=[]");
    assert_eq!(
        Prelude::standard()
            .unwrap()
            .compile_script(unused.into())
            .err()
            .unwrap()
            .cause,
        Cause::UndeclaredEffect("ask".into())
    );
}
