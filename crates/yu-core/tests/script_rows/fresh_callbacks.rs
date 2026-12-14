//! §5.3–5.5. A new callback sees the previous installation's parameters.
use super::*;

const ASK: &str = "act ask:
    our get: () -> int
my one ()=1
";

#[test]
fn each_reinstallation_closes_over_the_previous_function_and_counter() {
    for (body, expected) in [
        ("n", "10405"),
        ("f () + n", "10510"),
        ("f () * 10 + n", "11545"),
    ] {
        let src = format!(
            r#"{ASK}our h(f,n:int,x:[ask] _)=catch x:
    ask::get(), k -> h((\_ -> {body}),n+1,k (f ()))
our run n=h(one,n,ask::get()*10000+ask::get()*100+ask::get())"#
        );
        check(
            &src,
            &[
                (
                    "h",
                    "(() -> ['e] int) -> int -> 'a [ask, 'r] -> ['e, 'r] 'a",
                ),
                ("run", "int -> int"),
            ],
        );
        assert_eq!(
            compile(&format!("{src}\nrun 4"))
                .run(&mut Vec::new(), 512)
                .unwrap(),
            [expected]
        );
    }
}

#[test]
fn two_successors_of_one_shot_share_only_their_parent() {
    let src = format!(
        r#"{ASK}my h(f,n:int,x:[ask] _)=catch x:
    ask::get(), k -> h((\_ -> f () + n),n+1,k (f ()))+h((\_ -> f () + n*10),n+2,k (f ()))
h(one,4,ask::get()*100+ask::get())"#
    );
    // Each successor answers the next request twice. 2*(105+141).
    assert_eq!(compile(&src).run(&mut Vec::new(), 512).unwrap(), ["492"]);
}

#[test]
fn a_recursive_call_keeps_the_argument_separate_from_the_saved_capture() {
    let src = r#"act ask:
    our get: () -> int
my one x=x
our h(f,n:int,x:[ask] _)=catch x:
    ask::get(), k -> h((\x -> f (x+1) + n),n+1,k (f 1))
our run n=h(one,n,ask::get()*10000+ask::get()*100+ask::get())
run 4"#;
    check(
        src,
        &[
            (
                "h",
                "(int -> ['e] int) -> int -> 'a [ask, 'r] -> ['e, 'r] 'a",
            ),
            ("run", "int -> int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 512).unwrap(), ["10612"]);
}

#[test]
fn the_normal_arm_can_call_an_arbitrarily_long_history() {
    let src = format!(
        r#"{ASK}my h(f,n:int,x:[ask] _)=catch x:
    ask::get(), k -> h((\_ -> f () + n),n+1,k 0)
    v -> f ()
my steps (n:int)=if n == 0: 0 else: ask::get()+steps(n-1)
our run n=h(one,1,steps n)
(run 0, run 512)"#
    );
    check(&src, &[("run", "int -> int")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 65536).unwrap(),
        ["(1, 131329)"]
    );
}

#[test]
fn the_new_callback_crosses_the_declared_boundary_before_its_first_request() {
    for (f, run, body, expected) in [
        ("f", "int -> [ask] int", "out(k 7)", "108"),
        ("f", "int -> [ask] int", "out(k 7)+out(k 8)", "217"),
        ("f: () -> [ask] int", "int -> int", "out(k 7)", "103"),
        ("f: () -> [_] int", "int -> int", "out(k 7)", "103"),
    ] {
        let src = format!(
            r#"act ask:
    our get: () -> int
    our more: () -> int
my one ()=1
my h({f},n:int,x:[ask] _)=catch x:
    ask::get(), k -> h((\_ -> f () + ask::more()),n+1,k (f ()))
    ask::more(), m -> h(f,n,m 2)
our run n=h(one,n,ask::get()*100+ask::get())
my out (x:[ask] _)=catch x: ask::more(), k -> {body}
out (run 4)"#
        );
        check(&src, &[("run", run)]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 512).unwrap(), [expected]);
    }
}
