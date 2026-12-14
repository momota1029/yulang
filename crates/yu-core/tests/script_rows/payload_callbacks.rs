//! §5.2–5.5. Capture the bindings of the actual invocation of the arm.
use super::*;

const FEED: &str = "act feed:
    our push: int -> int
my one ()=1
";
const H: &str = "(() -> ['e] int) -> 'a [feed, 'r] -> ['e, 'r] 'a";
const RUN: &str = "our run n=h(one,feed::push(n)*10000+feed::push(n+1)*100+feed::push(n+2))";

#[test]
fn the_payload_can_outlive_the_arm_and_its_previous_caller() {
    for (arm, expected) in [
        (r"h((\_ -> n),k (f ()))", "10405"),
        (r"h((\_ -> f () * 10 + n),k (f ()))", "11545"),
        (r"{my y=n+2;h((\_ -> f () + y),k (f ()))}", "10714"),
        (r"{my y=(n,n);h((\_ -> f () + y.0),k (f ()))}", "10510"),
        (r"{my y=[n];h((\_ -> f () + y[0]),k (f ()))}", "10510"),
    ] {
        let src =
            format!("{FEED}our h(f,x:[feed] _)=catch x:\n    feed::push n, k -> {arm}\n{RUN}");
        check(&src, &[("h", H), ("run", "int -> int")]);
        assert_eq!(
            compile(&format!("{src}\nrun 4"))
                .run(&mut Vec::new(), 512)
                .unwrap(),
            [expected]
        );
    }
}

#[test]
fn the_payload_binder_shadows_the_counter_and_the_value_arm_sees_the_final_closure() {
    let src = format!(
        r#"{FEED}my h(f,n:int,x:[feed] _)=catch x:
    feed::push n,k -> h((\_ -> f () * 10 + n),99,k (f ()))
    v -> (v, f ())
our run n=h(one,88,feed::push(n)*10000+feed::push(n+1)*100+feed::push(n+2))
run 4"#
    );
    check(&src, &[("run", "int -> (int, int)")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 512).unwrap(),
        ["(11545, 1456)"]
    );
}

#[test]
fn independent_resumptions_keep_distinct_payload_closures() {
    let src = format!(
        r#"{FEED}my h(f,x:[feed] _)=catch x:
    feed::push n,k -> h((\_ -> f () + n),k (f ()))+h((\_ -> f () + n*10),k (f ()))
h(one,feed::push(5)*100+feed::push(6))"#
    );
    // Each branch resumes twice. 2*(106+151).
    assert_eq!(compile(&src).run(&mut Vec::new(), 512).unwrap(), ["514"]);
}

#[test]
fn capture_fields_by_their_binders_and_keep_packet_order() {
    for (ty, pattern, body, calls) in [
        (
            "{digit:int,bias:int}",
            "p",
            "p.digit + p.bias",
            ["{digit:4,bias:1}", "{bias:1,digit:5}", "{digit:6,bias:1}"],
        ),
        (
            "{digit:int,bias:int}",
            "{digit,bias}",
            "digit + bias",
            ["{bias:1,digit:4}", "{digit:5,bias:1}", "{bias:1,digit:6}"],
        ),
        ("(int,int)", "p", "p.0 + p.1", ["(4,1)", "(5,1)", "(6,1)"]),
        ("(int,int)", "(n,m)", "n + m", ["(4,1)", "(5,1)", "(6,1)"]),
    ] {
        let [a, b, c] = calls;
        let src = format!(
            r#"act feed:
    our push: {ty} -> int
my one ()=1
our h(f,x:[feed] _)=catch x:
    feed::push {pattern}, k -> h((\_ -> f () * 10 + {body}),k (f ()))
h(one,(feed::push {a})*10000+(feed::push {b})*100+(feed::push {c}))"#
        );
        check(&src, &[("h", H)]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 512).unwrap(), ["11656"]);
    }
}

#[test]
fn an_effectful_field_default_is_captured_once_per_answer() {
    let src = r#"act feed:
    our push: {digit:int,bias?:int} -> int
act tax:
    our pay: () -> int
my one ()=1
our h(f,x:[feed] _)=catch x:
    feed::push {digit,bias=tax::pay()}, k -> h((\_ -> f () * 10 + digit + bias),k (f ()))
our run n=h(one,(feed::push {bias:1,digit:n})*10000+(feed::push {digit:n+1,})*100+(feed::push {bias:1,digit:n+2}))
my outside(x:[tax] _)=catch x: tax::pay(), k -> outside(k 2) + outside(k 3)
outside (run 4)"#;
    check(
        src,
        &[
            ("h", "(() -> ['e] int) -> 'a [feed, 'r] -> ['e, 'r, tax] 'a"),
            ("run", "int -> [tax] int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 512).unwrap(), ["23315"]);
}

#[test]
fn resumed_arithmetic_reads_the_original_payload_under_both_permissions() {
    for (param, ty, expected) in [
        ("f", "int -> [feed] int", "293"),
        ("f: () -> [feed] int", "int -> int", "113"),
    ] {
        let src = format!(
            r#"act feed:
    our push: int -> int
    our more: () -> int
my one ()=1
my h({param},x:[feed] _)=catch x:
    feed::push n, k -> h((\_ -> f () + feed::more() + n),k (f ()))
    feed::more(), j -> h(f,j 7)
our run n=h(one,feed::push(n+1)*100+feed::push(n+2))
my out (x:[feed] _)=catch x: feed::more(), k -> out(k 40)+out(k 41)
out(run 4)"#
        );
        check(&src, &[("run", ty)]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 512).unwrap(), [expected]);
    }
}

#[test]
fn the_payload_need_not_be_numeric() {
    let src = r#"act feed:
    our push: str -> str
my start () = "X"
our h(f,x:[feed] _) = catch x:
    feed::push word,k -> h((\_ -> f () + word), k (f ()))
our run ()=h(start, feed::push("A")+feed::push("B")+feed::push("C"))
run ()"#;
    check(
        src,
        &[
            ("h", "(() -> ['e] str) -> 'a [feed, 'r] -> ['e, 'r] 'a"),
            ("run", "() -> str"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 512).unwrap(),
        [r#""XXAXAB""#]
    );
}
