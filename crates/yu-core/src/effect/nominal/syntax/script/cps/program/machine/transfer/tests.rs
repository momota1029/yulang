use super::*;

fn check(src: &str, answer: &str, direct: usize) {
    use crate::effect::nominal::syntax::script::RunTarget;
    Prelude::standard()
        .unwrap()
        .run_selected(src.into(), None, false, true, |target| {
            let RunTarget::Registers(p) = target else {
                panic!("expected registers")
            };
            let mut report = Report::default();
            let result = execute::<false>(&p.0, 1024, &mut report, None).unwrap();
            assert_eq!(result, answer.as_bytes(), "{src}");
            let (traced, _) = p.observe(1024).unwrap();
            assert_eq!(traced, result);
            assert_eq!(report.in_place, direct, "{src}");
            for depth in [1, 3, 12] {
                let short = execute::<false>(&p.0, depth, &mut Report::default(), None);
                let observed = p.observe(depth).map(|x| x.0);
                assert_eq!(short, observed, "depth {depth} {src}");
            }
            Ok(Vec::new())
        })
        .unwrap();
}

#[test]
fn immediate_responses_stay_in_the_active_numeric_window() {
    check(
        r#"act st:
    our get: () -> int
    our put: int -> ()
my state(x: [st] _, s) = catch x:
    st::get(), k -> state(k s, s)
    st::put v, k -> state(k (), v)
    v -> v
my down () =
    my i = st::get()
    if i == 0: i
    else:
        st::put(i-1)
        down()
say: state(down(), 128)"#,
        "0\n",
        257,
    );
    check(
        r#"act step:
    our next: () -> int
my run (action: [step] _) s = catch action:
    step::next(), k -> run (k s) (s+1)
    v -> v+s
my loop n = if n == 0: 0 else: step::next() + loop(n-1)
say: run (loop 23) 1"#,
        "300\n",
        23,
    );
    check(
        r#"act step:
    our next: () -> int
my run (action: [step] _) a b = catch action:
    step::next(), k -> run (k (a-b)) b (a+1)
    v -> v+a*b
my sum n = if n == 0: 0 else: step::next()+sum(n-1)
say: run (sum 3) 2 10"#,
        "35\n",
        3,
    );
}

#[test]
fn a_large_response_retries_only_the_uncommitted_request() {
    check(
        r#"act step:
    our next: () -> int
my run (action: [step] _) s = catch action:
    step::next(), k -> run (k s) (s+1)
    v -> v+s
my loop n =
    my x = step::next()
    if n == 0: x
    else: loop(n-1)
say: run (loop 3) 9223372036854775806"#,
        "18446744073709551619\n",
        2,
    );
}

#[test]
fn an_outer_choice_replays_only_the_saved_suffix() {
    check(
        r#"act step:
    our next: () -> int
act ask:
    our load: () -> int
my run (action: [step] _) s = catch action:
    step::next(), k -> run (k s) (s+1)
    v -> v+s
my work n =
    my x=step::next()
    if n == 0: x
    else: x + ask::load() + work(n-1)
my outside (x:[ask] _) = catch x:
    ask::load(), k -> outside(k 10) + outside(k 20)
    v -> v
say: outside: run (work 1) 1"#,
        "42\n",
        3,
    );
    check(
        r#"act dice:
    our side: () -> bool
my both(x:[dice] _) = catch x:
    dice::side(), k -> both(k true)+both(k false)
my loop n = if n == 0: 1 else if dice::side(): loop(n-1) else: loop(n-1)
say: both: loop 3"#,
        "8\n",
        0,
    );
}
