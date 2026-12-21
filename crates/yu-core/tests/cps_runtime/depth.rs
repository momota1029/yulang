//! Depth is independent of the number of physical return addresses.
use super::*;
use yu_core::effect::nominal::syntax::script::RunError;

fn boundary(src: &str, limit: usize, expected: &str) {
    let (reference, program) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    if limit > 1 {
        assert!(matches!(
            reference.run_with_host(&mut Vec::new(), limit - 1, Host::Preview),
            Err(RunError::Timeout)
        ));
        assert_eq!(program.run(limit - 1), Err(RuntimeError::Depth));
        assert_eq!(program.observe(limit - 1).unwrap_err(), RuntimeError::Depth);
    }
    let mut output = Vec::new();
    reference
        .run_with_host(&mut output, limit, Host::Preview)
        .unwrap();
    assert_eq!(output, expected.as_bytes());
    assert_eq!(program.run(limit).unwrap(), output);
    assert_eq!(program.observe(limit).unwrap().0, output);
}

#[test]
fn a_tail_method_is_an_open_loop() {
    boundary(
        r#"role Step 'c 'k:
    type value
    our c.walk: 'k -> value
struct counter {n:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: p.walk (i - 1)
our go c i=c.walk i
say: go (counter {n:7}) 10000"#,
        1,
        "7\n",
    )
}

#[test]
fn the_non_tail_method_restores_its_budget() {
    boundary(
        r#"role Step 'c 'k:
    type value
    our c.walk: 'k -> value
struct counter {n:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: p.walk (i - 1) + 1
our go c i=c.walk i
say: go (counter {n:7}) 3"#,
        4,
        "10\n",
    )
}

#[test]
fn crossing_a_second_method_keeps_the_first_entry() {
    boundary(
        r#"role Step 'a 'b:
    type value
    our a.walk: 'b -> value
    our a.step: 'b -> value
struct counter {n:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: p.step (i - 1)
        our p.step i=if i == 0: p.n + 1 else: p.walk (i - 1)
our go c i=c.walk i
say: go (counter {n:7}) 13"#,
        7,
        "8\n",
    )
}

#[test]
fn a_projected_type_parameter_prevents_a_direct_jump() {
    boundary(
        "my f(x:'a,n:int):'a=if n==0: x else: f(x,n-1)\nsay: f([1,2],3)",
        5,
        "[1, 2]\n",
    )
}

#[test]
fn a_closed_case_has_its_own_entry() {
    boundary("say: case 3: x -> (case 2: x -> x)", 3, "2\n");
    boundary("say: case 3: x -> (case 2: y -> x+y)", 2, "5\n");
}

#[test]
fn completed_replies_leave_only_the_arithmetic_context() {
    boundary(
        r#"act p:
    our ask: int -> int
our h (a:[p] _) = catch a: p::ask n,k -> h (k 1 * n + 2)
say: h (p::ask 3 + p::ask 4)"#,
        1,
        "34\n",
    );
}

#[test]
fn a_handler_between_a_recursive_call_and_its_entry_does_not_hide_the_cost() {
    boundary(
        r#"act ask:
    our get: int -> int
our top(x:[ask] _) = catch x:
    ask::get v,k -> top (k 9)
    y -> y
our run(a:int, action:[ask] _) = catch action:
    ask::get x,k if a == 2 -> run(6,k 2)
    y -> y
our go n = if n == 0: ask::get 0 else: run(n, go(n - 1) * 10 + ask::get n)
say: top (go 2)"#,
        3,
        "299\n",
    );
}

#[test]
fn an_open_instance_does_not_change_a_closed_scalar_call_in_the_same_script() {
    boundary(
        r#"our inc x = x+1
our f n = if n<1: inc n else: f (n-1)
f 2.5
say: f 3
f (3/2)"#,
        6,
        "1\n",
    );
}

#[test]
fn invoking_the_previous_callback_keeps_each_pending_return() {
    boundary(
        r#"our go(n: int, f: () -> int): int =
    if n == 0: f() else: 100 + go(n-1, \() -> f()+1)
say: go(3, \() -> 7)"#,
        7,
        "310\n",
    );
}

#[test]
fn the_first_dispatch_opens_a_family_and_only_reentry_spends_another_level() {
    boundary(
        r#"act ask:
    our get: () -> int
my h (a:[ask] _) = catch a:
    ask::get(), k -> {my f=h(k 4); \x -> f x}
our run ()=h(({my n=ask::get()+ask::get()+ask::get(); \x -> [n] + x}),[3])
say: run()"#,
        3,
        "[12, 3]\n",
    );
}

#[test]
fn a_single_callback_site_can_also_select_a_nonrecursive_target() {
    boundary(
        include_str!("../../../../examples/playground/fair-bind.yu"),
        4,
        "[0]\n[10]\n[1]\n[20]\n[2]\n[11]\n[3]\n[30]\n",
    );
}

#[test]
fn calling_a_local_peer_via_a_lambda_spends_one_level_per_cycle() {
    boundary(
        r#"my run x = {
    my g n = if n == 0: x else: (\j -> h j) (n-1)
    my h n = if n == 0: x+1 else: g (n-1)
    g 7
}
say (run 10)"#,
        4,
        "11\n",
    );
    boundary(
        r#"my g n = if n == 0: 0 else: (\j -> 1 + g j) (n-1)
say: g 7"#,
        8,
        "7\n",
    );
}
