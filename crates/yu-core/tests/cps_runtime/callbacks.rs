//! §§5.1 and 5.4. The representation seen on return and visibility
//! of an operation are independent, including under multiple resumes.
use super::*;
use yu_core::effect::nominal::syntax::script::cps::Error;

#[path = "callbacks/boundaries.rs"]
mod boundaries;

#[test]
fn a_result_view_runs_after_each_reply() {
    check(
        r##"act ask:
    our get: () -> int
my f (g: () -> [ask] float) = g()
say: catch f (\_ -> ask::get()):
    ask::get(), k -> {say(k 1); k 2}"##,
        "1.0\n2.0\n",
    );
}

#[test]
fn a_computation_is_converted_on_each_return() {
    check(
        r##"act ask:
    our get: () -> int
my f (x: [ask] float) = x
say: catch f (ask::get()):
    ask::get(), k -> {say(k 1); k 2}"##,
        "1.0\n2.0\n",
    );
}

#[test]
fn a_skipped_argument_never_constructs_its_converted_tuple() {
    check(
        r##"our force (x:[_] (_,float)) = x
our skip (x:[_] (_,float)) = 0
say: skip {say 7; (true,1)}
say: force {say 8; (true,1)}"##,
        "0\n8\n(true, 1.0)\n",
    );
}

#[test]
fn partial_lambdas_preserve_computing_parameters() {
    check(
        r##"my f = \x (arg: [_] _) () y -> {arg; (x,y)}
my g = f 1 (say 2)
say 3
say: g () true"##,
        "3\n2\n(1, true)\n",
    );
}

#[test]
fn a_callback_is_converted_when_invoked_in_an_operation_arm() {
    check(
        r##"act read:
    our sample: (float -> [] float) -> float
my handle(a:[read] _) = catch a:
    read::sample f, k -> {say (f 3); k 3.0}
say: handle (read::sample (\x -> 2))"##,
        "2.0\n3.0\n",
    );
}

#[test]
fn a_stored_function_can_suspend_through_its_result_view() {
    check(
        r##"act ask:
    our get: () -> int
struct task { job: () -> [ask] float }
my job () = ask::get()
my f (t:task) = catch t.job():
    ask::get(), k -> {say(k 1); k 2}
say: catch f (task {job:job}):
    ask::get(), k -> k 3"##,
        "1.0\n2.0\n",
    );
}

#[test]
fn a_constructor_carries_the_arrow_conversion_and_the_grant() {
    check(
        r##"act ask:
    our get: () -> int
enum task = defer (() -> [ask] float)
my local (p:task) = case p:
    task::defer f -> catch f():
        ask::get(), k -> k 2
my read() = ask::get()
say: catch (local (task::defer read)):
    ask::get(), k -> k 1"##,
        "2.0\n",
    );
}

#[test]
fn a_positional_callback_keeps_its_grant_and_value_conversion() {
    let src = r#"act ask:
    our get: () -> int
enum task = defer int (() -> [ask] int)
my local (p:task) = case p:
    task::defer a f -> catch a + f():
        ask::get(), k -> k 2
my read() = ask::get()
say: catch (local (task::defer 8 read)):
    ask::get(), k -> k 1"#;
    check(src, "10\n");
    let float = src.replace("-> [ask] int", "-> [ask] float");
    check(&float, "10.0\n");
    check(
        &float.replace(
            "say: catch (local (task::defer 8 read))",
            "my wrap f = local (task::defer 8 f)\nsay: catch (wrap read)",
        ),
        "9.0\n",
    );
}

#[test]
fn partially_applying_a_constructor_preserves_both_callback_positions() {
    let src = r#"act ask:
    our get: () -> int
act peek:
    our get: () -> int
my read()=ask::get()
my look()=peek::get()
enum task = defer (() -> [ask] int, int, (() -> [peek] int))
my run (p:task)=case p:
    task::defer f _ g -> catch f():
        ask::get(), k -> k 7
my a = task::defer read 8
say: catch (run (a look)):
    ask::get(), k -> k 2
    peek::get(), k -> k 3"#;
    check(src, "7\n");
    let second = src.replace("catch f()", "catch g()");
    check(&second, "3\n");
    check(
        &second.replace("        ask::get(),", "        peek::get(),"),
        "7\n",
    );
}

#[test]
fn an_explicit_row_never_cancels_an_earlier_protection() {
    check(
        r##"act ask:
    our get: () -> int
struct task 'e {run: () -> [ask,'e] int}
my source () = ask::get()
our inside (t:task 'e) = catch t.run(): ask::get(), k -> 1
our relay f = inside (task {run:f})
say: catch relay source: ask::get(), k -> k 2"##,
        "2\n",
    );
}

#[test]
fn each_field_grants_only_its_own_named_row() {
    let src = r#"act ask:
    our get: () -> int
struct task 'e {job: () -> [ask] int, other: () -> ['e] int}
my source () = ask::get()
our inside (t:task 'e) = catch t.other(): ask::get(), k -> 1
say: catch inside (task {other:source, job:source}): ask::get(), k -> k 2"#;
    check(src, "2\n");
    check(&src.replace("t.other()", "t.job()"), "1\n");
}

#[test]
fn the_sender_must_meet_the_declared_effect_bound_even_if_skipped() {
    let src = r#"act ask:
    our get: () -> int
act read:
    our sample: (() -> [] int) -> int
say: catch read::sample ask::get:
    read::sample _, k -> k 1"#;
    assert!(
        matches!(Prelude::standard().unwrap().compile_cps_at(src.into(),None),
Err(Error::Script(d)) if d.cause == yu_core::effect::nominal::syntax::Cause::UndeclaredEffect("ask".into()))
    );
}

#[test]
fn local_recursive_definitions_keep_each_activation_separate() {
    check(
        r#"my build a b = {
    my f n = if n == 0: a else: g(n-1)
    my g n = if n == 0: b else: f(n-1)
    \x -> f x
}
my one = build 1 2
my two = build 3 4
say (one 4, two 3, one 1, two 4)"#,
        "(1, 4, 2, 3)\n",
    );
}

#[test]
fn the_saved_local_group_keeps_the_slots_of_both_members() {
    let stats = check(
        r#"act pick:
    our choose: () -> bool
my run a b = {
    my left n = if n == 0: a else: right(n-1)
    my right n = if n == 0: b else: left(n-1)
    if pick::choose(): left 4 else: left 3
}
say: catch run 2 8: pick::choose(), k -> k true + k false"#,
        "10\n",
    );
    assert_eq!(stats.resumes, 2);
    assert_eq!(stats.closures, 1);
}

#[test]
fn a_consumer_can_handle_its_actual_through_a_callback() {
    // Each annotation controls its own parent. Calling the supplied
    // consumer does not make its handler part of the forwarding lambda.
    check(
        r#"act ask:
    our get: () -> int
act log:
    our get: () -> int
our run(a:int,b:int,x:[_] _) = catch x:
    ask::get(), k -> run(a,b,k a)
    log::get(), k -> run(a,b,k b)
    v -> v
my expose (f: _ -> [_] _) = run(30,40,f 0)
my read i = ask::get() * 100 + log::get()
my both (q: _ -> [_] _) = q expose
my left (q: _ -> [ask] _) = q expose
my neither q = q expose
say: run(7,8,both (\x -> x read))
say: run(7,8,left (\x -> x read))
say: run(7,8,neither (\x -> x read))"#,
        "3040\n3008\n708\n",
    );
}

#[test]
fn protected_actuals_survive_both_forms_of_deferred_application() {
    check(
        r#"act ask:
    our get: () -> int
my outer(x:[_] _) = catch x: ask::get(), k -> k 7
my inner(x:[_] _) = catch x: ask::get(), k -> k 30
my read x = ask::get()
my comp f (g: _ -> [_] _) x = f (g x)
my partial f g = comp f g
my eta f g = \x -> comp f g x
my wait (a:[_] _) f = f a
my later f h x = f (h x)
my id x = x
my allow f (g: _ -> [_] _) = comp f g
say: outer (partial inner read 1)
say: outer (eta inner read 1)
say: outer (later wait read 1 inner)
say: outer (allow inner read 1)
say: outer (comp inner (id read) 1)"#,
        "7\n7\n7\n30\n30\n",
    );
}

#[test]
fn returning_a_parameter_and_closing_over_it_have_different_owners() {
    check(
        r#"act ask:
    our get: () -> int
my outer(x:[_] _) = catch x: ask::get(), k -> k 7
my inner(x:[_] _) = catch x: ask::get(), k -> k 30
my read x = ask::get()
my direct g = (\(h: _ -> [_] _) -> inner (h 1), g)
my captured g = (\(h: _ -> [_] _) -> inner (h 1), \i -> g i)
my (run, value) = direct read
my (first, same) = captured read
my (second, other) = captured read
say: outer (run value)
say: outer (first same)
say: outer (first other)
say: outer (second other)"#,
        "30\n7\n30\n7\n",
    );
}

#[test]
fn calling_a_field_does_not_capture_the_record_receivers_permissions() {
    check(
        r#"act ask:
    our get: () -> int
act log:
    our get: () -> int
our run(a:int,b:int,x:[_] _) = catch x:
    ask::get(), k -> run(a,b,k a)
    log::get(), k -> run(a,b,k b)
    v -> v
our expose (f: _ -> [_] _) = run(30,40,f 0)
our read i = ask::get() * 100 + log::get()
my deliver n b = b read
my make n = deliver n
my h r = r.f 0
my inside r = r.f 0 expose
my late r = (r.f 0)
say: run(7,8,(h {f:make,}) expose)
say: run(7,8,inside {f:make,})
say: run(7,8,(late {f:\j -> deliver j,}) expose)
say: run(7,8,(h {f:\j -> (\b -> b read),}) expose)"#,
        "3040\n708\n3040\n3040\n",
    );
}
