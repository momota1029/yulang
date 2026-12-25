#![cfg(feature = "syntax")]
//! §§5.3–5.5. Crossing a bare resumption preserves each send's boundary.
use yu_core::effect::nominal::syntax::Prelude;

#[path = "script_resumed_hygiene/activation.rs"]
mod activation;

fn check(src: &str, expected: &str) {
    let mut output = Vec::new();
    Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .run(&mut output, 512)
        .unwrap();
    assert_eq!(
        String::from_utf8(output).unwrap(),
        format!("{expected}\n"),
        "{src}"
    );
}

const ASK: &str = "act ask:\n    our get: () -> int\n";

fn deep(body: &str, expected: &str) {
    check(
        &format!(
            r#"{ASK}{body}
our deep(x: [_] _) = catch x:
    ask::get(), k -> deep (k 5)
say (deep (g (\i -> ask::get() * 100)))"#
        ),
        expected,
    );
}

#[test]
fn origins_are_distinct_even_for_the_same_operation_in_one_suffix() {
    let body = "our g h = catch (ask::get() + h 0):
    ask::get(), k -> catch (k 1):
        ask::get(), k2 -> k2 1000";
    deep(body, "501");
    deep(&body.replace("h 0", "h 0 + ask::get()"), "1501");
    deep(&body.replace("g h", "g (h: _ -> [_] _)"), "100001");
    deep(&body.replace("k 1", "k 1 + k 2"), "1003");
}

#[test]
fn escaped_and_nested_resumers_preserve_the_original_boundary() {
    deep(
        r"our grab(x: [_] int) = catch x:
    ask::get(), k -> k
    v -> \_ -> v
our fire (k: _ -> [_] _) = catch (k 1): ask::get(), j -> j 1000
our g h =
    my k = grab (ask::get() + h 0)
    fire k",
        "501",
    );
    deep(
        "our w(x: [_] _) = catch x: ask::get(), k -> k 1000
our g h = catch (ask::get() + h 0):
    ask::get(), k -> w (w (w (k 1)))",
        "501",
    );
    deep(
        "our lb(x: [_] _) = catch x:
    ask::get(), k -> lb (k 1000)
our la(x: [_] _) = catch x:
    ask::get(), k -> lb (k 1)
our g h = la (ask::get() + h 0)",
        "501",
    );
    deep(
        "our lp(x: [_] _, n) = catch x:
    ask::get(), k -> lp (k n) 1000
our g h = lp (ask::get() + h 0) 1",
        "501",
    );
}

#[test]
fn even_a_delimiter_for_a_different_family_preserves_protection() {
    check(
        &format!(
            r"{ASK}pub act esc 'a:
    pub ret: 'a -> never
    pub run(x: [_] 'a): 'a = catch x:
        ret a, _ -> a
        a -> a
our g h = catch (ask::get() + h 0):
    ask::get(), k -> (esc::run (k 1)) + 1000
say (esc::run (catch (g (\i -> esc::ret 77)): ask::get(), k -> k 5))"
        ),
        "77",
    );
    check(
        &format!(
            r#"{ASK}our g h = catch (ask::get() + h 0):
    ask::get(), k ->
        for z in [10, 20]:
            k 1
        1000
for x in [1, 2, 3]:
    say x
    say (g (\i -> last))
say "end""#
        ),
        "1\nend",
    );
}

#[test]
fn protected_payload_does_not_constrain_the_resumers_arm() {
    for value in ["42", r#""zz""#] {
        check(
            &format!(
                r#"act put 'a:
    our send: 'a -> int
our excl(s: str) = s + "!"
our g h = catch (put::send "a" + h 0):
    put::send s, k -> catch (k 1):
        put::send s2, k2 -> excl s2
        v -> "none"
    v -> "none0"
our deep(x: [_] _) = catch x:
    put::send n, k -> deep (k 7)
say (deep (g (\i -> put::send {value})))"#
            ),
            "none",
        );
    }
}

#[test]
fn returned_code_sees_the_callers_new_delimiters_but_keeps_its_own_boundary() {
    for build in [
        r"our build f = \x -> x + f()",
        "our build f x = x + f()",
        "our build f =
    my add x = x + f()
    add",
        r"our build f = \x -> x + (catch f(): ask::get(), k -> k 1000)",
    ] {
        check(
            &format!(
                r"{ASK}{build}
my inc = build (\() -> ask::get())
say (catch (inc 2): ask::get(), k -> k 7)
say (catch (inc 2): ask::get(), k -> k 8)
say (catch ((build (\() -> ask::get())) 2): ask::get(), k -> k 7)"
            ),
            "9\n10\n9",
        );
    }
    check(
        r"our compose f g = \x -> f (g x)
my stop = compose (\x -> return x) (\x -> x)
say: sub:
    stop 1
    2",
        "1",
    );
    check(
        &format!(
            r"{ASK}our compose f g = \x -> f (g x)
my inc = compose (\x -> x + ask::get()) (\x -> x * 2)
say (catch (inc 1): ask::get(), k -> k 7)"
        ),
        "9",
    );
}

#[test]
fn resuming_inside_a_callback_keeps_the_senders_original_handler() {
    for (middle, body, expected) in [
        (
            "",
            "(catch (ask::get() + f 0): ask::get(), k -> k 5)",
            "10055",
        ),
        ("", "f 0", "10050"),
        (
            "our mine h = catch (ask::get() + h 0):
    ask::get(), k -> catch (k 5):
        ask::get(), k2 -> k2 50000",
            "mine f",
            "10055",
        ),
        (
            "our rec n f = if n == 0: f 0 else:
    catch (ask::get() - 77 + rec (n - 1) f): ask::get(), k -> k 77",
            "rec 1 f + 1",
            "10051",
        ),
    ] {
        check(
            &format!(
                r"{ASK}our deep(x: [_] _) = catch x:
    ask::get(), k -> deep (k 5)
our g h = catch (h (\j -> ask::get() * 10)):
    ask::get(), k -> k 1000
{middle}
say (deep (g (\f -> {body} + ask::get() * 10)))"
            ),
            expected,
        );
    }
}

const SAVE: &str = r"our g h = catch (ask::get() + h 0):
    ask::get(), k -> k
    v -> \_ -> v
";

#[test]
fn one_and_two_sends_have_the_same_type_but_different_shallow_suffixes() {
    use yu_core::effect::nominal::syntax::Cause;
    // OrderedCapture.row_only_iff. A once-resuming handler must allow
    // either implementation of read, even when the first runs closed.
    let src = |extra: &str| {
        format!(
            r"{ASK}{SAVE}our read (x:int):int = ask::get() * 100{extra}
our user() =
    my k = g read
    catch (k 1): ask::get(), k2 -> k2 5"
        )
    };
    let once = src("");
    let twice = src(" + ask::get()");
    let prelude = Prelude::standard().unwrap();
    let types = |s: &str| prelude.inspect_script(s.into()).unwrap().1;
    let signature = types(&once);
    assert_eq!(signature, types(&twice));
    for (name, expected) in [("read", "int -> [ask] int"), ("user", "() -> [ask] int")] {
        assert_eq!(
            signature
                .iter()
                .find(|(k, _)| k == name)
                .unwrap()
                .1
                .as_deref(),
            Some(expected)
        );
    }
    check(&format!("{once}\nsay user()"), "501");
    let error = prelude
        .compile_script(format!("{twice}\nsay user()").into())
        .err()
        .unwrap();
    assert!(matches!(error.cause, Cause::Unhandled(_)), "{error:?}");
    check(
        &format!("{twice}\nsay (catch user(): ask::get(), k -> k 7)"),
        "508",
    );
}

#[test]
fn handlers_around_returned_continuations_belong_to_the_caller() {
    for (wrapper, expected) in [
        ("say user()", "701"),
        (
            "our deep(x: [_] _) = catch x: ask::get(), k -> deep (k 5)\nsay (deep user())",
            "701",
        ),
    ] {
        check(
            &format!(
                r"{ASK}{SAVE}our user() =
    my k = g (\i -> ask::get() * 100)
    catch (k 1): ask::get(), k2 -> k2 7
{wrapper}"
            ),
            expected,
        );
    }
    check(
        &format!(
            r"{ASK}{SAVE}pub act esc 'a:
    pub ret: 'a -> never
    pub run(x: [_] 'a): 'a = catch x:
        ret a, _ -> a
        a -> a
our user() =
    my k = g (\i -> esc::ret 77)
    esc::run (k 1)
say (esc::run (user() + 1000))"
        ),
        "1077",
    );
}

#[test]
fn two_protected_sends_in_one_saved_suffix_cross_different_boundaries() {
    // The wrapper is inside g but outside grab. It sees j, never h.
    deep(
        r"our grab h j = catch (ask::get() + h 0 + j 0):
    ask::get(), k -> k
    v -> \_ -> v
our g h =
    my k = grab h (\i -> ask::get() * 10)
    catch (k 1): ask::get(), k2 -> k2 7",
        "571",
    );
}

#[test]
fn shared_code_uses_the_protection_of_each_invocation() {
    check(
        &format!(
            r"{ASK}{SAVE}our read (x: 'a): int = ask::get() * 100
our deep(x: [_] _) = catch x: ask::get(), k -> deep (k 5)
our user() =
    my k = g read
    catch (k 1): ask::get(), k2 -> k2 7
say (deep user())"
        ),
        "701",
    );
}

#[test]
fn every_invocation_of_a_returned_suffix_needs_a_handler() {
    use yu_core::effect::nominal::syntax::Cause;
    let source = format!(
        r"{ASK}{SAVE}my k = g (\i -> ask::get() * 100)
say (catch (k 1): ask::get(), k2 -> k2 7)
"
    );
    check(
        &format!("{source}say (catch (k 2): ask::get(), k2 -> k2 8)"),
        "701\n802",
    );
    for program in [
        format!("{source}say (k 2)"),
        source.replace("say (catch (k 1): ask::get(), k2 -> k2 7)", "say 1"),
    ] {
        let error = Prelude::standard()
            .unwrap()
            .compile_script(program.into())
            .err()
            .unwrap();
        assert!(matches!(error.cause, Cause::Unhandled(_)), "{error:?}");
    }
}

#[test]
fn returning_a_captured_parameter_releases_only_the_boundaries_left_by_that_call() {
    for (delay, value) in [
        ("our delay f x = f", "delay f 1"),
        (r"our delay f = \x -> f", "delay f 1"),
        (
            "our delay f =\n    my nested x = f\n    nested",
            "delay f 1",
        ),
        (r"our delay f = \x -> {call:f,}", "(delay f 1).call"),
    ] {
        check(
            &format!(
                r"{ASK}{delay}
our read x = ask::get()
our expose (f: _ -> [_] _) = catch (f 0): ask::get(), k -> 30
our inside f = expose ({value})
our deep(x: [_] _) = catch x: ask::get(), k -> deep (k 7)
my f = read
say (expose ({value}))
say (deep (inside f))"
            ),
            "30\n7",
        );
    }
}

#[test]
fn two_fields_returned_together_retain_different_caller_windows() {
    // Each field carries the same function. Only h came from outside inner.
    check(
        &format!(
            r"{ASK}our read x = ask::get()
our pair f g = {{a:f, b:g}}
our expose (f: _ -> [_] _) = catch (f 0): ask::get(), k -> k 30
our inner h =
    my m = pair read
    my r = m h
    expose r.a * 100 + expose r.b
our deep(x: [_] _) = catch x: ask::get(), k -> deep (k 7)
say (deep (inner read))"
        ),
        "3007",
    );
}

#[test]
fn a_callback_protects_returned_functions_but_pays_back_its_argument() {
    for (definition, expected) in [
        (r"\x -> read", "7"),
        (r"\x -> \i -> ask::get()", "7"),
        (r"delay read", "7"),
        (r"\x -> x", "30"),
        (r"\x -> \i -> x i", "30"),
        (r"\x -> \i -> x i + ask::get()", "37"),
        (r"second read", "30"),
    ] {
        check(
            &format!(
                r"{ASK}our read i = ask::get()
our delay f x = f
our second f x = x
our expose (f: _ -> [_] _) = catch (f 0): ask::get(), k -> k 30
our hidden q = expose (q read)
our deep(x: [_] _) = catch x: ask::get(), k -> deep (k 7)
say (deep (hidden ({definition})))"
            ),
            expected,
        );
    }
}

#[test]
fn a_returned_record_can_carry_both_directions_of_the_same_boundary() {
    check(
        &format!(
            r"{ASK}our read i = ask::get()
our expose (f: _ -> [_] _) = catch (f 0): ask::get(), k -> k 30
our hidden q =
    my r = q read
    expose r.a * 100 + expose r.b
our deep(x: [_] _) = catch x: ask::get(), k -> deep (k 7)
say (deep (hidden (\x -> {{a:\i -> x i, b:read}})))"
        ),
        "3007",
    );
}

#[test]
fn only_a_grant_on_every_active_boundary_exposes_the_produced_code() {
    check(
        &format!(
            r"{ASK}our read i = ask::get()
our delay f x = f
our expose (f: _ -> [_] _) = catch (f 0): ask::get(), k -> k 30
our hidden q = expose (q 1)
act other:
    our get: () -> int
our granted (q: _ -> [_] _) = expose (q 1)
our named (q: _ -> [ask] _) = expose (q 1)
our unnamed (q: _ -> [other] _) = expose (q 1)
our relay q = named q
our deep(x: [_] _) = catch x: ask::get(), k -> deep (k 7)
say (deep (hidden (delay read)))
say (deep (relay (delay read)))
say (granted (delay read))
say (named (delay read))
say (deep (unnamed (delay read)))"
        ),
        "7\n7\n30\n30\n7",
    );
}

#[test]
fn a_callback_argument_of_an_inverse_callback_is_guarded_again() {
    for (param, expected) in [
        ("q", "708"),
        ("(q: _ -> [ask] _)", "3008"),
        ("(q: _ -> [log] _)", "740"),
        ("(q: _ -> [ask,log] _)", "3040"),
        ("(q: _ -> [_] _)", "3040"),
    ] {
        check(
            &format!(
                r"{ASK}act log:
    our get: () -> int
our run(a:int,b:int,x:[_] _) = catch x:
    ask::get(), k -> run(a,b,k a)
    log::get(), k -> run(a,b,k b)
    v -> v
our expose (f: _ -> [_] _) = run(30,40,f 0)
our read i = ask::get() * 100 + log::get()
our h {param} = q expose
our user() = h (\x -> x read)
say (run(7,8,user()))"
            ),
            expected,
        );
    }
}

#[test]
fn inverse_returns_and_separate_callbacks_can_repay_nested_crossings() {
    for (path, expected) in [
        (
            r"our h q = expose (q (\i -> read))
our user() = h (\x -> x 0)",
            "30",
        ),
        (
            r"our wrap q = \x -> q x
our h q = expose (q read)
our user() = h (wrap (\x -> \i -> x i))",
            "30",
        ),
        (
            r"our wrap q = \x -> q (\j -> x j)
our h q = expose (q read)
our p q = h (wrap q)
our user() = p (\x -> \i -> x i)",
            "30",
        ),
        (
            r"our wrap q = \x -> q (\j -> x j)
our h q f = expose (q f)
our p q = h (wrap q) read
our user() = p (\x -> \i -> x i)",
            "7",
        ),
        // The second request runs after the shallow handler has resumed.
        (
            r"our h q = expose (q (\i -> read))
our user() = h (\x -> \i -> x 0 i + x 1 i)",
            "37",
        ),
    ] {
        check(
            &format!(
                r"{ASK}our outer(x:[_] _) = catch x: ask::get(), k -> outer (k 7)
our expose (f: _ -> [_] _) = catch (f 0): ask::get(), k -> k 30
our read i = ask::get()
{path}
say (outer user())"
            ),
            expected,
        );
    }
}

#[test]
fn a_declared_handler_protects_the_rest_of_its_action() {
    let program = |run: &str, call: &str| {
        format!(
            r"act amb:
    our pick: int -> int
act out:
    our tick: int -> int
my prog u =
    my a = amb::pick 2
    out::tick a
{run}
my top(c: [out] _) = catch c:
    out::tick t, q -> top(q (t+1))
    v -> v
say ({call})"
        )
    };
    let arms = "    amb::pick n, k -> catch k 1:
        out::tick t, q -> 1000 + t
        v -> v
    v -> v";
    for (head, call, expected) in [
        ("my run(c: [amb] _)", "top(run(prog ()))", "2"),
        ("my run(c: [amb] _)", "top(prog () | run)", "2"),
        ("my run(z, c: [amb] _)", "top(run(1, prog ()))", "2"),
        ("my run(f, c: [amb] _)", r"top(run(\x -> x, prog ()))", "2"),
        // Both rows let the inner handler see the request.
        ("my run(c: [amb, out] _)", "top(run(prog ()))", "1001"),
        ("my run(c: [_] _)", "top(run(prog ()))", "1001"),
    ] {
        check(
            &program(&format!("{head} = catch c:\n{arms}"), call),
            expected,
        );
    }
    // Past its own boundary the caller sees its request again.
    let grab = r"my grab(c: [amb] _) = catch c:
    amb::pick n, k -> k
    v -> \_ -> v";
    let resume = "top(catch (grab(prog ())) 1:\n    out::tick t, q -> 1000 + t\n    v -> v)";
    check(&program(grab, resume), "1001");
    // The reply crosses the parameter of the handler installed again.
    let reply = "my run(c: [amb] _) = catch c:
    amb::pick n, k -> if n == 2: run(k (amb::pick 5 + out::tick 10)) else:
        catch k 1:
            out::tick t, q -> 1000 + t
            v -> v
    v -> v";
    check(&program(reply, "top(run(prog ()))"), "13");
}

fn reinstalled(run: &str) -> String {
    format!(
        r"act amb:
    our pick: int -> int
act out:
    our tick: int -> int
my guard(f: () -> [amb] _) = catch f ():
    out::tick t, q -> 5000
    v -> v
my prog u =
    my a = amb::pick 2
    out::tick a
{run}
my top(c: [out] _) = catch c:
    out::tick t, q -> top(q (t+1))
    v -> v
say (top(run(prog ())))"
    )
}

#[test]
fn a_reinstalled_handler_protects_the_rest_of_its_action() {
    let around = |row: &str, call: &str| {
        reinstalled(&format!(
            r"my run(c: {row} _) = catch c:
    amb::pick n, k -> catch {call}:
        out::tick t, q -> 1000 + t
        v -> v
    v -> v"
        ))
    };
    check(&around("[amb]", "run(k 1)"), "2");
    check(&around("[amb]", "run((k 1) * 2)"), "4");
    // The inner delimiter returns before the outer one is searched.
    check(&around("[amb]", "(catch run(k 1): v -> v + 3)"), "5");
    check(&around("[amb, out]", "run(k 1)"), "1001");
    check(&around("[_]", "run(k 1)"), "1001");
}

#[test]
fn a_reply_is_work_of_the_arm_outside_its_own_reinstallation() {
    let first = |call: &str, rest: &str| {
        reinstalled(&format!(
            r"my run(c: [amb] _) = catch c:
    amb::pick n, k ->
        if n == 2:
            {call}
        else:
            {rest}
    v -> v"
        ))
    };
    let caught = |e: &str| {
        format!("catch {e}:\n                out::tick t, q -> 1000 + t\n                v -> v")
    };
    let reply = "run(k (amb::pick 5 + out::tick 10))";
    // The arm that wrote the reply sees its request. The arm of the new
    // handler, which receives the reply as part of its action, does not.
    for rest in ["run(k 1)", "k 1"] {
        check(&first(&caught(reply), rest), "1010");
    }
    for rest in ["run(k 1)", "k 1"] {
        check(&first(reply, &caught(rest)), "13");
    }
    check(&first(&caught("run(k (out::tick 10))"), "k 1"), "1010");
}

#[test]
fn a_callback_restricts_the_entire_reinstalled_call() {
    // Neither the arms of run nor the reply belong to the row of k.
    let program = |arm: &str, value: &str| {
        reinstalled(&format!(
            "my run(c: [amb] _) = catch c:\n    amb::pick n, k -> {arm}\n    v -> {value}"
        ))
    };
    check(&program(r"guard(\() -> run(k 1))", "v + out::tick 5"), "8");
    check(
        &program(
            r"if n == 7: k 1 else: guard(\() -> run(k (amb::pick 7 + out::tick 5)))",
            "v",
        ),
        "8",
    );
    // A delimiter inside the same callback still sees the reply.
    check(
        &program(
            r"if n == 7: k 1 else: guard(\() -> (catch run(k (amb::pick 7 + out::tick 5)):
        out::tick t, q -> 1000 + t
        v -> v))",
            "v",
        ),
        "1005",
    );
}
