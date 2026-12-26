//! §5.2–5.5. Compare the open scheme before specialization with
//! the behavior of the ordinary VM on concrete requests.
use super::*;

const OPS: &str = "act ask:
    our choose: bool -> int
    our other: () -> int
act log:
    our guard: bool -> bool
    our mark: int -> int
";

#[test]
fn a_reinstalled_handler_can_return_even_if_the_action_never_does() {
    let src = "act ticks:
    pub ask: int -> int
our loop x = loop (ticks::ask x)
our observe (a: [ticks] _) = catch a:
    ticks::ask v, k -> if v < 7: observe (k (v + 1)) else: v
observe (loop 2)";
    check(
        src,
        &[
            ("loop", "int -> [ticks] never"),
            ("observe", "'a [ticks, 'r] -> ['r] ('a | int)"),
        ],
    );
    for (result, expected) in [
        ("v", "7"),
        ("()", "()"),
        ("[v]", "[7]"),
        ("(v, v)", "(7, 7)"),
    ] {
        let program = src.replace("else: v", &format!("else: {result}"));
        assert_eq!(
            compile(&program).run(&mut Vec::new(), 128).unwrap(),
            [expected]
        );
    }
    // The five suspended additions run on the way back out.
    let add = src.replace(")) else:", ")) + 1 else:");
    assert_eq!(compile(&add).run(&mut Vec::new(), 128).unwrap(), ["12"]);
}

#[test]
fn recursive_handlers_keep_the_raw_continuation_and_reinstall_only_explicitly() {
    let src = "act ask:
    our get: () -> int
our once (x:[ask] _) = catch x:
    ask::get(), k -> k 7
our loop (x:[ask] _) = catch x:
    ask::get(), k -> loop (k 7)
our a () = once (ask::get() + ask::get())
our b () = loop (ask::get() + ask::get())
catch a(): ask::get(), k -> k 2
b()";
    let reinstalled = "'a [ask, 'r] -> ['r] 'a";
    check(
        src,
        &[
            ("once", "'a ['r[ask]] -> ['r] 'a"),
            ("loop", reinstalled),
            ("a", "() -> [ask] int"),
            ("b", "() -> int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["9", "14"]);

    // Both continuations feed the same recursive input, independently.
    let src = "act ask:
    our get: () -> int
our loop (x:[ask] _) = catch x:
    ask::get(), k -> ({my _ = loop (k 7); loop (k 3)})
our test () = loop (ask::get() + ask::get())
test()";
    check(src, &[("loop", reinstalled), ("test", "() -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["6"]);
}

#[test]
fn reopening_a_recursive_handler_preserves_other_keys_and_protected_requests() {
    let src = r#"act ask:
    our get: () -> int
    our post: () -> int
our loop (x:[ask] _) = catch x:
    ask::get(), k -> loop (k 7)
our wrap () = loop (ask::get() + ask::get())
our post () = loop (ask::get() + ask::post())
our hidden f = loop (f())
our direct () = hidden (\x -> ask::get())
our visible (f: _ -> [ask] _) = loop (f())
our seen () = visible (\x -> ask::get())
wrap()
catch post(): ask::post(), k -> k 3
catch direct(): ask::get(), k -> k 9
seen()"#;
    check(
        src,
        &[
            ("loop", "'a ['r[ask]] -> ['r] 'a"),
            ("wrap", "() -> int"),
            ("post", "() -> [ask] int"),
            ("hidden", "(() -> ['e] 'a) -> ['e] 'a"),
            ("direct", "() -> [ask] int"),
            ("visible", "(() -> ['e[ask]] 'a) -> ['e] 'a"),
            ("seen", "() -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["14", "10", "9", "7"]
    );
    for name in ["direct", "post", "seen"] {
        let bad = src.replace(&format!("{name} () ="), &format!("{name} () : [] int ="));
        let e = Prelude::standard()
            .unwrap()
            .compile_script(bad.clone().into())
            .err()
            .unwrap();
        assert_eq!(e.cause, Cause::InconsistentTypes);
        assert_eq!(&bad[e.range], "[]");
    }
}

#[test]
fn operation_coverage_is_per_arm_and_normal_coverage_is_collective() {
    let src = &format!(
        "{OPS}our part x = catch ask::choose x:
    ask::choose true, k -> 1
our both x = catch ask::choose x:
    ask::choose true, k -> 1
    ask::choose false, k -> 2
our full x = catch ask::choose x:
    ask::choose true, k -> 1
    ask::choose _, k -> 2
our guard x = catch ask::choose x:
    ask::choose y, k if y -> 1
    ask::choose _, k -> 2
our echo x = catch ask::choose x:
    ask::choose y, k if log::guard y -> 1
our val x = catch (if x: true else: false):
    true -> 1
    false -> 0
our mixed x = catch (if x: true else: false):
    ask::choose true, k -> 5
    true -> 1
    false -> 0
full true
full false
guard false"
    );
    check(
        src,
        &[
            ("part", "bool -> [ask] int"),
            ("both", "bool -> [ask] int"),
            ("full", "bool -> int"),
            ("guard", "bool -> int"),
            ("echo", "bool -> [ask, log] int"),
            ("val", "bool -> int"),
            ("mixed", "bool -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["1", "2", "2"]
    );
}

#[test]
fn guard_resumption_uses_the_original_payload_and_remaining_clause_order() {
    let src = &format!(
        "{OPS}our classified x = catch ask::choose x:
    ask::choose true, k -> 4
    ask::choose b, k if log::guard b -> 5
    ask::choose b, k -> 6
catch classified false: log::guard b, k -> k true
catch classified false: log::guard b, k -> k false
catch classified true: log::guard b, k -> 99
catch classified false: log::guard b, k -> k true + k false"
    );
    check(src, &[("classified", "bool -> [log] int")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["5", "6", "4", "11"]
    );
}

#[test]
fn guard_can_resume_the_action_without_reinstalling_its_handler() {
    // ScriptClauseExamples.next. The request after k 7 carries that
    // reply to the outer handler, which can resume the guard twice.
    let src = "act ask:
    our choose: int -> int
our shallow x = catch ({my n = ask::choose x; ask::choose n}):
    ask::choose _, k if k 7 > 0 -> 5
    ask::choose _, k -> 6
catch shallow 0:
    ask::choose 7, k -> k 1 + k 0
    ask::choose _, k -> 99
catch shallow 1: ask::choose n, k -> n";
    check(src, &[("shallow", "int -> [ask] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["11", "7"]);
}

#[test]
fn a_guard_on_normal_return_can_resume_twice_or_skip_its_body() {
    let src = &format!(
        "{OPS}our pass x = catch (if x: true else: false):
    true if log::guard x -> 10
    true -> 11
    false -> 12
catch pass true: log::guard _, k -> k true + k false
catch pass false: log::guard _, k -> 99"
    );
    check(src, &[("pass", "bool -> [log] int")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["21", "12"]
    );
}

#[test]
fn hidden_payload_skips_the_guard_and_a_granted_request_enters_it() {
    let src = &format!(
        "{OPS}my shield f x = catch f x:
    ask::choose b, k if log::guard b -> 1
    ask::choose _, k -> 2
my expose (f: _ -> [ask] _) x = catch f x:
    ask::choose b, k if log::guard b -> 1
    ask::choose _, k -> 2
my request b = ask::choose b
our local b = expose request b
our hidden b = shield request b
catch hidden true:
    ask::choose _, k -> 3
    log::guard _, k -> 4
catch local true:
    log::guard _, k -> k true"
    );
    check(
        src,
        &[
            ("local", "bool -> [ask, log] int"),
            ("hidden", "bool -> [ask, log] int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["3", "1"]);
}

#[test]
fn rethrow_and_shallow_resume_bypass_the_coverage_edge() {
    let src = &format!(
        "{OPS}our shallow x = catch ask::choose x:
    ask::choose true, k -> k 7
    ask::choose _, k -> 8
our repeated b = catch ({{my n=ask::choose b; ask::choose false}}):
    ask::choose true, k -> k 7
    ask::choose _, k -> 8
catch repeated true: ask::choose _, k -> 9
catch repeated false: ask::choose _, k -> 9
our cycle b = catch ask::choose b:
    ask::choose true, k -> ask::choose false
    ask::choose false, k -> 2
    ask::choose _, k -> 3
catch cycle true: ask::choose x, k -> 7
catch cycle false: ask::choose x, k -> 7"
    );
    check(
        src,
        &[
            ("shallow", "bool -> [ask] int"),
            ("repeated", "bool -> [ask] int"),
            ("cycle", "bool -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["9", "8", "7", "2"]
    );
}

#[test]
fn first_class_handler_subtracts_only_a_total_clause() {
    for (arg, ty, result) in [
        ("true, k", "bool -> [ask] int", "4"),
        ("b, k if b", "bool -> [ask] int", "4"),
        ("_, k", "bool -> int", "1"),
    ] {
        let src = &format!(
            "{OPS}my fold (a: [ask] _) = catch a:
    ask::choose {arg} -> 1
my relay (a: [ask] _) h = h a
our p x = relay (ask::choose x) fold
catch p false: ask::choose b, k -> 4
catch p true: ask::choose b, k -> 4"
        );
        check(src, &[("p", ty)]);
        assert_eq!(
            compile(src).run(&mut Vec::new(), 128).unwrap(),
            [result, "1"]
        );
    }
}

#[test]
fn effect_methods_follow_the_residual_of_a_partial_handler() {
    let src = "act ask:
    our choose: bool -> int
    our partial(a: [ask] _) = catch a:
        choose true, k -> 7
    our finish(a: [ask] _) = catch a:
        choose b, k if b -> 10
        choose _, k -> 20
our via x = (ask::choose x).partial
our go x = (via x).finish
go false
go true";
    check(src, &[("via", "bool -> [ask] int"), ("go", "bool -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["20", "7"]);
}

#[test]
fn request_packet_fields_constrain_senders_and_replies() {
    let src = "act pick:
    our item: {flag: bool, n: int} -> int
    our pair: (bool, int) -> int
our send r = pick::item r
our first r = catch send r:
    pick::item {flag:true,n}, k -> n
our handle r = catch send r:
    pick::item {flag:true,n}, k -> n
    pick::item {n: x}, k -> 0
our second x = catch pick::pair (x, 3):
    pick::pair (true,n), k -> n
    pick::pair (_,n), k -> 0
our pass x = catch (pick::item {flag:x,n:4}):
    pick::item {flag, n}, k if flag -> n
our again x = catch (pick::item {flag:x,n:4}):
    pick::item {..all}, k -> k all.n
handle {n:2,flag:true}
handle {n:3,flag:false}
second true
second false
catch pass false: pick::item r, k -> k r.n
again true";
    check(
        src,
        &[
            ("send", "{flag: bool, n: int} -> [pick] int"),
            ("first", "{flag: bool, n: int} -> [pick] int"),
            ("handle", "{flag: bool, n: int} -> int"),
            ("second", "bool -> int"),
            ("pass", "bool -> [pick] int"),
            ("again", "bool -> [pick] int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["2", "0", "3", "0", "4", "4"]
    );
}

#[test]
fn guards_can_compare_declared_fields_and_match_integer_ranges() {
    let src = "act choose:
    our pair: {left: int, right: int} -> int
our test p = catch choose::pair p:
    choose::pair {left, right}, k if left == 0 -> right
    choose::pair {left, right}, k if left < right -> left
    choose::pair {right}, k -> right
test {left:0,right:2}
test {left:3,right:5}
test {left:5,right:1}
act ping:
    our get: int -> int
our f v = catch ping::get v:
    ping::get (..0), k -> 10
    ping::get n, k if n > 1 -> 20
    ping::get n, k -> n
f 0
f 1
f 4";
    check(
        src,
        &[
            ("test", "{left: int, right: int} -> int"),
            ("f", "int -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["2", "3", "1", "10", "1", "20"]
    );
}

#[test]
fn reject_bad_arms_and_packets_before_any_call() {
    for src in [
        "act pick:
    our item: {n: int, flag: bool} -> int
our rejected x = catch (pick::item {n:true,flag:x}): pick::item _, k -> 1",
        "act pick:
    our item: {n: int, flag: bool} -> int
our rejected x = catch (pick::item {flag:x,}): pick::item _, k -> 1",
        "act pick:
    our item: {n: int, flag: bool} -> int
our rejected x = catch pick::item x: pick::item {flag}, k -> k flag",
        "act ask:
    our choose: bool -> int
    our other: () -> int
act log:
    our guard: bool -> bool
    our mark: int -> int
our foo x = catch ask::choose x:
    ask::choose b, k if 3 -> 9",
        "act ask:
    our choose: bool -> int
    our other: () -> int
act log:
    our guard: bool -> bool
    our mark: int -> int
our foo x = catch ask::choose x:
    ask::choose 1, k -> 9",
    ] {
        let e = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap_or_else(|| panic!("{src}"));
        assert_eq!(e.cause, Cause::InconsistentTypes, "{src}");
    }
    let incomplete = "act ask:
    our choose: bool -> int
    our other: () -> int
act log:
    our guard: bool -> bool
    our mark: int -> int
our foo x = catch (if x: true else: false):
    true -> 1
    false if true -> 2";
    let e = Prelude::standard()
        .unwrap()
        .compile_script(incomplete.into())
        .err()
        .unwrap();
    assert_eq!(e.cause, Cause::NonExhaustiveCase);
}

#[test]
fn parametric_effect_methods_use_fresh_answers_and_keep_the_residual() {
    let declarations = r#"act exit 't:
    our run(x: [_] 't): 't = catch x:
        stop v, _ -> v
        y -> y
    our stop: 't -> never
act note:
    our tell: () -> ()
"#;
    let src = format!(
        r#"{declarations}our n = exit::run: exit::stop 0
our s = exit::run: exit::stop "done"
our later () = exit::run: {{ note::tell(); 1 }}
(n, s, later)"#
    );
    let (_, schemes) = Prelude::standard()
        .unwrap()
        .inspect_script(src.as_str().into())
        .unwrap();
    assert_eq!(
        schemes,
        [
            ("n".into(), Some("int".into())),
            ("s".into(), Some("str".into())),
            ("later".into(), Some("() -> [note] int".into()))
        ]
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        [r#"(0, "done", <closure>)"#]
    );
    let guarded = format!(
        r#"{declarations}our g h = exit::run:
    h 0
    exit::stop 1
exit::run:
    g \i -> exit::stop i
    exit::stop 2"#
    );
    check(&guarded, &[("g", "(int -> ['e] any) -> ['e] int")]);
    assert_eq!(compile(&guarded).run(&mut Vec::new(), 128).unwrap(), ["0"]);
    for bad in [
        declarations.replace("stop v, _ -> v", "stop v, _ -> 3"),
        declarations.replace("y -> y", "y -> false"),
        declarations
            .replace("exit 't:", "exit 't 'u:")
            .replace("stop: 't", "stop: 'u"),
        declarations.replace("stop: 't", "stop: 'local"),
        declarations.replace("[_] 't", "[] 't"),
    ] {
        assert!(
            Prelude::standard()
                .unwrap()
                .compile_script(bad.as_str().into())
                .is_err(),
            "{bad}"
        );
    }
}

#[test]
fn the_operation_reply_constrains_an_unused_resumption() {
    let src = r#"act exchange:
    our ask: (int, str) -> (str, (float, int))
our send x = exchange::ask (x, "saved")"#;
    check(src, &[("send", "int -> [exchange] (str, (float, int))")]);
    let bad = format!(
        "{src}\nour receive x = catch send x:\n    exchange::ask (a,b), k -> k (b, (a,true))"
    );
    let err = Prelude::standard()
        .unwrap()
        .compile_script(bad.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

const RECORD_REPLY: &str = r#"struct face {axis:int, name:str}
struct twin {axis:int, name:str}
act font:
    our current: () -> face
our read_face() = font::current()
"#;

#[test]
fn a_named_operation_reply_preserves_its_head_and_each_saved_value() {
    let src = format!(
        "{RECORD_REPLY}{}",
        r#"my first = catch read_face():
    font::current(), k -> k (face {name:"first", axis:7})
    x -> x
my second = catch read_face():
    font::current(), k -> k (face {axis:13, name:"second"})
    x -> x
(first.axis, first.name, second.axis, second.name)"#
    );
    check(&src, &[("read_face", "() -> [font] face")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        [r#"(7, "first", 13, "second")"#]
    );
}

#[test]
fn a_named_operation_reply_requires_the_declared_head_and_fields() {
    for value in [
        r#"twin {axis:7, name:"wrong owner"}"#,
        r#"{axis:7, name:"anonymous"}"#,
        r#"face {axis:false, name:"wrong field"}"#,
    ] {
        let src = format!(
            "{RECORD_REPLY}my f = catch read_face():\n    font::current(), k -> k ({value})\n    x -> x\nf.axis"
        );
        let err = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes, "{value}");
    }
}

#[test]
fn a_named_operation_reply_resolves_the_full_type_path() {
    let src = r#"mod palette:
    our struct face {axis:int, name:str}
struct face {axis:int, name:str}
act font:
    our current: () -> palette::face
our read_face() = font::current()
my f = catch read_face():
    font::current(), k -> k (palette::face {name:"ink", axis:7})
    x -> x
(f.axis, f.name)"#;
    check(src, &[("read_face", "() -> [font] palette::face")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        [r#"(7, "ink")"#]
    );
    for wrong in [
        src.replace("k (palette::face", "k (face"),
        src.replace("() -> palette::face", "() -> missing::face"),
    ] {
        assert!(
            Prelude::standard()
                .unwrap()
                .compile_script(wrong.into())
                .is_err()
        );
    }
}

#[test]
fn a_bare_operation_with_a_named_reply_waits_until_applied() {
    let src = r#"struct face {axis:int, name:str}
act font:
    our current: () -> face
pub deferred = font::current
my ignore f = 5
ignore deferred
my answer = catch deferred():
    font::current(), k -> k (face {name:"ink", axis:7})
    v -> v
(answer.axis, answer.name)"#;
    check(src, &[("deferred", "() -> [font] face")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        ["5", r#"(7, "ink")"#]
    );
}

#[test]
fn a_named_reply_packet_can_resume_the_same_continuation_twice() {
    let src = format!(
        "{RECORD_REPLY}{}",
        r#"my work() = [font::current().axis]
catch work():
    font::current(), k -> k (face {axis:1, name:"first"}) + k (face {axis:3, name:"second"})
    v -> v"#
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["[1, 3]"]);
}

const STRUCTURAL_REPLY: &str = r#"act ask:
    our reply: () -> {count:int, label:str}
pub receive() = ask::reply()
"#;

#[test]
fn an_anonymous_record_reply_uses_declared_keys_after_strict_evaluation() {
    let src = format!(
        "{STRUCTURAL_REPLY}{}",
        r#"my answer = catch receive():
    ask::reply(), k -> k ({label:{say "label";"ok"},extra:{say "extra";0},count:{say "count";42}})
(answer.count, answer.label, answer)"#
    );
    check(&src, &[("receive", "() -> [ask] {count: int, label: str}")]);
    let mut stdout = Vec::new();
    assert_eq!(
        compile(&src).run(&mut stdout, 128).unwrap(),
        [r#"(42, "ok", {count: 42, label: "ok"})"#]
    );
    assert_eq!(stdout, b"label\nextra\ncount\n");
}

#[test]
fn each_resumption_freezes_its_own_anonymous_record() {
    let src = format!(
        "{STRUCTURAL_REPLY}{}",
        r#"my work() = {
    my packet = receive()
    [(packet.count,packet.label)]
}
catch work():
    ask::reply(), k -> k ({count:1,label:"first"}) + k ({label:"second",count:3})"#
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        [r#"[(1, "first"), (3, "second")]"#]
    );
}

#[test]
fn an_anonymous_record_reply_requires_its_fields_without_changing_the_owner() {
    let prelude = Prelude::standard().unwrap();
    for value in [
        r#"{count:42,}"#,
        r#"{count:false,label:"wrong"}"#,
        r#"same {count:42,label:"nominal"}"#,
        r#"(42,"tuple")"#,
    ] {
        let src = format!(
            "struct same {{count:int,label:str}}\n{STRUCTURAL_REPLY}catch receive():\n    ask::reply(), k -> k ({value})"
        );
        let d = prelude
            .compile_script(src.as_str().into())
            .err()
            .expect(&src);
        assert_eq!(d.cause, Cause::InconsistentTypes, "{value}: {d:?}");
    }
}

#[test]
fn a_bare_operation_can_return_a_nested_anonymous_record_when_applied() {
    let src = r#"act ask:
    our reply: () -> {info:{code:int}, label:str}
pub saved = ask::reply
my ignore f = 5
ignore saved
my answer = catch saved():
    ask::reply(), k -> k ({label:"ok",info:{code:42,}})
(answer.info.code, answer.label)"#;
    check(
        &src,
        &[("saved", "() -> [ask] {info: {code: int}, label: str}")],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["5", r#"(42, "ok")"#]
    );
}

#[test]
fn record_reply_declarations_stay_in_the_closed_first_order_fragment() {
    let prelude = Prelude::standard().unwrap();
    for result in ["{count?:int}", "{count:int, ..'r}", "{call:() -> int}"] {
        let src = format!("act ask:\n    our reply: () -> {result}");
        let d = prelude
            .compile_script(src.as_str().into())
            .err()
            .expect(&src);
        assert!(matches!(d.cause, Cause::Unsupported(_)), "{src}: {d:?}");
    }
}
