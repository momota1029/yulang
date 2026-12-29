//! §4.7. A partial application can outlive the component that created it.
use super::*;
use yu_core::effect::infer::Row;
use yu_core::recursive::branch::Error;

const ASK: &str = "act ask:
    our get: () -> int
my h(n:int,x:[ask] _) = catch x: ask::get(), k -> h(n,k n)
our saved = h (0+1)
";

#[test]
fn an_uncalled_stored_handler_retains_its_signed_transform() {
    let src = format!("{ASK}our alias=saved\nour get ()=ask::get()");
    let ty = "'_a [ask, 'r] -> ['r] '_a";
    check(
        &src,
        &[("saved", ty), ("alias", ty), ("get", "() -> [ask] int")],
    );
    let script = compile(&src);
    let schemes = script.schemes();
    assert!(std::sync::Arc::ptr_eq(&schemes[0].1, &schemes[1].1));
    let get = schemes[2]
        .1
        .activate(&[], &[Row::new()])
        .unwrap()
        .steps
        .remove(0);
    let mut mark = get.iter().next().unwrap().clone();
    mark.weight = vec![1, -1];
    let outside = Row::from([mark]);
    let both = &outside | &get;
    let saved = schemes[0].1.activate(&[], &[both]).unwrap();
    assert_eq!(saved.steps, [outside]);
}

#[test]
fn an_alias_and_a_wrapper_share_residuals_across_components() {
    let src = format!(
        "{ASK}act other:
    our read: () -> int
our alias = saved
our wrapper(x:[ask] _) = saved x
our first () = wrapper (ask::get())
our second () = alias (other::read())"
    );
    let ty = "'_a [ask, 'r] -> ['r, other] ('_a | int)";
    check(
        &src,
        &[
            ("saved", ty),
            ("alias", ty),
            ("wrapper", "'a [ask, 'r] -> ['r, other] ('a | int)"),
            ("first", "() -> [other] int"),
            ("second", "() -> [other] int"),
        ],
    );
}

#[test]
fn granting_access_to_one_callback_does_not_expose_its_peer() {
    let src = format!(
        "{ASK}our pass (f:_ -> [ask] _) = saved (f ())
our guard f = saved (f ())
our get ()=ask::get()
our a ()=pass get
our b ()=guard get
(a (),catch b (): ask::get(), k -> 42)"
    );
    check(
        &src,
        &[
            ("saved", "'_a [ask, 'r] -> ['r] ('_a | int)"),
            ("pass", "(() -> ['e[ask]] 'a) -> ['e] ('a | int)"),
            ("guard", "(() -> ['e] 'a) -> ['e] ('a | int)"),
            ("get", "() -> [ask] int"),
            ("a", "() -> int"),
            ("b", "() -> [ask] int"),
        ],
    );
    let script = compile(&src);
    let schemes = script.schemes();
    let raw = schemes[3]
        .1
        .activate(&[], &[Row::new()])
        .unwrap()
        .steps
        .remove(0);
    for (i, expected) in [(1, Row::new()), (2, raw.clone())] {
        let activation = schemes[i]
            .1
            .activate(std::slice::from_ref(&raw), &[Row::new()])
            .unwrap();
        assert_eq!(activation.steps, [expected]);
    }
    assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["(1, 42)"]);
}

#[test]
fn the_delayed_computation_runs_only_at_the_last_stage() {
    let src = "act ask:
    our get: () -> int
my h(x:[ask] _, n:int) = catch x: ask::get(), k -> k n
our saved = h (ask::get())
our invoke ()=saved 2
invoke ()";
    check(
        src,
        &[("saved", "int -> [ask] int"), ("invoke", "() -> [ask] int")],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["2"]);
}

#[test]
fn latent_rows_follow_the_allocation_not_the_initializer_syntax() {
    let src = "act a:
    our read: int -> int
act b:
    our read: int -> int
my apply f x = f x
my id x = x
my read_a x = a::read x
my read_b x = b::read x
my call = id apply
my alias = call
our one x=call read_a x
our two x=alias read_b x
my fresh=id apply
our three x=fresh read_b x";
    check(
        src,
        &[
            ("one", "int -> [a, b] int"),
            ("two", "int -> [a, b] int"),
            ("three", "int -> [b] int"),
        ],
    );
}

#[test]
fn sharing_is_independent_of_declaration_order_and_keeps_other_arguments_generic() {
    for (first, second) in [("a", "b"), ("b", "a")] {
        let body = |name| {
            if name == "a" {
                "relay true 1"
            } else {
                "relay 3 false"
            }
        };
        let ty = |name| {
            if name == "a" {
                "() -> (int | bool, int)"
            } else {
                "() -> (int | bool, bool)"
            }
        };
        let src = format!(
            "my id x=x
my p=id id
my q=p
our relay x y=(q x, y)
our {first} ()={}
our {second} ()={}
(a (), b ())",
            body(first),
            body(second)
        );
        check(
            &src,
            &[
                ("relay", "'a -> 'b -> (('a | int | bool), 'b)"),
                (first, ty(first)),
                (second, ty(second)),
            ],
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["((true, 1), (3, false))"]
        );
    }
}

#[test]
fn stored_functions_keep_their_own_role_constraints_and_module_names() {
    check(
        "my id x=x
my p=id id
our withrole x y=(p x,y+y)
our b ()=p 2",
        &[
            ("withrole", "'a -> 'b -> (('a | int), 'b) where 'b: Add"),
            ("b", "() -> int"),
        ],
    );
    check(
        "mod m:
    my choose x y=y
    pub p=choose 1
our a ()=m::p 2
a ()",
        &[("m::p", "'a -> 'a"), ("a", "() -> int")],
    );
}

#[test]
fn incompatible_demands_fail_even_without_a_call_to_the_consumers() {
    let prelude = Prelude::standard().unwrap();
    for body in [
        "our a ()=if p true: 1 else: 0\nour b ()=q 2",
        "my u:int=p 1\nour b ()=q true",
        "my f x=q x\nmy g x=f x\nour a ()=if g true: 1 else: 0\nour b ()=p 2",
    ] {
        let src = format!("my id x=x\nmy p=id id\nmy q=p\n{body}\n1");
        let err = prelude.compile_script(src.as_str().into()).err().unwrap();
        assert_eq!(err.cause, Cause::Branch(Error::Inconsistent), "{src}");
    }
    // §4.7, §6.3. A value prefix keeps its dictionary open. The
    // unused consumer can export the demand just like an inline +.
    let prefix = "my plus x y = x+y\nmy inc=plus 1";
    let open = format!("{prefix}\nour bad ()=inc \"s\"\n1");
    check(
        &open,
        &[("bad", "() -> ('a | int | str) where ('a | int | str): Add")],
    );
    for src in [
        format!("{open}\nbad ()"),
        format!("{prefix}\nour bad (): int=inc \"s\"\n1"),
    ] {
        let err = prelude.compile_script(src.into()).err().unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes);
    }
}

#[test]
fn weak_roles_wait_for_later_calls_including_a_host_arguments_subexpression() {
    let decl = "my plus x y=x+y\nmy id x=x\nour add=id plus";
    let err = Prelude::standard()
        .unwrap()
        .compile_script(decl.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::Ambiguous("Add".into()));
    let src = format!("{decl}\nsay (add 1 2)");
    check(
        &src,
        &[("add", "('_a & float) -> ('_b & float) -> ('_a | '_b | int)")],
    );
    let mut out = Vec::new();
    compile(&src).run(&mut out, 32).unwrap();
    assert_eq!(out, b"3\n");
    let src = format!("{decl}\nadd [1] [2]");
    check(
        &src,
        &[(
            "add",
            "list ('_a | int) -> list ('_a | int) -> list ('_a | int)",
        )],
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 32).unwrap(), ["[1, 2]"]);
    let src = "my id x=x
my collect xs=xs.fold 0 (\\a b -> a+b)
our p=id collect
our go ()=p [1,2]
go ()";
    check(
        src,
        &[
            ("p", "list ('_a | int) -> ('_a | int)"),
            ("go", "() -> int"),
        ],
    );
}

#[test]
fn waiting_handler_instantiates_the_residual_and_payload_at_each_use() {
    let src = "act ask:
    our get: () -> int
act other:
    our read: () -> int
my h(n:int,x:[ask] _) = catch x: ask::get(), k -> h(n,k n)
our saved = h 1
our alias = saved
our first ()=saved (ask::get())
our second ()=alias (other::read())";
    let ty = "'a [ask, 'r] -> ['r] 'a";
    check(
        src,
        &[
            ("saved", ty),
            ("alias", ty),
            ("first", "() -> int"),
            ("second", "() -> [other] int"),
        ],
    );
}

#[test]
fn a_stored_operator_uses_the_field_supplied_through_a_wrapper() {
    let decl = r"my make n=\x y -> x.a-y
my t=make 1";
    for wrapper in ["my h=t", "my h p q=t p q"] {
        let src = format!("{decl}\n{wrapper}\nmy k=h {{a:6,b:7}}\n(k 3,t {{a:8,b:10}} 4)");
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["(3, 4)"]);
    }
    let src = format!("struct P {{a:int}}\n{decl}\nt (P {{a:9}}) 3");
    assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["6"]);
}

#[test]
fn an_open_wrapper_cannot_choose_another_implementation_for_a_stored_operator() {
    let decl = r"my make n=\x y -> x.a+y
my t=make 1
my h p q=t p q";
    let lib = Prelude::standard().unwrap();
    let a = "our f()=t {a:6} 3";
    let b = r#"our g()=h {a:"c"} "d""#;
    for (first, second) in [(a, b), (b, a)] {
        let src = format!("{decl}\n{first}\n{second}\n1");
        assert!(lib.inspect_script(src.clone().into()).is_err(), "{src}");
        assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
    }
    let src = format!("{decl}\n1");
    let err = lib.compile_script(src.into()).err().unwrap();
    assert_eq!(err.cause, Cause::Ambiguous("Add".into()));
}
