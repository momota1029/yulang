//! A numeric projection fixes the member, never the width of a later client.
use super::*;

const F: &str = "role F 'a:
    type v
    type e
    our a.f: [e] v
impl F int {type v=int; type e=[ask]; our x.f=ask::get()}
impl F float {type v=int; type e=[]; our x.f=99}
";

#[test]
fn independently_open_widths_and_a_declared_field_order() {
    for (body, ty, result) in [
        (
            "(first (1,), first (\"x\",2), first (true,2,3))",
            "() -> (int, str, bool)",
            "(1, \"x\", true)",
        ),
        (
            "(first (true,2,3), first (\"x\",2), first (1,))",
            "() -> (bool, str, int)",
            "(true, \"x\", 1)",
        ),
        ("first (duo \"value\" 3)", "() -> str", "\"value\""),
        ("first (first ((1, 2), 3))", "() -> int", "1"),
    ] {
        let src = format!(
            "struct duo 'x 'y ('y,'x)
our first p=p.0
our read ()={body}
read ()"
        );
        let (_, types) = Prelude::standard()
            .unwrap()
            .inspect_script(src.as_str().into())
            .unwrap();
        assert_eq!(
            types,
            [("first".into(), None), ("read".into(), Some(ty.into()))],
            "{src}"
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), [result]);
    }
}

#[test]
fn latent_only_on_selected_sibling_but_both_arguments_are_evaluated() {
    let src = format!(
        "{EFFECTS}my call p x=p.0 x
my first p=p.0
our chosen ()=call (fetch,send) 1
our swapped ()=call (send,fetch,fetch) 1
our eager ()=first (1,ask::get())
outside (chosen ())
catch swapped (): log::emit(),_ -> 3
outside (eager ())"
    );
    check(
        &src,
        &[
            ("chosen", "() -> [ask] int"),
            ("swapped", "() -> [log] int"),
            ("eager", "() -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["2", "3", "2"]
    );
}

#[test]
fn dictionary_selection_waits_for_the_sibling_join() {
    for fun in [
        "my dict p=(if true: p.0 else: p.1).f",
        "my pick p=if true: p.0 else: p.1\nmy dict p=(pick p).f",
    ] {
        let src = format!(
            "{EFFECTS}{F}{fun}
our a ()=dict (1,2.0)
our b ()=dict (1,2)
(a(), outside (b()))"
        );
        check(&src, &[("a", "() -> int"), ("b", "() -> [ask] int")]);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["(99, 2)"]
        );
    }
}

#[test]
fn reject_unexecuted_ill_typed_clients() {
    let prelude = Prelude::standard().unwrap();
    for body in [
        "our bad (): str = first (1,2)",
        "our bad (): [] int = (first (1,2.0)).f",
        "our bad (): [] int = first (fetch,send) 1",
        "our bad ()=second (1,)",
        "our bad ()=first 1",
        "our bad ()=first [1]",
        "our bad ()=first ()",
        "our bad ()=first (\\x -> x)",
        "our bad ()=first {x:1,}",
        "struct s {x:int}\nour bad ()=first (s {x:1,})",
        "enum s = v int\nour bad ()=first (s::v 1)",
    ] {
        let src = format!("{EFFECTS}{F}my first p=p.0\nmy second p=p.1\n{body}");
        let err = prelude
            .compile_script(src.as_str().into())
            .err()
            .unwrap_or_else(|| panic!("{body}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{body}");
    }
}

#[test]
fn a_local_prefix_forgets_only_its_unfed_private_formal() {
    let defs = "my keep a p=p.0\nmy own p={my q=keep 0; q p}";
    let src = format!(
        "{EFFECTS}{defs}
our read ()=(own (1,), own (true,2), own (\"x\",3,2))
our selected ()=own (fetch,send) 1
read()
outside (selected ())"
    );
    check(
        &src,
        &[
            ("read", "() -> (int, bool, str)"),
            ("selected", "() -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["(1, true, \"x\")", "2"]
    );

    // The local name is unused in the last case. Its supplied receiver
    // remains a real obligation on the enclosing function's parameter.
    for body in [
        format!("{defs}\nour bad (): str=own (1,2)"),
        format!("{defs}\nour bad (): [] int=own (fetch,send) 1"),
        "my keep a p=a.0\nmy own p={my q=keep p; 1}\nour bad ()=own 1".to_owned(),
    ] {
        reject(&format!("{EFFECTS}{body}"));
    }
}

fn reject(src: &str) {
    let e = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .err()
        .unwrap_or_else(|| panic!("{src}"));
    assert_eq!(e.cause, Cause::InconsistentTypes, "{src}");
}

#[test]
fn a_weak_projection_keeps_the_same_slots_across_components() {
    let defs = format!("{EFFECTS}{F}my id x=x\nmy first p=p.0\nmy q=id first\nmy own p=q p");
    for (first, second, ask, log) in [
        ("fetch", "send", "read", "other"),
        ("send", "fetch", "other", "read"),
    ] {
        let src = format!(
            "{defs}
our read ()=own ({first},{second}) 1
our other ()=own ({second},{first}) 1
outside ({ask} ())
catch {log} (): log::emit(),_ -> 4"
        );
        check(
            &src,
            &[
                ("read", "() -> [ask, log] int"),
                ("other", "() -> [ask, log] int"),
            ],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["2", "4"]);
    }
    for body in [
        "our bad (): str=own (1,2)",
        "our bad (): [] int=own (fetch,send) 1",
        "our bad (): [] int=(own (1,2.0)).f",
    ] {
        reject(&format!("{defs}\n{body}"));
    }
}

const WEAK_ROLE: &str = "role F 'a:
    type v
    type e
    our a.f: [e] v
impl F int {type v=int; type e=[]; our x.f=55}
impl F float {type v=int; type e=[ask]; our x.f=ask::get()}";

#[test]
fn later_weak_uses_pin_the_receiver_without_freezing_its_literal_neighbor() {
    for pick in [
        "my pick p=(if true: p.0 else: 2.0).f",
        "my pick ((x,y))=(if true: x else: 2.0).f",
    ] {
        for alias in ["our w=id pick", "my q=id pick\nour w p=q p"] {
            let defs = format!("{EFFECTS}{WEAK_ROLE}\nmy id x=x\n{pick}\n{alias}");
            let read = "our read ()=w (1,1)";
            let more = "our more ()=w (2.0,true)";
            let src = format!("{defs}\n{read}\noutside (read ())");
            check(
                &src,
                &[
                    ("w", "(int, any) -> [ask] int"),
                    ("read", "() -> [ask] int"),
                ],
            );
            assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["2"]);
            for (first, second, a, b) in
                [(read, more, "read", "more"), (more, read, "more", "read")]
            {
                let src = format!("{defs}\n{first}\n{second}");
                check(
                    &src,
                    &[
                        ("w", "(float, any) -> [ask] int"),
                        (a, "() -> [ask] int"),
                        (b, "() -> [ask] int"),
                    ],
                );
            }
            reject(&format!("{defs}\nour bad (): [] int=w (1,1)"));
        }
    }
}

#[test]
fn the_final_weak_dictionary_rechecks_limits_before_releasing_the_result() {
    let defs = format!(
        "{EFFECTS}{WEAK_ROLE}
my id x=x
my pick p=(if true: p.0 else: 1).f
my w=id pick"
    );
    let other = "our other ()=w (2.0,1)";
    for body in [
        "our read (): [] int=w (1,1)",
        "my read (): [] int=w (1,1)",
        "our read (): [log] int=w (1,1)",
        "our read ()={my go (): [] int=w (1,1); go ()}",
        "our read ()={my go (): [] int=w (1,1); 0}",
        "our read={my go (): [] int=w (1,1); 0}",
        "my relay ()=w (1,1)\nour read (): [] int=relay ()",
    ] {
        reject(&format!("{defs}\n{body}\n{other}"));
        reject(&format!("{defs}\n{other}\n{body}"));
    }
    for (body, ty) in [
        ("our read (): [] int=outside (w (1,1))", "() -> int"),
        ("our read (): [ask] int=w (1,1)", "() -> [ask] int"),
        (
            "our read ()={my go (): [] int=outside (w (1,1)); go ()}",
            "() -> int",
        ),
    ] {
        check(
            &format!("{defs}\n{body}\n{other}"),
            &[("read", ty), ("other", "() -> [ask] int")],
        );
    }
}

#[test]
fn terminal_calls_share_one_dictionary_in_both_orders() {
    for pick in [
        "my pick p=(if true: p.0 else: 1).f",
        "my pick ((x,y))=(if true: x else: 1).f",
    ] {
        let defs = format!("{EFFECTS}{WEAK_ROLE}\nmy id x=x\n{pick}\nmy w=id pick");
        let first = "outside (w (1,1))";
        let next = "outside (w (2.0,1))";
        for body in [
            format!("{first}\n{next}"),
            format!("{next}\n{first}"),
            format!(
                "our read ()=w (1,1)\nour other ()=w (2.0,1)\noutside (read ())\noutside (other ())"
            ),
            format!("my alias=w\noutside (alias (1,1))\n{next}"),
            format!("my app f=f (1,1)\noutside (app w)\n{next}"),
        ] {
            let src = format!("{defs}\n{body}");
            assert_eq!(
                compile(&src).run(&mut Vec::new(), 128).unwrap(),
                ["2", "2"],
                "{src}"
            );
        }
        let src = format!("{defs}\nmy fresh=id pick\n{first}\noutside (fresh (2.0,1))");
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["55", "2"]
        );
        let src = format!("{defs}\n{first}");
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["55"]);
        reject(&format!("{defs}\nour read (): [] int=w (1,1)\n{next}"));
    }
}

#[test]
fn preparing_weak_calls_preserves_the_first_error() {
    let defs = format!("{EFFECTS}{WEAK_ROLE}\nmy id x=x\nmy pick p=p.0.f\nmy w=id pick\nw (1,1)");
    for (a, b, expected) in [
        (
            "unknown_name 1",
            "1 + true",
            Cause::Unknown("unknown_name".into()),
        ),
        ("1 + true", "unknown_name 1", Cause::InconsistentTypes),
    ] {
        let src = format!("{defs}\n{a}\n{b}");
        let e = Prelude::standard()
            .unwrap()
            .compile_script(src.as_str().into())
            .err()
            .unwrap();
        assert_eq!(e.cause, expected, "{src}");
    }
}

#[test]
fn an_optional_tuple_projects_both_paths_just_like_a_branch() {
    let own = "our own {u=(1,2)}=u.0";
    check(own, &[("own", "{u?: ('a, any)} -> ('a | int)")]);
    for (defs, call) in [
        ("my own {u=(1,2)}=u.0", "own {u:(true,false),}"),
        (
            "my first p=p.0\nmy own {u=(1,2)}=first u",
            "own {u:(true,false),}",
        ),
        ("my own {u=(1,2)}=u", "(own {u:(true,false),}).0"),
        ("my own u=(if true: u else: (1,2)).0", "own (true,false)"),
    ] {
        let src = format!("{defs}\nour read ()={call}\nread ()");
        check(&src, &[("read", "() -> int | bool")]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["true"]);
        reject(&format!("{defs}\nour bad (): bool={call}"));
    }
    for arg in ["(true,)", "(true,false,3)"] {
        reject(&format!("{own}\nour bad ()=own {{u:{arg},}}"));
        reject(&format!(
            "my own u=(if true: u else: (1,2)).0\nour bad ()=own {arg}"
        ));
    }
    for src in [
        "my own {u=(1,2)}=u.0\nour bad (): str=own {}",
        "my own {u=(1,2)}=u\nour bad (): str=(own {}).0",
        "my own {u=(1,2)}=u.2",
    ] {
        reject(src);
    }
    // The width of a sibling default is still independent of this read.
    let src = "my own {u=(1,2), z=(3,4)}=(u.0,z)\nour read ()=own {z:true,}\nread ()";
    check(src, &[("read", "() -> (int, (bool | (int, int)))")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(1, true)"]
    );
}

#[test]
fn optional_tuple_rows_and_dictionaries_use_the_join_before_specializing() {
    for (defs, call) in [
        ("my own {u=(fetch,send)}=u.0", "own {u:(send,fetch),} 1"),
        ("my own {u=(fetch,send)}=u", "(own {u:(send,fetch),}).0 1"),
        (
            "my own u=(if true: u else: (fetch,send)).0",
            "own (send,fetch) 1",
        ),
    ] {
        let src = format!(
            "{EFFECTS}{defs}\nour read ()={call}\noutside (catch read (): log::emit(),_ -> 4)"
        );
        check(&src, &[("read", "() -> [ask, log] int")]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["4"]);
        reject(&format!("{EFFECTS}{defs}\nour bad (): [log] int={call}"));
    }
    let defs = format!("{EFFECTS}my own {{u=(fetch,send)}}=u.0");
    let src = format!("{defs}\nour read ()=own {{}} 1\noutside (read ())");
    check(&src, &[("read", "() -> [ask] int")]);
    assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["2"]);
    reject(&format!("{defs}\nour bad (): [] int=own {{}} 1"));
    let src =
        format!("{EFFECTS}{F}my own {{u=(2.0,1)}}=u.0.f\nour read ()=own {{u:(1,1),}}\nread ()");
    check(&src, &[("read", "() -> int")]);
    assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["99"]);
}

#[test]
fn weak_record_inputs_bind_to_their_own_slots_before_or_after_acquiring_width() {
    for (arg, first, ty) in [
        ("{u}", "w {u:(1,2),}", "{u: (float, any)}"),
        ("{u=(1,2)}", "w {}", "{u?: (float, any)}"),
    ] {
        let defs = format!("{EFFECTS}{WEAK_ROLE}\nmy id x=x\nmy own {arg}=u.0.f\nour w=id own");
        let last = "our other ()=w {u:(2.0,1),}";
        let src =
            format!("{defs}\nour read ()={first}\n{last}\noutside(read ())\noutside(other ())");
        check(
            &src,
            &[
                ("w", &format!("{ty} -> [ask] int")),
                ("read", "() -> [ask] int"),
                ("other", "() -> [ask] int"),
            ],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["2", "2"]);
        reject(&format!("{defs}\nour read (): [] int={first}\n{last}"));
    }
    let defs = format!("{EFFECTS}{WEAK_ROLE}\nmy id x=x\nmy own {{u=(1,2)}}=u.0.f\nmy w=id own");
    // A second evaluation of id own gets a different binding key.
    let src = format!(
        "{defs}\nmy v=id own\nour read ()=w {{u:(1,1),}}\nour other ()=v {{u:(2.0,1),}}\nread ()\noutside(other ())"
    );
    check(&src, &[("read", "() -> int"), ("other", "() -> [ask] int")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["55", "2"]
    );
    // Evidence on the result of a default is not a call supplying its argument.
    let src = format!("{defs}\nour read ()=w {{}}");
    let e = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .err()
        .unwrap();
    assert_eq!(e.cause, Cause::Ambiguous("F".into()));
}

#[test]
fn an_open_input_and_a_product_are_independent_until_the_result_is_projected() {
    for (expr, ty, roots) in [
        (
            "if b: (1,2) else: a",
            "bool -> 'a -> ('a | (int, int))",
            "((1, 2), 3)",
        ),
        (
            "case b: true -> a, false -> (1,2)",
            "bool -> 'a -> ('a | (int, int))",
            "(3, (1, 2))",
        ),
        (
            "if b: a else: ({x:1,})",
            "bool -> 'a -> ('a | {x: int})",
            "(3, {x: 1})",
        ),
    ] {
        let src = format!("pub f b a={expr}\n(f true 3, f false 3)");
        check(&src, &[("f", ty)]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), [roots]);
    }
    check(
        "pub h b a=(if b: (1,2) else: a).0\n0",
        &[("h", "bool -> ('a, any) -> ('a | int)")],
    );
    for read in ["(f true (3,4,5)).0", r"[(f true (3,4,5))].map (\x -> x.0)"] {
        reject(&format!("my f b a=if b: (1,2) else: a\n{read}"));
    }
}

#[test]
fn a_projection_on_a_mixed_list_and_scalar_is_rejected_before_use() {
    for items in ["[x,y,0]", "[0]+[x]+[y]", "[x,just 1,y]"] {
        for read in ["xs[0].0", r"xs.map (\v -> v.0)"] {
            reject(&format!(
                "pub f(x:list int)(y:list int)=\n    my xs={items}\n    {read}\n0"
            ));
        }
    }
}
