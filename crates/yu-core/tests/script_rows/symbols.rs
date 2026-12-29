//! §4.5. Public schemes must agree before and after a call.
use super::*;

#[test]
fn both_closed_spellings_share_types_and_callers() {
    let source = r"pub pick (x: :{some int, ready}) = x
pub keep (x: :ready | :some int) = x
pub read (x: :{ready, some int}) = case x: :ready -> 0, :some n -> n
pub apply (x: :ready | :some int) = read (keep (pick x))
pub value (): :{ready, some int} = :some 3
(apply :ready, apply (:ready ()), apply (value()))";
    let row = "(:ready | :some int) -> :ready | :some int";
    let read = "(:ready | :some int) -> int";
    check(
        source,
        &[
            ("pick", row),
            ("keep", row),
            ("read", read),
            ("apply", read),
            ("value", "() -> :ready | :some int"),
        ],
    );
    assert_eq!(
        compile(source).run(&mut Vec::new(), 100).unwrap(),
        ["(0, 0, 3)"]
    );
}

#[test]
fn closed_tags_preserve_the_selected_element_in_each_list_position() {
    let src = r"pub keep (xs: list (:ready | :some int)) = xs
my values xs = (keep xs).map (\v -> case v: :ready -> 0, :some n -> n)
values [:ready, :some 2]
values []";
    check(
        src,
        &[(
            "keep",
            "list (:ready | :some int) -> list (:ready | :some int)",
        )],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 100).unwrap(),
        ["[0, 2]", "[]"]
    );
    for bad in [":other 2", ":some \"s\""] {
        let src = src.replace(":some 2", bad);
        let err = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes);
    }
}

#[test]
fn unused_calls_keep_the_tag_limit_of_list_elements() {
    let decls = "pub empty(xs:list :{}) = xs
pub keep(xs:list (:a | :b int)) = xs
my forward xs = keep xs
my nested(xs:list (list (:a | :b int))) = xs";
    let src = format!("{decls}\npub one () = forward [:a]\nempty []");
    check(
        &src,
        &[
            ("empty", "list (:{}) -> list (:{})"),
            ("keep", "list (:a | :b int) -> list (:a | :b int)"),
            ("one", "() -> list (:a | :b int)"),
        ],
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 100).unwrap(), ["[]"]);

    let lib = Prelude::standard().unwrap();
    for body in [
        "empty [:a]",
        "keep [:other]",
        "keep [1]",
        "forward [:a, :b false]",
        "nested [[:a], [:b false]]",
    ] {
        let src = format!("{decls}\nmy dead () = {body}\n0");
        let compiled = lib.compile_script(src.clone().into()).err().expect(&src);
        let inspected = lib.inspect_script(src.clone().into()).err().expect(&src);
        for err in [compiled, inspected] {
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn only_fully_handled_tags_leave_the_closed_remainder() {
    let src = r"pub convert (x: :{flag bool, num int}) = case x:
    :flag true -> :num 1
    :flag false -> :num 0
    rest -> rest
my value x = case (convert x): :num n -> n
say (value (:flag true), value (:flag false), value (:num 7))";
    check(src, &[("convert", "(:flag bool | :num int) -> :num int")]);
    let mut out = Vec::new();
    compile(src).run(&mut out, 100).unwrap();
    assert_eq!(out, b"(1, 0, 7)\n");

    let src = r"my rest = 12
pub f (x: :{flag bool,num int}) = case x: :flag true -> :num rest, rest -> rest
my read x = case f x: :num y -> y, :flag _ -> 9
(read (:flag true), read (:flag false), read (:num 2))";
    check(
        src,
        &[("f", "(:flag bool | :num int) -> :flag bool | :num int")],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 100).unwrap(),
        ["(12, 9, 2)"]
    );
}

#[test]
fn a_later_unit_pattern_cannot_change_a_fully_consumed_payload() {
    let lib = Prelude::standard().unwrap();
    for pat in [":id", ":id ()"] {
        let src = format!(
            "pub read(x: :id int) = case x: :id n -> n, {pat} -> {{say 7; 7}}\nread (:id 3)"
        );
        check(&src, &[("read", ":id int -> [out] int")]);
        let mut out = Vec::new();
        assert_eq!(compile(&src).run(&mut out, 100).unwrap(), ["3"]);
        assert!(out.is_empty());
        for bad in [
            src.replace("say 7", "my wrong:int = true"),
            src.replace(":id n ->", ":id n if false ->"),
        ] {
            let err = lib.inspect_script(bad.clone().into()).err().expect(&bad);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{bad}");
        }
    }
}

#[test]
fn a_guard_keeps_the_whole_tag_available_to_the_final_binder() {
    let src = r"pub f(x: :ready | :some int) = case x:
    :ready if {say 3; false} -> :some 7
    rest -> rest
case f :ready: :ready -> 1, :some n -> n";
    check(
        src,
        &[("f", "(:ready | :some int) -> [out] :ready | :some int")],
    );
    for (guard, expected) in [("false", "1"), ("true", "7")] {
        let mut out = Vec::new();
        let code = compile(&src.replace("false", guard));
        assert_eq!(code.run(&mut out, 100).unwrap(), [expected]);
        assert_eq!(out, b"3\n");
    }
    let src = "my f(x: :ready | :some int) = case x: :ready -> 0, rest -> (case rest: :ready -> 0)";
    let err = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::NonExhaustiveCase);
}

#[test]
fn empty_closed_type_accepts_no_concrete_tag() {
    let src = "pub keep (x: :{}) = x\npub pass (x: :{}) = keep x";
    check(src, &[("keep", ":{} -> :{}"), ("pass", ":{} -> :{}")]);
    for arg in [":ready", "(:some 3)"] {
        let src = format!("{src}\nmy dead () = keep {arg}");
        let err = Prelude::standard()
            .unwrap()
            .inspect_script(src.into())
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes);
    }
}

#[test]
fn repeated_written_labels_locate_the_second_name_in_each_scope() {
    let lib = Prelude::standard().unwrap();
    for (src, label) in [
        ("pub f(x: :id int | :id str) = x", "id"),
        ("my text = \"入力\"\nmy g(x: :{ready, ready}) = x", "ready"),
        ("my f (x: :wrap (:tag | :tag)) = 0", "tag"),
    ] {
        let range = src.rfind(label).unwrap();
        let cause = Cause::Duplicate(label.into());
        let compiled = lib.compile_script(src.into()).err().expect(src);
        let inspected = lib.inspect_script(src.into()).err().expect(src);
        for err in [compiled, inspected] {
            assert_eq!(err.cause, cause, "{src}");
            assert_eq!(err.range, range..range + label.len(), "{src}");
        }
    }
    check(
        "pub f (x: :tag (:tag int | :z)) = x",
        &[("f", ":tag (:tag int | :z) -> :tag (:tag int | :z)")],
    );
}

#[test]
fn inferred_alternatives_merge_per_tag_and_keep_payload_effects() {
    let src = r#"pub act ask:
    our get: () -> int
pub offer() = :some (ask::get())
pub choose b = if b: :ready else: :some 2
pub merge b = if b: :id 1 else: :id "a"
pub read x = case x: :id v -> v
pub first (x: :{a 'a, b 'a}) = case x: :a v -> v, :b v -> v
(read (merge true), read (merge false), first (:a 1), first (:b "s"))"#;
    check(
        src,
        &[
            ("offer", "() -> [ask] :some int"),
            ("choose", "bool -> :ready | :some int"),
            ("merge", "bool -> :id (int | str)"),
            ("read", ":id 'a -> 'a"),
            ("first", "(:a 'a | :b 'a) -> 'a"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 100).unwrap(),
        [r#"(1, "a", 1, "s")"#]
    );
}

#[test]
fn tag_payloads_keep_container_arguments_and_share_nested_variables() {
    let src = r#"pub unwrap(x: :val (list 'a)) = case x: :val xs -> xs
pub share(x: :{item 'a, values (list 'a)}) = case x:
    :item n -> [n]
    :values xs -> xs
pub opt_wrap(x: :val (opt 'a)) = x
pub keep(x: :outer (:inner 'a)) (y:'a) = (x,y)
my take x = case x: :val v -> v
say: unwrap (:val [])
say: unwrap (:val [1,2])
say: share (:values ["ok"])
say: share (:item 3)
say: take (opt_wrap (:val (just 1)))"#;
    check(
        src,
        &[
            ("unwrap", ":val (list 'a) -> list 'a"),
            ("share", "(:item 'a | :values (list 'a)) -> list 'a"),
            ("opt_wrap", ":val (opt 'a) -> :val (opt 'a)"),
            (
                "keep",
                ":outer (:inner 'a) -> 'a -> (:outer (:inner 'a), 'a)",
            ),
        ],
    );
    let mut out = Vec::new();
    compile(src).run(&mut out, 100).unwrap();
    assert_eq!(out, b"[]\n[1, 2]\n[ok]\n[3]\njust 1\n");

    let lib = Prelude::standard().unwrap();
    for (ty, value) in [
        ("list 'a", "false"),
        ("opt 'a", "0"),
        ("list (list 'a)", "[1]"),
    ] {
        let bad = format!("pub keep(x: :val ({ty})) = x\nmy dead () = keep (:val {value})");
        let err = lib.inspect_script(bad.clone().into()).err().expect(&bad);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{bad}");
    }
}

#[test]
fn a_second_payload_is_never_silently_erased() {
    let lib = Prelude::standard().unwrap();
    for ty in [":a int str", ":{unit, a int str}"] {
        let src = format!("pub keep(x: {ty}) = x");
        let err = lib.inspect_script(src.clone().into()).err().expect(&src);
        assert_eq!(src[err.range].trim(), "str");
    }
}

#[test]
fn one_tag_argument_can_be_a_tuple_or_a_record() {
    let src = r"pub wrap n = :some(n)
pub pair n = :some (n,true)
pub named n = :some(value = n)
my a x = case x: :some y -> y
my b x = case x: :some (y,_) -> y
my c x = case x: :some r -> r.value
(a(wrap 2), b(pair 3), c(named 4))";
    check(
        src,
        &[
            ("wrap", "'a -> :some 'a"),
            ("pair", "'a -> :some ('a, bool)"),
            ("named", "'a -> :some {value: 'a}"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 100).unwrap(),
        ["(2, 3, 4)"]
    );
}

#[test]
fn dormant_functions_must_respect_closed_tags_and_payloads() {
    let lib = Prelude::standard().unwrap();
    let f = "my f (x: :ready | :some int) = 1\n";
    for suffix in [
        "my dead () = f :missing",
        "my dead () = f (:some \"s\")",
        "my dead () = f :some",
        "my dead () = f (:ready 0)",
        "my dead () = f (:some 1 true)",
        "my dead () = f (:some(1, true))",
        "my dead () = f (:some(1)(true))",
        "my dead () = f 0",
        "my dead (x: :ready | :other) = f x",
        "my dead (): :some int = :some \"s\"",
        "my dead (x: :{some int}) = case x: :some n -> if n: 1 else: 2",
    ] {
        let src = format!("{f}{suffix}\n42");
        let compiled = lib.compile_script(src.clone().into()).err().expect(&src);
        let inspected = lib.inspect_script(src.clone().into()).err().expect(&src);
        for err in [compiled, inspected] {
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
    for (src, cause) in [
        (
            "pub f(x: :ready | :some missing) = 1",
            Cause::Unknown("missing".into()),
        ),
        (
            "my f(x: :{ready, some int}) = case x: :ready -> 0",
            Cause::NonExhaustiveCase,
        ),
    ] {
        assert_eq!(
            lib.compile_script(src.into()).err().expect(src).cause,
            cause
        );
        assert_eq!(
            lib.inspect_script(src.into()).err().expect(src).cause,
            cause
        );
    }
}

#[test]
fn closed_tags_in_record_fields_keep_their_declared_limits() {
    let src = r#"pub read(r:{state: :{a, b int}}) = case r.state: :a -> 0, :b n -> n
say: read {state: :a,}
say: read {state: :b 2, extra: true}
pub f(x:{inner:{s: :a | :b int}}) = case x.inner.s: :a -> 0, :b v -> v
say: f {inner: {s: :b 2,},}
pub generic(x:{s: :a 'a}) = case x.s: :a v -> v
say: generic {s: :a 2,}
say: generic {s: :a "text",}"#;
    check(
        src,
        &[
            ("read", "{state: :a | :b int} -> int"),
            ("f", "{inner: {s: :a | :b int}} -> int"),
            ("generic", "{s: :a 'a} -> 'a"),
        ],
    );
    let mut out = Vec::new();
    compile(src).run(&mut out, 128).unwrap();
    assert_eq!(out, b"0\n2\n2\n2\ntext\n");
}

#[test]
fn an_absent_field_can_have_an_uninhabited_type() {
    let src = r"pub read(r:{state?: :{}}) = case r: {state:x} -> 1, _ -> 2
say: read {}";
    check(src, &[("read", "{state?: :{}} -> int")]);
    let mut out = Vec::new();
    compile(src).run(&mut out, 128).unwrap();
    assert_eq!(out, b"2\n");
}

#[test]
fn dormant_functions_check_the_closed_row_of_every_written_field() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "pub accept(x: {tags: :{}}) = x\npub forward(x: {tags: :ready}) = accept x",
        "pub read(x:{tag: :a}) = x\nmy bad() = read {tag: :b,}",
        "pub f(x:{a?: :{}}) = x\nmy bad () = f {a: :no,}",
        "pub read(r:{state: :{}}) = 1\nmy bad () = read {}",
        r#"pub f(x:{s: :foo int}) = x
my bad() = f {s: :foo "X",}"#,
        "pub nested(x:{s: {t: :a int}}) = x\nmy bad () = nested {s:{t: :a false,},}",
        "pub bad () : {state: :a} = {state: :b,}",
        r#"pub f(x:{s: :a (int -> int)}) = case x.s: :a k -> k 3
my bad () = f {s: :a (\n -> "hi"),}"#,
        r"pub f(x:{s: :a int | :b}) = case x.s: :a n -> n, :b -> 0
my choose b = if b: ({s: :a 7,}) else: ({s: :c,})
my bad () = f (choose true)",
    ] {
        let inspected = lib.inspect_script(src.into()).err().expect(src);
        let compiled = lib.compile_script(src.into()).err().expect(src);
        for err in [inspected, compiled] {
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn a_tag_inside_a_product_shares_the_signature_scope() {
    check(
        "pub pick(x:{r: :t 'a}) (y:'a) = (x,y)",
        &[("pick", "{r: :t 'a} -> 'a -> ({r: :t 'a}, 'a)")],
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "my bad(x: {tag: :a missing}) = x",
        "my bad(x: (:a (list missing), int)) = x",
        "my bad(x: {tag: :a (() -> [missing] int)}) = x",
    ] {
        let err = lib.inspect_script(src.into()).err().expect(src);
        assert_eq!(err.cause, Cause::Unknown("missing".into()), "{src}");
        assert_eq!(&src[err.range], "missing", "{src}");
    }
}

#[test]
fn closed_rows_follow_set_inclusion_inside_products_and_the_list_invariant() {
    fn row(bits: u8, braces: bool) -> String {
        let tags = ["ready", "id int", "flag bool"];
        let names = tags
            .iter()
            .enumerate()
            .filter_map(|(i, name)| (bits & (1 << i) != 0).then_some(*name))
            .collect::<Vec<_>>();
        if braces || bits == 0 {
            format!(":{{{}}}", names.join(", "))
        } else {
            format!(":{}", names.join(" | :"))
        }
    }
    let lib = Prelude::standard().unwrap();
    for (left, right, invariant) in [
        ("", "", false),
        (":inside (", ")", false),
        ("(", ", bool)", false),
        ("{tags: ", "}", false),
        ("list (", ")", true),
    ] {
        for expected in 0..8 {
            for actual in 0..8 {
                let fits = if invariant {
                    actual == expected
                } else {
                    actual & !expected == 0
                };
                for braces in [true, false] {
                    let target = row(expected, braces);
                    let src = row(actual, !braces);
                    let program = format!(
                        "pub accept(x: {left}{target}{right}) = x\npub forward(x: {left}{src}{right}) = accept x"
                    );
                    let result = lib.inspect_script(program.clone().into());
                    if fits {
                        let (_, schemes) = result.unwrap_or_else(|e| panic!("{program}\n{e:?}"));
                        assert_eq!(schemes.len(), 2, "{program}");
                        assert!(
                            schemes
                                .iter()
                                .all(|(_, ty)| ty.as_deref().is_some_and(|s| !s.contains('…'))),
                            "{program} {schemes:?}"
                        );
                    } else {
                        assert_eq!(
                            result.err().expect(&program).cause,
                            Cause::InconsistentTypes,
                            "{program}"
                        );
                    }
                }
            }
        }
    }
}
