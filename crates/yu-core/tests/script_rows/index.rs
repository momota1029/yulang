//! §3.2, §6.3–4. Select a role before opening the associated value.
use super::*;

const INDEX: &str = "'a -> 'b -> 'c where 'a: Index('b, value = 'c)";

#[test]
fn a_prelude_export_and_a_file_import_supply_the_same_role() {
    let std = include_str!("../../../../lib/std/prelude.yu");
    let prelude = Prelude::load(format!("{std}\npub use std::list::*").into()).unwrap();
    let src = "our at xs i=xs[i]";
    let (_, types) = prelude.inspect_script(src.into()).unwrap();
    assert_eq!(types, [("at".to_owned(), Some(INDEX.to_owned()))]);
    check(&format!("use std::list::*\n{src}"), &[("at", INDEX)]);
}

#[test]
fn range_keys_on_text_return_text() {
    check(
        r#"our tail (s: str) = s[1..]
our slice (s: str) (span: range) = s[span]
our middle = "yuami"[1..<4]"#,
        &[
            ("tail", "str -> str"),
            ("slice", "str -> range -> str"),
            ("middle", "str"),
        ],
    );
    assert_eq!(
        cause("my bad (s: str): int = s[1..]"),
        Cause::InconsistentTypes
    );
}

#[test]
fn string_indices_constrain_the_element_read_after_filter() {
    let src = r#"our tails (xs: list str) = xs.filter(\_ -> true).map(\s -> s[1..])
say: tails ["@a"]"#;
    check(src, &[("tails", "list str -> list str")]);
    let lib = Prelude::standard().unwrap();
    for types in [false, true] {
        lib.check_at(src.into(), None, types).unwrap();
    }
    for bad in [
        r"say: [1].filter(\_ -> true).map(\s -> s[1..])",
        r"my ys = [1].filter(\_ -> true).map(\s -> s[0])",
        r"my ys = [].filter(\_ -> true).map(\s -> s[1..])",
    ] {
        assert_eq!(cause(bad), Cause::InconsistentTypes, "{bad}");
    }
    lib.check_at(
        r"my xs: list str = []
my ys = xs.filter(\_ -> true).map(\s -> s[1..])"
            .into(),
        None,
        false,
    )
    .unwrap();
}

#[test]
fn range_keys_preserve_the_element_type_of_the_list() {
    check(
        "our slice(xs: list int, span: range) = xs[span]
our tail(xs: list str) = xs[1..]
our first(xs: list str) = xs[0]",
        &[
            ("slice", "list int -> range -> list int"),
            ("tail", "list str -> list str"),
            ("first", "list str -> str"),
        ],
    );
    assert_eq!(
        cause("my bad (xs: list int): int = xs[1..]"),
        Cause::InconsistentTypes
    );
}

#[test]
fn each_use_opens_both_inputs_and_the_associated_result() {
    for method in ["xs i=xs[i]", "xs i=xs.index i", "xs=xs.index"] {
        let src = format!(
            "use std::list::*
our at {method}
our go x=at [x] 0
our read (xs:list int) i=at xs i
(go true, go \"hello\", read [11] 0)"
        );
        check(
            &src,
            &[
                ("at", INDEX),
                ("go", "'a -> 'a"),
                ("read", "list int -> int -> int"),
            ],
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["(true, \"hello\", 11)"]
        );
    }
    check(
        "use std::list::*\nour first xs=xs[0]",
        &[("first", "'a -> 'b where 'a: Index(int, value = 'b)")],
    );
}

#[test]
fn sharing_is_per_input_position_and_results_can_feed_later_demands() {
    for (args, expected) in [
        (
            "xs i=(xs[i],xs[i])",
            "'a -> 'b -> ('c, 'c) where 'a: Index('b, value = 'c)",
        ),
        (
            "xs i j=(xs[i],xs[j])",
            "'a -> 'b -> 'c -> ('d, 'f) where 'a: Index('b, value = 'd), 'a: Index('c, value = 'f)",
        ),
        (
            "xs ys i=(xs[i],ys[i])",
            "'a -> 'b -> 'c -> ('d, 'f) where 'a: Index('c, value = 'd), 'b: Index('c, value = 'f)",
        ),
        (
            "xs=(xs[0],xs[0])",
            "'a -> ('b, 'c) where 'a: Index(int, value = 'b), 'a: Index(int, value = 'c)",
        ),
        (
            "xs i=xs[i][i]",
            "'a -> 'b -> 'c where 'a: Index('b, value = 'd), 'd: Index('b, value = 'c)",
        ),
        (
            "xs i=xs[xs[i]]",
            "'a -> 'b -> 'c where 'a: Index('b, value = 'd), 'a: Index('d, value = 'c)",
        ),
    ] {
        check(
            &format!("use std::list::*\nour read {args}"),
            &[("read", expected)],
        );
    }
}

fn cause(source: &str) -> Cause {
    Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .err()
        .unwrap()
        .cause
}

#[test]
fn an_associated_upper_bound_is_checked_at_the_use_site() {
    let src = "use std::list::*
my at xs i=xs[i]
our exact xs i:bool=at xs i";
    check(
        src,
        &[(
            "exact",
            "'a -> 'b -> bool where 'a: Index('b, value = ('c & bool))",
        )],
    );
    let good = format!("{src}\nexact [false] 0");
    assert_eq!(compile(&good).run(&mut Vec::new(), 128).unwrap(), ["false"]);
    let bad = format!("{src}\nour wrong ()=exact [1] 0");
    assert_eq!(cause(&bad), Cause::InconsistentTypes);
}

#[test]
fn check_closed_demands_even_in_unused_code_and_retain_weak_ones_until_module_end() {
    for bad in ["at [1] false", "at 1 0", "at {index:(\\_ -> 7),} 0"] {
        assert_eq!(
            cause(&format!(
                "use std::list::*\nmy at xs i=xs[i]\nour unused ()={bad}"
            )),
            Cause::InconsistentTypes
        );
    }
    let weak = "use std::list::*\nmy id x=x\nmy at xs i=xs[i]\nmy p=id at";
    assert_eq!(cause(weak), Cause::Ambiguous("Index".into()));
    let src = format!("{weak}\nour get ()=p [42] 0\nget ()");
    check(&src, &[("get", "() -> int")]);
    assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["42"]);
}

#[test]
fn a_closed_option_does_not_supply_the_builtin_index_role() {
    for body in ["x[0]", "x.index 0", "my at xs=xs[0]\n    at x"] {
        let src = format!("use std::list::*\npub f(x:opt int)=\n    {body}\n0");
        assert_eq!(cause(&src), Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn a_known_field_receives_the_key_computation_using_the_selected_permission() {
    for call in ["r[a::get()]", "r.index (a::get())"] {
        let src = format!(
            "use std::list::*
act a:
    our get: () -> int
my ha(x:[a] _) = catch x: a::get(), k -> ha(k 4)
my id x=x
our h {{on=true}}=if on: ha else: id
our run c={{my r={{index:h({{on:c,}}),}};{call}}}
my outside(x:[a] _)=catch x: a::get(),k -> k 10
(outside (run true),outside (run false))"
        );
        check(
            &src,
            &[
                ("h", "{on?: bool} -> 'a ['e[a, 'e]] -> ['e] 'a"),
                ("run", "bool -> [a] int"),
            ],
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 256).unwrap(),
            ["(4, 10)"]
        );
    }
}

#[test]
fn the_standard_role_accepts_an_attached_projection() {
    let src = "use std::list::*
struct box 'a {value: 'a} with:
    impl Index int:
        type value='a
        our b.index i=b.value
our at xs i=xs[i]
my b=box {value:42}
(at b 0, b.index 0, at [false] 0)";
    check(src, &[("at", INDEX)]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(42, 42, false)"]
    );
}

#[test]
fn recipe_index_results_follow_the_key() {
    check(
        r#"our pick(xs: list str, i: list int) = xs[i]
our keep(xs: list int, b: list bool) = xs[b]
our empty(xs: list int) = xs[[]]
our letter(s: str) = s[0]
our head_two(s: str) = s[..2]"#,
        &[
            ("pick", "list str -> list int -> list str"),
            ("keep", "list int -> list bool -> list int"),
            ("empty", "list int -> list int"),
            ("letter", "str -> char"),
            ("head_two", "str -> str"),
        ],
    );
    assert_eq!(cause(r#"my bad: str = "abc"[0]"#), Cause::InconsistentTypes);
    assert_eq!(cause(r#"my bad = [1,2][["x"]]"#), Cause::InconsistentTypes);
}
