//! §6.1. A unary role can expose methods with different arities.
//! Their ordinary arguments never select a dictionary.
use super::*;

const RENDER: &str = "act ask:
    our get: int -> int
role Render 'a:
    our a.write: str -> str
    our a.count: list int -> [ask] int
    our a.name: str
struct tag {prefix:str}
impl tag: Render:
    our t.write s = t.prefix + s
    our t.count xs = ask::get (case xs: [] -> 0, [x, ..] -> x)
    our t.name = t.prefix
our emit t = t.write
our number t = t.count
my t = tag {prefix:\"ok:\"}";

#[test]
fn separate_arguments_from_the_receiver_and_delay_the_effect() {
    let src =
        format!("{RENDER}\n(emit t \"yes\", t.name, catch number t [2,3]: ask::get x,k -> k x)");
    check(
        &src,
        &[
            ("emit", "'a -> str -> str where 'a: Render"),
            ("number", "'a -> list int -> [ask] int where 'a: Render"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 20).unwrap(),
        ["(\"ok:yes\", \"ok:\", 2)"]
    );
}

#[test]
fn ordinary_arguments_do_not_become_associated_inputs() {
    let src = "act ask:
    our get: int -> int
role Inspect 'a:
    type value
    type eff
    our a.inspect: int -> [eff] value
struct box {v:int}
impl Inspect box:
    type value=int
    type eff=[ask]
    our b.inspect n = ask::get (n+b.v)
our inspect_later b = b.inspect
our probe () = inspect_later (box {v:5}) 6
catch probe(): ask::get n,k -> k n";
    check(
        src,
        &[
            (
                "inspect_later",
                "'a -> int -> ['e] 'b where 'a: Inspect(value = 'b, eff = 'e)",
            ),
            ("probe", "() -> [ask] int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 20).unwrap(), ["11"]);
}

#[test]
fn check_the_unused_member_and_the_unused_caller() {
    for src in [
        format!("{RENDER}\nour bad x = x.write true"),
        format!("{RENDER}\nour bad () = emit t false"),
        format!("{RENDER}\nour bad () = number t [true]"),
        RENDER.replace("t.prefix + s", "s + 1"),
        RENDER.replace("t.prefix + s", "ask::get 1"),
    ] {
        let error = Prelude::standard()
            .unwrap()
            .compile_script(src.clone().into())
            .err()
            .unwrap_or_else(|| panic!("{src}"));
        assert_eq!(error.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn require_the_declared_number_of_arguments() {
    for src in [
        RENDER.replace("t.write s =", "t.write ="),
        RENDER.replace("t.name =", "t.name ignored ="),
    ] {
        assert_eq!(
            Prelude::standard()
                .unwrap()
                .compile_script(src.into())
                .err()
                .unwrap()
                .cause,
            Cause::Arity
        );
    }
}

#[test]
fn a_unit_argument_still_requires_application_on_a_scalar_receiver() {
    let src = "role Read 'a:
    our a.read: () -> int
impl int: Read:
    our n.read _ = n
our read_value x = x.read()
read_value 7";
    check(src, &[("read_value", "'a -> int where 'a: Read")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 20).unwrap(), ["7"]);
}

#[test]
fn index_keeps_every_conflicting_declaration_in_source_order() {
    let prefix = "role Read 'a:
    our a.read: int -> int
struct box {v:int}
impl box: Read:
    our x.read n = x.v
impl int: Read:
    our x.read n = n
impl box: Read:
    our x.read n = n
impl str: Read:
    our x.read n = 9
impl box: Read:
    our x.read n = n + x.v
our f x = x.read 2";
    assert_eq!(
        compile(&format!("{prefix}\nf 3"))
            .run(&mut Vec::new(), 20)
            .unwrap(),
        ["2"]
    );
    let source = format!("{prefix}\nf (box {{v:1}})");
    let error = Prelude::standard()
        .unwrap()
        .compile_script(source.clone().into())
        .err()
        .unwrap();
    let candidates = source
        .match_indices("impl box: Read:")
        .map(|(start, _)| {
            let i = start + source[start..].find("read n").unwrap();
            ("Read.read".into(), i..i + 4)
        })
        .collect();
    assert_eq!(
        error.cause,
        Cause::AmbiguousImpl {
            method: "read".into(),
            candidates
        }
    );
}

#[test]
fn method_block_shares_a_computed_local_and_preserves_its_projected_row() {
    let defs = "act ask:
    our get: int -> int
role Inspect 'a:
    type value
    type eff
    our a.inspect: int -> [eff] value
struct box {v:int}
impl Inspect box:
    type value=int
    type eff=[ask]
    our b.inspect n =
        my p = ask::get (n+b.v)
        my twice = p+p
        twice+1";
    let src = format!(
        "{defs}
our inspect_later b = b.inspect
our probe () = inspect_later (box {{v:5}}) 6
catch probe(): ask::get n,k -> k n"
    );
    check(
        &src,
        &[
            (
                "inspect_later",
                "'a -> int -> ['e] 'b where 'a: Inspect(value = 'b, eff = 'e)",
            ),
            ("probe", "() -> [ask] int"),
        ],
    );
    // A second request would escape the shallow handler.
    assert_eq!(compile(&src).run(&mut Vec::new(), 20).unwrap(), ["23"]);
    let lib = Prelude::standard().unwrap();
    let undeclared = || Cause::UndeclaredEffect("ask".into());
    for (cause, bad) in [
        (undeclared(), defs.replace("type eff=[ask]", "type eff=[]")),
        (Cause::InconsistentTypes, defs.replace("twice+1", "false")),
        (
            undeclared(),
            defs.replace("type eff=[ask]", "type eff=[]")
                .replace("twice+1", "1"),
        ),
    ] {
        assert_eq!(
            lib.compile_script(bad.clone().into()).err().unwrap().cause,
            cause
        );
        assert_eq!(lib.inspect_script(bad.into()).err().unwrap().cause, cause);
    }
}

const VISIT: &str = "act ask:
    our get: () -> int
role Visit 'a:
    our a.visit: (() -> [ask] int) -> int
struct box {v:int}
impl box: Visit:
    our b.visit f = catch f(): ask::get(), k -> b.v
our later b = b.visit
our probe b (f: () -> [ask] int) = b.visit f
my b = box {v:5}
my get () = ask::get()";

#[test]
fn selected_callback_preserves_its_permission_without_forcing_it() {
    let src = format!(
        "{VISIT}
my saved = later b
(saved get, b.visit (\\_ -> 8), probe b get)"
    );
    let scheme = "'a -> (() -> ['e[ask]] int) -> int where 'a: Visit";
    check(&src, &[("later", scheme), ("probe", scheme)]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["(5, 8, 5)"]
    );
}

#[test]
fn callback_row_survives_until_the_member_runs_the_callback() {
    let defs = VISIT
        .replace("int) -> int", "int) -> [ask] int")
        .replace("catch f(): ask::get(), k -> b.v", "f()");
    let src = format!("{defs}\ncatch later b get: ask::get(), k -> k 7");
    let scheme = "'a -> (() -> ['e[ask]] int) -> [ask] int where 'a: Visit";
    check(&src, &[("later", scheme), ("probe", scheme)]);
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["7"]);
}

#[test]
fn repeated_requests_need_a_reinstalled_shallow_handler() {
    let defs = VISIT
        .replace(
            "impl box:",
            "my close (x: [ask] int) = catch x: ask::get(), k -> close (k 8)\nimpl box:",
        )
        .replace("catch f(): ask::get(), k -> b.v", "close (f())");
    let src = format!("{defs}\nlater b (\\_ -> ask::get() + ask::get())");
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["16"]);
}

#[test]
fn callback_endpoints_apply_casts_on_each_call() {
    let src = "role Map 'a:
    our a.eval: (int -> float) -> float
impl int: Map:
    our n.eval f = f n + f (n+1)
our eval n = n.eval
my inc n = n + 1
(eval 3 inc, eval 4 (\\x -> x * 2))";
    check(
        src,
        &[("eval", "'a -> (int -> float) -> float where 'a: Map")],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        ["(9.0, 18.0)"]
    );
}

#[test]
fn callback_constraints_are_checked_in_unused_members_and_clients() {
    let lib = Prelude::standard().unwrap();
    let types = Cause::InconsistentTypes;
    let effect = Cause::UndeclaredEffect("ask".into());
    for (cause, src) in [
        (&types, format!("{VISIT}\nour bad () = b.visit 2")),
        (
            &types,
            format!("{VISIT}\nour bad () = later b (\\_ -> true)"),
        ),
        (
            &types,
            format!("{VISIT}\nour bad b = b.visit (\\x -> x + 1)"),
        ),
        (
            &effect,
            VISIT.replace("catch f(): ask::get(), k -> b.v", "f()"),
        ),
        (&effect, VISIT.replace("-> b.v", "-> k b.v")),
        (&types, VISIT.replace("f():", "f 1:")),
    ] {
        for result in [
            lib.inspect_script(src.clone().into()).err(),
            lib.compile_script(src.clone().into()).err(),
        ] {
            assert_eq!(&result.expect(&src).cause, cause, "{src}");
        }
    }
}

#[test]
fn unary_role_occurrences_share_the_parameter_without_an_associated_output() {
    let src = "role Add 'a:
    our a.add: 'a -> 'a
impl Add int:
    our x.add y = std::int::add x y
pub twice x = x.add x
my increment = (1).add
(twice 4, increment 7)";
    check(src, &[("twice", "'a -> 'a where 'a: Add")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), ["(8, 8)"]);
    let src = "role Same 'v:
    our v.keep: 'v
    our v.matches: 'v -> bool
impl Same int:
    our x.keep = x
    our x.matches y = x == y
pub reflexive x = x.matches x
((1).keep.matches 2, reflexive 3)";
    check(src, &[("reflexive", "'a -> bool where 'a: Same")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        ["(false, true)"]
    );
}

#[test]
fn a_receiver_argument_preserves_the_entire_nominal_or_list() {
    let src = "role Carry 't:
    our t.follow: 't -> 't
struct holder 'a {v:'a}
impl Carry (holder 'x):
    our x.follow y = y
impl Carry (list int):
    our x.follow y = y
my h = holder {v:7,}
((h.follow (holder {v:9,})).v, [1].follow [2], [3].follow [])";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        ["(9, [2], [])"]
    );
    let lib = Prelude::standard().unwrap();
    for bad in [
        src.replace("x.follow y = y\nimpl", "x.follow y = holder {v:1,}\nimpl"),
        src.replace("x.follow y = y\nmy", "x.follow y = [true]\nmy"),
        src.replace("[1].follow [2]", "[1].follow [true]"),
    ] {
        assert!(lib.compile_script(bad.as_str().into()).is_err(), "{bad}");
    }
}

#[test]
fn dormant_calls_and_unused_receiver_results_are_checked() {
    let lib = Prelude::standard().unwrap();
    let base = "role Join 't:
    our t.mix: 't -> 't
impl Join int:
    our x.mix y = x";
    for bad in [
        format!("{base}\nmy bad () = (1).mix false"),
        format!("{base}\nmy bad (): bool = (1).mix 2"),
        base.replace("y = x", "y = false"),
    ] {
        for e in [
            lib.inspect_script(bad.as_str().into()).err(),
            lib.compile_script(bad.as_str().into()).err(),
        ] {
            assert_eq!(e.expect(&bad).cause, Cause::InconsistentTypes, "{bad}");
        }
    }
}

const ORDINARY_DEFAULT: &str = "role Eq 'a:
    our a.eq: 'a -> bool
    our a.ne b = not (a.eq b)";

#[test]
fn a_default_uses_the_chosen_impl_and_may_be_overridden() {
    let src = format!(
        "{ORDINARY_DEFAULT}
impl Eq int:
    our x.eq y = x == y
impl Eq str:
    our s.eq t = s == t
    our s.ne t = false
pub apart x y = x.ne y
((1).ne 2, (1).ne 1, \"a\".ne \"b\")"
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["(true, false, false)"]
    );
    let src = "role Keep 'x:
    our x.get = x.identity
    our x.identity = x
impl Keep int
(7).get";
    assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), ["7"]);
}

#[test]
fn a_default_is_checked_without_impls_and_before_overrides() {
    let lib = Prelude::standard().unwrap();
    let base = format!("{ORDINARY_DEFAULT}\nimpl Eq int:\n    our x.eq y = x == y");
    for bad in [
        ORDINARY_DEFAULT.replace("a.eq b", "a.eq 3"),
        ORDINARY_DEFAULT.replace("not (a.eq b)", "if a.eq b: a else: 3"),
        format!(
            "{}\n    our x.ne y = false",
            base.replace("a.eq b", "a.eq 3")
        ),
        format!("{base}\n    our x.ne y = 7"),
        format!("{base}\n    our x.ne y = y < \"wrong\""),
        format!("{base}\n    our x.ne y =\n        say x\n        true"),
        format!("{base}\n    our x.ne = false"),
        format!("{base}\n    our x.ne y = true\n    our x.ne y = false"),
        format!("{ORDINARY_DEFAULT}\nimpl Eq int"),
    ] {
        for e in [
            lib.inspect_script(bad.as_str().into()).err(),
            lib.compile_script(bad.as_str().into()).err(),
        ] {
            assert!(e.is_some(), "{bad}");
        }
    }
}

#[test]
fn a_default_inherits_the_called_signature_even_for_a_pure_override() {
    let src = "role Diff 'a:
    our a.same: 'a -> [out] bool
    our a.diff b = not (b.same a)
impl Diff int:
    our x.same y = true
    our x.diff y = false
pub test x = x.diff x";
    check(src, &[("test", "'a -> [out] bool where 'a: Diff")]);
}

#[test]
fn role_defaults_bind_in_the_declaration_before_impl_selection() {
    let example = include_str!("../fixtures/grouped-role-default.yu");
    let prelude = Prelude::standard().unwrap();
    for (prefix, binder) in [
        ("", "b"),
        ("enum dye=red|blue\n", "red"),
        ("enum dye:\n    red int\n    blue\nuse dye::*\n", "red"),
    ] {
        let source = format!(
            "{prefix}{}",
            example
                .replace("((b))", &format!("(({binder}))"))
                .replace("a.eq b", &format!("a.eq {binder}"))
        );
        let mut stdout = Vec::new();
        compile(&source).run(&mut stdout, 128).unwrap();
        assert_eq!(stdout, b"(true, false)\n", "{source}");
    }
    for (prefix, name) in [
        ("", "true"),
        ("", "false"),
        ("", "nil"),
        ("enum dye=red|blue\nuse dye::*\n", "red"),
    ] {
        let source = format!(
            "{prefix}{}",
            example
                .replace("((b))", &format!("(({name}))"))
                .replace("a.eq b", &format!("a.eq {name}"))
        );
        let (decl, _) = source.split_once("impl Eq").unwrap();
        for src in [
            source.clone(),
            format!("{decl}say 42"),
            source.replace("say:", "    our x.ne y = false\nsay:"),
        ] {
            for err in [
                prelude.inspect_script(src.as_str().into()).err(),
                prelude.compile_script(src.as_str().into()).err(),
            ] {
                assert_eq!(
                    err.unwrap().cause,
                    Cause::Unsupported(yu_syntax::SyntaxKind::IdentifierPattern),
                    "{src}"
                );
            }
        }
    }
    let dup = example.replace("((b))", "((a))");
    assert_eq!(
        prelude.compile_script(dup.into()).err().unwrap().cause,
        Cause::Duplicate("a".into())
    );
}
