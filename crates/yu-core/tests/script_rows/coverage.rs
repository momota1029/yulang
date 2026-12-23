//! §3b.3–4 and §5.2. Missing is a separate input, and every
//! default is evaluated in its own arm. Operations keep their key.
use super::*;

fn gap(source: &str) {
    let e = Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .err()
        .unwrap_or_else(|| panic!("accepted {source}"));
    assert_eq!(e.cause, Cause::NonExhaustiveCase, "{source}");
}

#[test]
fn distinct_defaults_can_cover_or_miss_the_same_absence() {
    for form in ["case", "catch"] {
        for (first, second) in [
            ("{a:true = true}", "{a:false = true}"),
            ("{a:true = true}", "{a:false}"),
            ("{a:true = true}", "{a:false = false}"),
        ] {
            let src = format!(
                "our pick r = {form} r:
    {first} -> 1
    {second} -> 0
pick {{}}
pick {{a:true,}}
pick {{a:false,}}"
            );
            check(&src, &[("pick", "{a?: bool} -> int")]);
            assert_eq!(
                compile(&src).run(&mut Vec::new(), 128).unwrap(),
                ["1", "1", "0"]
            );
        }
        gap(&format!(
            "our pick r = {form} r:
    {{a:true = false}} -> 1
    {{a:false = true}} -> 0"
        ));
        gap(&format!(
            "our pick r = {form} r:
    {{a:true = true}} if true -> 1
    {{a:true = false}} -> 2
    {{a:false = true}} -> 0"
        ));
    }
}

#[test]
fn a_conditional_arm_can_cover_the_present_part_only() {
    for form in ["case", "catch"] {
        gap(&format!(
            "our guarded r = {form} r:
    {{a:true = true}} if false -> 3
    {{a:true}} -> 1
    {{a:false}} -> 0"
        ));
        let src = format!(
            "our pick (r:{{a?:bool}}) = {form} r:
    {{a:true}} -> 1
    {{a:false = false}} -> 0
pick {{}}
pick {{a:true,}}
pick {{a:false,}}"
        );
        check(&src, &[("pick", "{a?: bool} -> int")]);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["0", "1", "0"]
        );
        gap(&format!(
            "our f (r:{{a?:bool,b?:bool}}) = {form} r:
    {{a, b:true = true}} -> 1
    {{b:false = true}} -> 0"
        ));
    }
}

#[test]
fn effectful_defaults_are_independent_across_arms() {
    let decl = "act q:
    our ask: () -> bool";
    let src = format!(
        "{decl}
our pick r = catch r:
    {{flag:(true | false) = q::ask()}} -> 3
catch (pick {{}}): q::ask(), k -> k true + k false
catch (pick {{flag:false,}}): q::ask(), k -> 0"
    );
    check(&src, &[("pick", "{flag?: bool} -> [q] int")]);
    assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["6", "3"]);
    gap(&format!(
        "{decl}
our f r = catch r:
    {{flag:true = q::ask()}} -> 1
    {{flag:false = q::ask()}} -> 0"
    ));
}

#[test]
fn normal_coverage_does_not_discharge_a_refutable_operation() {
    let src = "act q:
    our take: {a?:bool} -> int
our f r = catch q::take r:
    q::take {a:true = false}, k -> 1
    q::take {a:false = true}, k -> 2
catch (f {}): q::take _, k -> k 33
catch (f {a:true,}): q::take _, k -> 0";
    check(src, &[("f", "{a?: bool} -> [q] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["33", "1"]);
}

#[test]
fn overlapping_ranges_keep_their_tail_until_the_last_end() {
    let edge = "100000000000000000000000000000000000";
    for form in ["case", "catch"] {
        let src = format!(
            "our f r = {form} r:
    {{a:(..0 | 0..2 | 1..3 | 5..4), z:true}} -> 1
    {{a:(4..), z:true}} -> 2
    {{a:_, z:false}} -> 3
f {{a:1,z:true}}
f {{a:3,z:true}}
f {{a:4,z:true}}
f {{a:{edge},z:false}}"
        );
        check(&src, &[("f", "{a: int, z: bool} -> int")]);
        // Without the wildcard, a is optional and {z:true} misses.
        gap(&src.replace("{a:_, z:false}", "{z:false}"));
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["1", "1", "2", "3"]
        );
        gap(&format!(
            "our f r = {form} r:
    {{a:(..0 | 0..2 | 1..3 | 5..4), z:true}} -> 1
    {{a:(5..), z:true}} -> 2
    {{a:_, z:false}} -> 3"
        ));
    }
}

#[test]
fn defaults_with_a_sign_infer_before_a_call() {
    for form in ["case", "catch"] {
        let src = format!(
            "our read r = {form} r:
    {{a:(..0) = -2}} -> 1
    {{a:(1..)}} -> 0
read {{}}
read {{a:2,}}"
        );
        check(&src, &[("read", "{a?: int} -> int")]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["1", "0"]);
        gap(&format!(
            "our bad r = {form} r:
    {{a:(..0) = 2}} -> 1
    {{a:(1..) = -2}} -> 0"
        ));
    }
    check(
        "our neg r = catch r: {x = -1.25} -> x",
        &[("neg", "{x?: 'a} -> ('a | float)")],
    );
}

#[test]
fn a_missing_integer_is_neither_minus_infinity_nor_zero() {
    let src = "our f r = catch r:
    {n:(..0) = 4, flag:true} -> 1
    {n:(1..) = 2, flag:true} -> 2
    {flag:false} -> 3
f {flag:true,}
f {flag:true,n:0}
f {flag:false,}";
    check(src, &[("f", "{flag: bool, n?: int} -> int")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["2", "1", "3"]
    );
    gap(&src.replace("(1..) = 2", "(1..) = 0"));
}

#[test]
fn opened_constructors_in_products_cover_the_declared_tags() {
    let prefix = "enum light = red | amber | green\nuse light::*\nour f x t = case (x,t):";
    let src = format!(
        "{prefix} (_,red) -> 1, (_,amber) -> 2, (_,green) -> 3
(f 0 red, f 0 amber, f 0 green)"
    );
    check(&src, &[("f", "any -> light -> int")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["(1, 2, 3)"]
    );
    gap(&format!("{prefix} (_,red) -> 1, (_,green) -> 3"));
}

#[test]
fn tuple_payloads_and_guards_are_checked_under_their_own_tag() {
    let prefix = "our f x t = case (x,t):";
    let src = format!(
        "{prefix} (_,just (_, n)) -> n, (y,nil) -> y
(f 0 (just (true,3)), f 4 nil)"
    );
    check(&src, &[("f", "'a -> opt (any, 'b) -> ('a | 'b)")]);
    assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["(3, 4)"]);
    let src = format!(
        "{prefix} (_,just true) -> 1, (_,just false) -> 2, (_,nil) -> 3
(f 0 (just true), f 0 (just false), f 0 nil)"
    );
    check(&src, &[("f", "any -> opt bool -> int")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["(1, 2, 3)"]
    );
    gap(&format!("{prefix} (_, just true) -> 1, (_,nil) -> 3"));
    gap(&format!("{prefix} (_, just n) if n -> 1, (_,nil) -> 3"));
    gap(&format!("{prefix} (_, just n) -> 1"));
}

#[test]
fn a_top_level_enum_uses_the_same_payload_paths_as_a_product() {
    let src = r#"our tail (s:str) = case s.split_once " ":
    just (_, part) -> part
    nil -> "none"
(tail "a b", tail "x")"#;
    check(src, &[("tail", "str -> str")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [r#"("b", "none")"#]
    );
    gap("our f t = case t: just (_,true) -> 1, nil -> 0");
}

#[test]
fn constructor_arguments_use_the_declared_positions_or_record_labels() {
    let source = "enum shape:
    rect float float
    circle {r:float}
our area x = case x:
    shape::rect w h -> w*h
    shape::circle {r} -> r*r
our example b = area (if b: shape::rect 2.0 3.0 else: shape::circle {r:3.0})
(example true,example false)";
    for src in [
        source.to_owned(),
        source
            .replace("rect float float", "rect(float,float)")
            .replace("rect w h", "rect(w,h)")
            .replace("rect 2.0 3.0", "rect(2.0,3.0)"),
    ] {
        check(
            &src,
            &[("area", "shape -> float"), ("example", "bool -> float")],
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 256).unwrap(),
            ["(6.0, 9.0)"]
        );
    }
}

#[test]
fn closed_payload_patterns_are_checked_without_a_caller() {
    let source = "enum choice:
    pair bool int
    empty
our read x = case x:
    choice::pair true n -> n
    choice::pair false _ -> 0
    choice::empty -> 1";
    let src = format!("{source}\n(read (choice::pair true 42), read (choice::pair false 42))");
    check(&src, &[("read", "choice -> int")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 256).unwrap(),
        ["(42, 0)"]
    );
    gap(&source.replace("    choice::pair false _ -> 0\n", ""));
    let bad = source.replace("pair true n", "pair n");
    let e = Prelude::standard()
        .unwrap()
        .compile_script(bad.into())
        .err()
        .unwrap();
    assert_eq!(e.cause, Cause::Arity);
}

#[test]
fn closed_record_miss_checks_each_guard_and_body_without_running_it() {
    let prelude = Prelude::standard().unwrap();
    for (arm, name) in [
        ("{x:_} -> absent_body", "absent_body"),
        ("{x:_} if absent_guard -> 7", "absent_guard"),
        ("{x} if true -> missing", "missing"),
    ] {
        let src = format!("pub f()=case {{}}: {arm}, _ -> 0\nf()");
        let err = prelude.compile_script(src.clone().into()).err().unwrap();
        assert_eq!(err.cause, Cause::Unknown(name.into()), "{src}");
        assert_eq!(&src[err.range], name);
    }
    for arm in [
        "{x:_} if 3 -> 7",
        "{x:_} -> {my n:int=true; n}",
        // Even after a missing field, present fields keep their actual types.
        "{x, y:n} -> {my k:int=n; k}",
    ] {
        let src = format!("pub f()=case {{y:true,}}: {arm}, _ -> 0\nf()");
        assert!(prelude.compile_script(src.clone().into()).is_err(), "{src}");
    }
    for arm in ["{x:_} -> {say 99; 7}", "{x:_} if {say 99;true} -> 7"] {
        let src = format!("pub f()=case {{}}: {arm}, _ -> 0\nf()");
        check(&src, &[("f", "() -> [out] int")]);
        let mut out = Vec::new();
        assert_eq!(compile(&src).run(&mut out, 128).unwrap(), ["0"]);
        assert!(out.is_empty());
    }
}

#[test]
fn closed_record_miss_keeps_bindings_local_and_defaults_in_order() {
    // The absent x shadows the Boolean parameter only inside its own arm.
    // The following arm uses that parameter and can see the original record.
    let src = r#"pub f(x:bool)=case {y:4,}:
    {x, y:n} if x + n == 5 -> {say n; 7}
    {y:n} if x -> n
    _ -> 0
(f true, f false)"#;
    check(src, &[("f", "bool -> [out] int")]);
    let mut out = Vec::new();
    assert_eq!(compile(src).run(&mut out, 128).unwrap(), ["(4, 0)"]);
    assert!(out.is_empty());
    // The same default is reached only if it precedes the missing x.
    for (fields, scheme, expected_out) in [
        ("x, y = {say 9; 3}", "() -> int", ""),
        ("y = {say 9; 3}, x", "() -> [out] int", "9\n"),
    ] {
        let src = format!("pub f()=case {{}}: {{{fields}}} -> x + y, _ -> 4\nf()");
        check(&src, &[("f", scheme)]);
        let mut out = Vec::new();
        assert_eq!(compile(&src).run(&mut out, 128).unwrap(), ["4"]);
        assert_eq!(out, expected_out.as_bytes());
    }
    // A row that misses still cannot cover the empty input.
    gap("pub f()=case {}: {x:_} -> 7");
}
