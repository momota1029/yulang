//! §3b.3–4. First infer presence from all the arms, then check
//! the entire inferred input domain against the unguarded arms.
use super::*;

fn gap(src: &str) {
    let err = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .err()
        .unwrap_or_else(|| panic!("accepted {src}"));
    assert_eq!(err.cause, Cause::NonExhaustiveCase, "{src}");
}

#[test]
fn independent_omissions_need_an_empty_record_arm_even_without_calls() {
    for form in ["case", "catch"] {
        let head = format!("our f r = {form} r:\n    {{x}} -> x\n    {{y}} -> y");
        gap(&head);
        gap(&format!("{head}\nf {{x:1,}}"));
        gap(&format!("{head}\n    {{}} if true -> 0"));
        let src = format!(
            "{head}\n    {{}} -> 9
our left () = f {{x:1,}}
our right () = f {{y:2,}}
our absent () = f {{}}
left ()
right ()
absent ()
f {{x:3,y:4}}"
        );
        check(
            &src,
            &[
                ("f", "{x?: 'a, y?: 'b} -> ('a | 'b | int)"),
                ("left", "() -> int"),
                ("right", "() -> int"),
                ("absent", "() -> int"),
            ],
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["1", "2", "9", "3"]
        );
    }
}

#[test]
fn wildcard_and_omission_make_different_demands() {
    for form in ["case", "catch"] {
        let omitted = format!(
            "our f r = {form} r:
    {{a:true,b:true}} -> 1
    {{a:true,b:false}} -> 2
    {{a:false}} -> 0"
        );
        gap(&omitted);
        let explicit = omitted.replace("{a:false}", "{a:false,b:_}");
        let declared = omitted.replace("f r =", "f (r:{a:bool,b:bool}) =");
        for src in [&explicit, &declared] {
            check(src, &[("f", "{a: bool, b: bool} -> int")]);
        }
        let fallback = format!(
            "{omitted}
    {{a:true}} -> 3
our relay r = f r
our g () = relay {{a:true,}}
g ()
f {{a:false,}}
f {{a:true,b:false}}"
        );
        let ty = "{a: bool, b?: bool} -> int";
        check(&fallback, &[("f", ty), ("relay", ty), ("g", "() -> int")]);
        assert_eq!(
            compile(&fallback).run(&mut Vec::new(), 128).unwrap(),
            ["3", "0", "2"]
        );
    }
}

#[test]
fn guards_can_make_fields_optional_but_cannot_cover_absence() {
    let src = "our f r = case r:
    {a:true} -> 1
    {a:false} -> 2";
    for pat in ["_", "{}", "{b:_}", "{a:true = true}"] {
        gap(&format!("{src}\n    {pat} if true -> 3"));
    }
    check(
        &format!("{src}\n    {{a:_}} if false -> 3"),
        &[("f", "{a: bool} -> int")],
    );
}

#[test]
fn supplied_and_defaulted_subtrees_have_separate_domains() {
    let src = "our f r = case r:
    {child:{a:true,b:true}={a:true,b:true}} -> 1
    {child:{a:true,b:false}} -> 2
    {child:{a:false}} -> 0";
    gap(src);
    let fixed = format!(
        "{src}
    {{child:{{a:true}}}} -> 3
our g () = f {{child:{{a:true,}},}}
g ()
f {{}}
f {{child:{{a:true,b:false}},}}"
    );
    check(
        &fixed,
        &[
            ("f", "{child?: {a: bool, b?: bool}} -> int"),
            ("g", "() -> int"),
        ],
    );
    assert_eq!(
        compile(&fixed).run(&mut Vec::new(), 128).unwrap(),
        ["3", "1", "2"]
    );
}

#[test]
fn paths_do_not_collide_across_tuple_positions() {
    let src = "our f r = case r:
    ({a:true},{a:true}) -> 1
    ({a:true},{a:false}) -> 2
    ({a:false},{}) -> 0";
    gap(src);
    let fixed = format!(
        "{src}
    ({{a:true}},{{}}) -> 3
f ({{a:true,}},{{}})
f ({{a:false,}},{{a:true,}})"
    );
    check(&fixed, &[("f", "({a: bool}, {a?: bool}) -> int")]);
    assert_eq!(
        compile(&fixed).run(&mut Vec::new(), 128).unwrap(),
        ["3", "0"]
    );
}

#[test]
fn two_bit_fields_agree_with_enumerating_all_admitted_records() {
    // Independent reference: enumerate the input records, with
    // None for absence. Each entry gives the syntax, whether it
    // requires presence, and the hits on [absent, false, true].
    let cases = [
        ("", false, [true, true, true]),
        (":_", true, [false, true, true]),
        (":true", true, [false, false, true]),
        (":false", true, [false, true, false]),
        (":true = true", false, [true, false, true]),
        (":false = true", false, [false, true, false]),
    ];
    let prelude = Prelude::standard().unwrap();
    let record = |a: &str, b: &str| {
        let mut fields = Vec::new();
        if !a.is_empty() {
            fields.push(format!("a{a}"));
        }
        if !b.is_empty() {
            fields.push(format!("b{b}"));
        }
        format!("{{{}}}", fields.join(","))
    };
    for (a, need_a, aa) in cases {
        for (b, need_b, bb) in cases {
            for (c, need_c, cc) in cases {
                for (d, need_d, dd) in cases {
                    let xs = usize::from(need_a && need_c)..3;
                    let ys = usize::from(need_b && need_d)..3;
                    let covered = xs
                        .clone()
                        .all(|x| ys.clone().all(|y| (aa[x] && bb[y]) || (cc[x] && dd[y])));
                    let src = format!(
                        "our f r = case r:\n    {} -> 1\n    {} -> 2",
                        record(a, b),
                        record(c, d)
                    );
                    match prelude.compile_script(src.clone().into()) {
                        Ok(_) => assert!(covered, "accepted {src}"),
                        Err(e) => {
                            assert!(!covered, "{src}\n{e:?}");
                            assert_eq!(e.cause, Cause::NonExhaustiveCase, "{src}");
                        }
                    }
                }
            }
        }
    }
}
