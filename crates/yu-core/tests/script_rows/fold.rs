//! §3c.1 and §6.2. Fold implementations, their callback rows and
//! association of the item type are visible before specialization.
use super::*;

const DUO: &str = r#"struct duo 'a { left: 'a, right: 'a } with:
    impl Fold:
        type item = 'a
        our p.fold z f = f (f (f z p.right) p.left) p.right"#;

#[test]
fn the_two_stages_are_distinct_and_only_the_last_argument_runs_them() {
    use yu_core::effect::infer::Row;
    let src = "our reduce xs z f = xs.fold z f
our alias xs z f = reduce xs z f
our partial xs = xs.fold
our a () = junction::or()
our b () = nondet::branch()";
    let ty = "'a -> 'b -> (('b | 'c) -> ['e] 'd -> ['e1] 'c) -> ['e, 'e1] ('b | 'c) where 'a: Fold(item = 'd)";
    check(
        src,
        &[
            ("reduce", ty),
            ("alias", ty),
            ("partial", ty),
            ("a", "() -> [junction] bool"),
            ("b", "() -> [nondet] bool"),
        ],
    );
    let s = compile(src);
    let schemes = s.schemes();
    let cb: Vec<_> = schemes[3..]
        .iter()
        .enumerate()
        .map(|(i, (_, f))| {
            let mut row = f.activate(&[], &[Row::new()]).unwrap().steps.remove(0);
            let mut m = row.iter().next().unwrap().clone();
            m.weight = vec![i as i64 + 1, -2];
            row.insert(m);
            row
        })
        .collect();
    let both = cb.iter().flatten().cloned().collect::<Row>();
    for (_, f) in &schemes[..3] {
        let active = f
            .activate(&cb, &[Row::new(), Row::new(), Row::new()])
            .unwrap();
        assert_eq!(active.steps, [Row::new(), Row::new(), both.clone()]);
    }
}

#[test]
fn primitive_evidence_reaches_the_body_through_the_accumulator_cycle() {
    let src = r#"our total xs = xs.fold 0 (\s x -> s + x)
our one () = total [1,2]
our mixed () = total [1.5,2.5]
our r () = total (1..3)
one()
mixed()
r()
total []
total (1..10000)"#;
    check(
        src,
        &[
            (
                "total",
                "'a -> ('b | int) where 'a: Fold(item = 'b), ('b | int): Add",
            ),
            ("one", "() -> int"),
            ("mixed", "() -> float"),
            ("r", "() -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["3", "4.0", "6", "0", "50005000"]
    );
    let src = r#"our batch xs = xs.fold [] (\s x -> s + [x])
our product xs = xs.fold 1 (\s x -> s * x)
our ratio xs = xs.fold 100 (\s x -> s / x)
batch [1,2,3]
product [3,5,7]
ratio [2,4]"#;
    check(
        src,
        &[
            ("batch", "'a -> list 'b where 'a: Fold(item = 'b)"),
            (
                "product",
                "'a -> ('b | int) where 'a: Fold(item = 'b), ('b | int): Mul",
            ),
            (
                "ratio",
                "'a -> ('b | int) where 'a: Fold(item = 'c), ('b | 'c | int): Div(out = 'b)",
            ),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[1, 2, 3]", "105", "25/2"]
    );
    let bad = r#"our total xs = xs.fold 0 (\s x -> s + x)
our bad () = total [true]"#;
    assert_eq!(
        compile(bad).schemes().last().unwrap().1.to_string(),
        "() -> ('a | int | bool) where ('a | int | bool): Add"
    );
    let bad = format!("{bad}\nbad ()");
    let error = Prelude::standard()
        .unwrap()
        .compile_script(bad.into())
        .err()
        .unwrap();
    assert_eq!(error.cause, Cause::InconsistentTypes);
}

#[test]
fn a_concrete_receiver_needs_evidence_even_in_an_unused_function() {
    for source in [
        "our total xs = xs.fold 0 (\\s x -> s + x)\nour bad () = total true",
        "our bad (xs: int) = xs.fold 0 (\\s x -> s + x)",
        "our bad () = (each false).list",
        "our bad () = (each ()).list",
    ] {
        let e = Prelude::standard()
            .unwrap()
            .compile_script(source.into())
            .err()
            .unwrap_or_else(|| panic!("{source}"));
        assert_eq!(e.cause, Cause::InconsistentTypes, "{source}");
    }
}

#[test]
fn calls_and_loops_follow_the_dictionary_including_repeated_items() {
    let src = format!(
        r#"{DUO}
our gather a b = (each (duo {{left:a,right:b}})).list
our visit () = (duo {{left:1,right:2}}).fold 0 (\s x -> s*10+x)
gather 3 5
visit()
my p = duo {{left:4,right:7}}
for x in p:
    if x == 7: next
    say x
for x in p:
    say x
    last
if any p == 4: 1 else: 0
my reduce = p.fold 1
reduce (\s x -> s + x)"#
    );
    check(
        &src,
        &[
            ("gather", "'a -> 'b -> list ('a | 'b)"),
            ("visit", "() -> int"),
        ],
    );
    let mut stdout = Vec::new();
    assert_eq!(
        compile(&src).run(&mut stdout, 128).unwrap(),
        ["[5, 3, 5]", "212", "()", "()", "1", "19"]
    );
    assert_eq!(stdout, b"4\n7\n");
}

#[test]
fn standalone_impl_renames_the_parameter_and_is_checked_even_when_unused() {
    let src = r#"struct box 'a { value: 'a }
impl Fold (box 'v):
        type item = 'v
        our xs.fold z f = f z xs.value
our f x = (each (box {value:x})).list
f 9"#;
    check(src, &[("f", "'a -> list 'a")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["[9]"]);
    let bad = "struct pair 'a 'b { left:'a, right:'b } with:
    impl Fold:
        type item = 'a
        our p.fold z f = f z p.right";
    let error = |s: &str| {
        Prelude::standard()
            .unwrap()
            .compile_script(s.into())
            .err()
            .unwrap()
    };
    let e = error(bad);
    assert_eq!(e.cause, Cause::InconsistentTypes);
    assert_eq!(&bad[e.range], ".right");
    for wrong in ["f z p.missing", "p.left", "f 1 p.left", "z z", "f z"] {
        let _ = error(&bad.replace("f z p.right", wrong));
    }
    let duplicate =
        format!("{DUO}\nimpl Fold (duo 't):\n    type item = 't\n    our d.fold z _ = z");
    compile(&duplicate);
    for usage in [
        "(each p).list",
        "p.fold 0 (\\s x -> s+x)",
        "for x in p: say x",
    ] {
        let src = format!("{duplicate}\nmy p = duo {{left: 1,right: 3}}\n{usage}");
        assert_eq!(error(&src).cause, Cause::Ambiguous("Fold".into()));
    }
}

#[test]
fn shallow_resumptions_restore_the_per_branch_accumulator() {
    let src = r#"our step s =
    my b = nondet::branch()
    \x -> if b: x else: s
our first xs = (xs.fold 0 step).list
our second xs = (xs.fold 0 (\s x -> if nondet::branch(): s+x else: s)).list
our via_queue xs = (xs.fold 0 (\s x -> if nondet::branch(): s+x else: s)).once
first [1,2]
second [1,2,3]
via_queue (1..3)"#;
    check(
        src,
        &[
            ("step", "'a -> [nondet] 'b -> ('a | 'b)"),
            ("first", "'a -> list ('b | int) where 'a: Fold(item = 'b)"),
            (
                "second",
                "'a -> list ('b | int) where 'a: Fold(item = 'b), ('b | int): Add",
            ),
            (
                "via_queue",
                "'a -> opt ('b | int) where 'a: Fold(item = 'b), ('b | int): Add",
            ),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[2, 1, 2, 0]", "[6, 3, 4, 1, 5, 2, 3, 0]", "opt::just 6"]
    );
}

#[test]
fn fold_map_opens_the_step_row_at_application() {
    let src = r"our transform xs f = xs.map f
our partial xs = xs.map
our choose xs = transform xs (\x -> (x,nondet::branch()))";
    let method = "'a -> ('b -> ['e] 'c) -> ['e] list 'c where 'a: Fold(item = 'b)";
    check(
        src,
        &[
            ("transform", method),
            ("partial", method),
            (
                "choose",
                "'a -> [nondet] list ('b, bool) where 'a: Fold(item = 'b)",
            ),
        ],
    );
}
