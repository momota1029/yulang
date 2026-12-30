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
fn a_closed_product_or_option_cannot_leave_an_unresolved_fold() {
    let lib = Prelude::standard().unwrap();
    for ty in ["(int,int)", "{n:int}", "opt int"] {
        for use_site in [
            r"x.fold 0 (\s _ -> s+1)",
            r"x.map (\v -> v)",
            "(each x).list",
        ] {
            let source = format!("pub f(x:{ty})={use_site}\n0");
            let e = lib
                .compile_script(source.clone().into())
                .err()
                .expect(&source);
            assert_eq!(e.cause, Cause::InconsistentTypes, "{source}");
        }
    }
}

#[test]
fn a_later_field_cannot_replace_fold_selected_in_the_definition() {
    let lib = Prelude::standard().unwrap();
    for (field, call) in [
        (r"{fold: \z f -> f z 12,}", r"x.fold 0 (\s v -> v)"),
        (r"{map: \f -> f 12,}", r"x.map (\v -> v)"),
    ] {
        let known = format!("my x={field}\n{call}");
        assert_eq!(compile(&known).run(&mut vec![], 128).unwrap(), ["12"]);
        let source = format!("my get x={call}\nget {field}");
        let e = lib
            .compile_script(source.clone().into())
            .err()
            .expect(&source);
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

#[test]
fn constructor_accumulators_keep_the_empty_seed_and_visit_each_item_once() {
    let source = r#"my x:opt int = just 1
my hold (s:opt int) (y:str) = s
say: [].fold x hold
say: ["x"].fold (just 1) (\s x -> s)
my step s i =
    say i
    case s:
        nil -> just i
        just j -> if i < 0: nil else: just (j+i)
my reduce xs = xs.fold nil
say: reduce [] step
say: reduce [2,3,-1,4,5] step
my a:array int = [1,2]
say: a.fold (just 5) step
say: (2..4).fold nil step"#;
    let mut out = Vec::new();
    compile(source).run(&mut out, 4096).unwrap();
    assert_eq!(
        out,
        b"just 1\njust 1\nnil\n2\n3\n-1\n4\n5\njust 9\n1\n2\njust 8\n2\n3\n4\njust 9\n"
    );
}

#[test]
fn constructor_transitions_can_reveal_the_type_of_another_empty_field() {
    let src = r#"my step emit (a,b,rows) i =
    say i
    case a:
        nil -> (just {first:i,},b,rows)
        just x -> case b:
            nil -> (a,just i,rows)
            just y -> (a,b,emit rows (x.first+y+i))
my collect z f xs = xs.fold (nil,nil,z) (step f)
my add rows x = rows+[(x,[x])]
my go xs = collect [] add xs
say: go []
say: go [1]
say: go [1,2]
say: go [1,2,3,4]
my $calls = 0
my bound i =
    &calls = $calls+1
    i
say: go ((bound 1)..(bound 4))
say $calls"#;
    let mut out = Vec::new();
    compile(src).run(&mut out, 512).unwrap();
    let early =
        "(nil, nil, [])\n1\n(just {first: 1}, nil, [])\n1\n2\n(just {first: 1}, just 2, [])\n";
    let full = "1\n2\n3\n4\n(just {first: 1}, just 2, [(6, [6]), (7, [7])])\n";
    assert_eq!(out, format!("{early}{full}{full}2\n").as_bytes());
}

#[test]
fn a_rebuilt_function_field_survives_the_guarded_first_step() {
    let src = r#"struct state 'a {apply:int -> int, value:'a}
my plus (x:int) (y:int) = x+y
my run delta (xs:list int) =
    my start = state {apply:plus 4, value:0}
    my final = xs.fold start: \s k ->
        say k
        state {apply:s.apply, value:if k < 2: delta else: k}
    final.apply final.value
say: run 17 []
say: run 17 [1]
say: run 17 [1,2]"#;
    let mut out = Vec::new();
    compile(src).run(&mut out, 512).unwrap();
    assert_eq!(out, b"4\n1\n21\n1\n2\n6\n");

    let lists = src
        .replace("int -> int", "int -> list int")
        .replace("= x+y", "= [x+y]");
    out.clear();
    compile(&lists).run(&mut out, 512).unwrap();
    assert_eq!(out, b"[4]\n1\n[21]\n1\n2\n[6]\n");
}

#[test]
fn constructor_prefix_keeps_the_instance_projection_order() {
    let src = r#"struct duo 'a {left:'a,right:'a} with:
    impl Fold:
        type item = 'a
        our p.fold z f = f (f (f z p.right) p.left) p.right
my f step (s,a) i = case s:
    nil -> (just {rows:i,},a)
    just dims -> (s,step a i)
my collect z step xs = xs.fold (nil,z) (f step)
my add a x = a+[(x,x)]
say: collect [] add (duo {left:5,right:8})"#;
    let mut out = Vec::new();
    compile(src).run(&mut out, 128).unwrap();
    assert_eq!(out, b"(just {rows: 8}, [(5, 5), (8, 8)])\n");
}

#[test]
fn constructor_payloads_and_sibling_slots_are_independent() {
    let source = r#"my add s i = case s:
    nil -> just (i,1)
    just (v,n) -> just (v+i,n+1)
say: [1,2,3].fold nil add
my collect s i = case s:
    nil -> just [[i]]
    just xss -> just (xss+[[i]])
say: (1..3).fold nil collect
my swap (a,b) _ = (b,a)
say: [1,2,3].fold (nil,just 2) swap
say: [0].fold (just 1,just 2) swap
my append s i = {val:just i,total:s.total+i}
my r = [1,2,3].fold {val:nil,total:0} append
say: (r.val,r.total)"#;
    let mut out = Vec::new();
    compile(source).run(&mut out, 4096).unwrap();
    assert_eq!(
        out,
        b"just (6, 3)\njust [[1], [2], [3]]\n(just 2, nil)\n(just 2, just 1)\n(just 3, 6)\n"
    );
}

#[test]
fn constructor_layout_uses_nominal_identity_and_replays_the_captured_branch() {
    let source = r#"enum status 'a = disabled | ready 'a | done
my consume s x = case s:
    status::disabled -> status::ready x
    status::ready _ -> status::done
    status::done -> status::disabled
say: case [1,2,3,4].fold status::disabled consume:
    status::disabled -> 0
    status::ready v -> v
    status::done -> -1
my step s x = if nondet::branch(): just x else: s
my run xs = case xs.fold nil step:
    nil -> 0
    just y -> y
say: (run [1,2,3]).list"#;
    let mut out = Vec::new();
    compile(source).run(&mut out, 4096).unwrap();
    assert_eq!(out, b"4\n[3, 2, 3, 1, 3, 2, 3, 0]\n");
    let bad = r#"my bad (s:opt int) (x:int) = just "x"
say: [1,2].fold (just 4) bad"#;
    let err = Prelude::standard()
        .unwrap()
        .compile_script(bad.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn constructor_snapshots_preserve_reads_across_assignment_and_early_exits() {
    let source = r#"my $x = just 1
my saved = $x
&x = nil
say saved
say $x
&x = just 7
say $x
my $s:opt int = nil
for i in 1..3:
    &s = case $s:
        nil -> just i
        just j -> just (j+i)
say $s
my maybe b = sub:
    if b: return (just 1)
    nil
say: maybe true
say: maybe false
my state = [1,2].fold (just (just 0)) (\s x -> just (just x))
say: case state:
    nil -> 0
    just x -> case x:
        nil -> 1
        just v -> v"#;
    let mut out = Vec::new();
    compile(source).run(&mut out, 4096).unwrap();
    assert_eq!(out, b"just 1\nnil\njust 7\njust 6\njust 1\nnil\n2\n");
}

#[test]
fn user_dictionary_delegation_runs_once_through_every_consumer() {
    let src = r#"struct bag 'a { xs:list 'a }
impl Fold (bag 'x):
    type item = 'x
    our b.fold z f = b.xs.fold z f
my b = bag {xs:[3,1,3]}
my total s x = s+x
say: b.fold 0 total
say: b.map: \x -> x+1
say: (each b).list
for x in b: say x"#;
    let mut output = Vec::new();
    compile(src).run(&mut output, 128).unwrap();
    assert_eq!(output, b"7\n[4, 2, 4]\n[3, 1, 3]\n3\n1\n3\n");
}

#[test]
fn associated_tuple_items_preserve_both_parameters_before_execution() {
    let src = r#"struct duo 'k 'v {key:'k, value:'v} with:
    impl Fold:
        type item = ('k,'v)
        our p.fold z f = f z (p.key,p.value)
our collect x = (each (duo {key:x, value:"ok"})).list
our get_key x = (duo {key:x, value:"ok"}).fold 0: \s p -> s + p.0
say: collect 1
say: get_key 2"#;
    check(
        src,
        &[
            ("collect", "'a -> list ('a, str)"),
            ("get_key", "'a -> ('a | int) where ('a | int): Add"),
        ],
    );
    let mut output = Vec::new();
    compile(src).run(&mut output, 128).unwrap();
    assert_eq!(output, b"[(1, ok)]\n2\n");
}

#[test]
fn check_the_whole_dictionary_even_if_no_one_calls_it() {
    let types = Cause::InconsistentTypes;
    let output = Cause::UndeclaredEffect("out".into());
    for (cause, src) in [
        (
            &types,
            "struct duo 'k 'v { key:'k, value:'v } with:
    impl Fold:
        type item = ('k,'v)
        our p.fold z f = f z (p.value,p.key)",
        ),
        (
            &types,
            "struct bag 'a { xs:list 'a } with:
    impl Fold:
        type item = 'a
        our p.fold z f = p.xs.fold 1 f",
        ),
        (
            &types,
            "struct bag 'a { xs:list 'a } with:
    impl Fold:
        type item = 'a
        our p.fold z f = f z 3",
        ),
        (
            &types,
            "struct reader 'a 'e { x:'a, observe:'a -> ['e] bool } with:
    impl Fold:
        type item = 'a
        our p.fold z f =
            if p.observe p.x: f z p.x
            else: z",
        ),
        (
            &output,
            "struct bag 'a { xs:list 'a } with:
    impl Fold:
        type item = 'a
        our p.fold z f =
            say 1
            p.xs.fold z f",
        ),
    ] {
        let e = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap_or_else(|| panic!("accepted {src}"));
        assert_eq!(&e.cause, cause, "{src}");
    }
}
