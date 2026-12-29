//! §4.7, §5.2 and §7.3. The input computation and the remainder
//! after reinstalling a shallow handler are different rows.
use super::*;

const COLLECT: &str = "act nd:
    our branch: () -> bool
    our reject: () -> never
our collect(x: [nd] _) = catch x:
    nd::branch(), k -> collect(k true) + collect(k false)
    nd::reject(), _ -> []
    v -> [v]";
const TYPE: &str = "'a [nd, 'r] -> ['r] list 'a";

#[test]
fn recursive_empty_results_are_fresh_per_call_and_weak_per_binding() {
    for call in ["f (n-1)", "f(n-1)"] {
        let fresh = format!(
            "our f (n:int) = if n==0: [] else:
    my xs = {call}
    my ys = {call}
    my a: list int = xs
    my b: list str = ys
    []"
        );
        check(&fresh, &[("f", "int -> array 'a")]);
        for wrong in [
            fresh.replace(&format!("my ys = {call}"), "my ys = xs"),
            fresh.replace("(n:int) =", "(n:int): list int ="),
            fresh.replace("n==0: []", "n==0: [1]"),
        ] {
            let prelude = Prelude::standard().unwrap();
            for result in [
                prelude.inspect_script(wrong.as_str().into()).err(),
                prelude.compile_script(wrong.as_str().into()).err(),
            ] {
                assert_eq!(
                    result.unwrap_or_else(|| panic!("{wrong}")).cause,
                    Cause::InconsistentTypes,
                    "{wrong}"
                );
            }
        }
    }
}

#[test]
fn indexing_a_collector_preserves_its_residual_and_element() {
    let src = format!("{COLLECT}\nour first (x:[nd] _)=(collect x)[0]");
    check(
        &src,
        &[("collect", TYPE), ("first", "'a [nd, 'r] -> ['r] 'a")],
    );
    assert_eq!(
        compile(&format!("{src}\nfirst (nd::branch())"))
            .run(&mut Vec::new(), 128)
            .unwrap(),
        ["true"]
    );
    check("our read x=[[x]][0][0]", &[("read", "'a -> 'a")]);
}

#[test]
fn the_later_branch_runs_before_reading_the_first_answer() {
    let src = format!(
        "{COLLECT}
our first (x:[nd] _)=(collect x)[0]
act later:
    our observe: () -> int
our read ()=first (if nd::branch(): 42 else: later::observe())"
    );
    check(
        &src,
        &[
            ("collect", TYPE),
            ("first", "'a [nd, 'r] -> ['r] 'a"),
            ("read", "() -> [later] int"),
        ],
    );
    // Dropping the continuation bypasses the read. Both resumptions
    // below must restore the list prefix and read 42 independently.
    for (arm, expected) in [
        ("99", "99"),
        ("outer(k 99)", "42"),
        ("outer(k 99)+outer(k 100)", "84"),
    ] {
        let run = format!(
            "{src}\nmy outer(x:[later] _)=catch x: later::observe(),k -> {arm}\nouter (read())"
        );
        assert_eq!(compile(&run).run(&mut Vec::new(), 256).unwrap(), [expected]);
    }
}

#[test]
fn an_index_evaluates_both_operands_in_order() {
    let src = "act ask:
    our get: () -> int
act key:
    our at: () -> int
our read ()=[ask::get()][key::at()]";
    check(src, &[("read", "() -> [ask, key] int")]);
    let run = format!("{src}\ncatch (catch read(): ask::get(),k->k 42): key::at(),k->k 0");
    assert_eq!(compile(&run).run(&mut Vec::new(), 128).unwrap(), ["42"]);
    let stop = format!("{src}\ncatch (catch read(): ask::get(),_ -> 7): key::at(),_ -> 8");
    assert_eq!(compile(&stop).run(&mut Vec::new(), 128).unwrap(), ["7"]);
}

#[test]
fn pinned_list_elements_select_their_arithmetic_before_the_first_call() {
    let src = r#"our succ (xs:list int) = xs[0]+1
our scale (xs:array float) = xs[0]*2
our sum (xs:list (list rat)) = case xs: [[x,y],..] -> x+y, _ -> 0
our append (r:{v:list str}) = r.v[0]+"!"
(succ [4],scale [1.5],sum [[1/2,1/4]],append {v:["ok"],})"#;
    check(
        src,
        &[
            ("succ", "list int -> int"),
            ("scale", "array float -> float"),
            ("sum", "list (list rat) -> rat"),
            ("append", "{v: list str} -> str"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [r#"(5, 3.0, 3/4, "ok!")"#]
    );
}

#[test]
fn only_a_known_list_requires_an_integer_index_and_bounds_failure_is_fatal() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let src = "our read (xs:list int) i=xs[i]";
    check(src, &[("read", "list int -> int -> int")]);
    let bad = "our bad (xs:list int)=xs[false]";
    assert_eq!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
    assert!(
        matches!(compile(&format!("{src}\nread [3] 1")).run(&mut Vec::new(), 128),
        Err(RunError::Abort(msg)) if &*msg=="index 1 out of bounds for length 1")
    );
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script("our at xs i=xs[i]".into())
        .unwrap();
    assert_eq!(types, [("at".to_owned(), None)]);
}

#[test]
fn residual_is_determined_before_any_call_and_only_strips_raw_operations() {
    use yu_core::effect::{Mark, infer::Row};
    check(COLLECT, &[("collect", TYPE)]);
    let src = &format!(
        "{COLLECT}
our pick () = nd::branch()
our fail () = nd::reject()
our plain () = collect 4
plain()"
    );
    check(
        src,
        &[
            ("collect", TYPE),
            ("pick", "() -> [nd] bool"),
            ("fail", "() -> [nd] never"),
            ("plain", "() -> list int"),
        ],
    );
    let script = compile(src);
    assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["[4]"]);
    let schemes = script.schemes();
    let op = |i: usize| {
        schemes[i]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0)
            .into_iter()
            .next()
            .unwrap()
    };
    let raw = [op(1), op(2)];
    let tail = |marks| {
        schemes[0]
            .1
            .activate(&[], &[marks])
            .unwrap()
            .steps
            .remove(0)
    };
    assert_eq!(tail(Row::new()), Row::new());
    assert_eq!(tail(Row::from(raw.clone())), Row::new());
    let mut all = Row::new();
    for m in &raw {
        for w in [-1, 0, 1] {
            all.insert(Mark {
                weight: vec![0, w],
                ..m.clone()
            });
        }
    }
    let mut residual = all.clone();
    residual.retain(|m| m.weight != [0, 0]);
    assert_eq!(tail(all), residual);
}

#[test]
fn two_shots_preserve_protected_callbacks_and_forward_an_unrelated_request() {
    let src = &format!(
        r#"{COLLECT}
act ask:
    our get: () -> int
our forward f = collect (f())
our offered (f: _ -> [nd] _) = collect (f())
our raw () = forward (\x -> nd::branch())
our allowed () = offered (\x -> nd::branch())
our other () = collect (if nd::branch(): ask::get() else: 0)
catch raw(): nd::branch(), k -> k false
allowed()
my answer (x:[ask] _) = catch x: ask::get(), k -> answer (k 5)
answer (other())"#
    );
    check(
        src,
        &[
            ("collect", TYPE),
            ("forward", "(() -> ['e] 'a) -> ['e] list 'a"),
            ("offered", "(() -> ['e[nd]] 'a) -> ['e] list 'a"),
            ("raw", "() -> [nd] list bool"),
            ("allowed", "() -> list bool"),
            ("other", "() -> [ask] list int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[false]", "[true, false]", "[5, 0]"]
    );
}

#[test]
fn both_explicit_and_selected_recursive_methods_get_a_scheme_without_callers() {
    let defs = "our gather (x:[nondet] _) = nondet::list x
our dot (x:[nondet] _) = x.list";
    let ty = "'a [nondet, 'r] -> ['r] list 'a";
    check(defs, &[("gather", ty), ("dot", ty)]);
    let src = &format!(
        r#"{defs}
our first () = gather (if nondet::branch(): 1 else: 2)
our second () = dot (if nondet::branch(): "one" else: nondet::reject())
first()
second()"#
    );
    check(
        src,
        &[
            ("gather", ty),
            ("dot", ty),
            ("first", "() -> list int"),
            ("second", "() -> list str"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[1, 2]", r#"["one"]"#]
    );

    let src = "act nd:
    our pick: () -> bool
    our reject: () -> never
    our list(x:[nd] _) = catch x:
        pick(), k -> nd::list(k true) + nd::list(k false)
        reject(), _ -> []
        v -> [v]
our relay (x:[nd] _) = nd::list x
our collected () = (nd::pick()).list
collected()";
    check(src, &[("relay", TYPE), ("collected", "() -> list bool")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[true, false]"]
    );
    let pair = "our pair () = (nondet::branch()).list + (nondet::branch()).list
pair()";
    check(pair, &[("pair", "() -> list bool")]);
    assert_eq!(
        compile(pair).run(&mut Vec::new(), 128).unwrap(),
        ["[true, false, true, false]"]
    );
}

#[test]
fn each_activation_has_one_fresh_list_center_and_both_resumptions_share_it() {
    let src = &format!(
        r#"{COLLECT}
our a () = collect (if nd::branch(): 1 else: 2)
our b () = collect (if nd::branch(): true else: nd::reject())
our c () = collect (if nd::branch(): "text" else: 2)
a()
b()
c()"#
    );
    check(
        src,
        &[
            ("collect", TYPE),
            ("a", "() -> list int"),
            ("b", "() -> list bool"),
            ("c", "() -> list (int | str)"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[1, 2]", "[true]", r#"["text", 2]"#]
    );
    let src = "act q:
    our get: () -> int
our collect (x:[q] _) = catch x:
    q::get(), k -> collect(k 1) + collect(k 2)
    v -> [v]
our both () = collect (q::get() * 10 + q::get())
both()";
    check(
        src,
        &[
            ("collect", "'a [q, 'r] -> ['r] list 'a"),
            ("both", "() -> list int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[11, 12, 21, 22]"]
    );
}

#[test]
fn returning_a_handler_preserves_the_computation_port_and_residual() {
    let src = "our grab () = nondet::list
our f () = (grab()) (nondet::branch())
f()";
    check(
        src,
        &[
            ("grab", "() -> 'a [nondet, 'r] -> ['r] list 'a"),
            ("f", "() -> list bool"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[true, false]"]
    );
}

#[test]
fn append_shares_one_center_and_only_open_bounds_can_widen() {
    let src = "our add () = [1] + [true]
add()";
    check(src, &[("add", "() -> list (int | bool)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[1, true]"]
    );
    check(
        "our add (xs:list int) (ys:list int) = xs + ys",
        &[("add", "list int -> list int -> list int")],
    );
    let open = "our label (xs:list float) = [0] + xs\nlabel [7]";
    check(open, &[("label", "list float -> list float")]);
    assert_eq!(
        compile(open).run(&mut Vec::new(), 128).unwrap(),
        ["[0.0, 7.0]"]
    );
    for ty in ["bool", "rat", "float"] {
        for bad in [
            format!("our add (xs:list int) (ys:list {ty}) = xs + ys"),
            format!("our add (xs:list {ty}) (ys:list int) = xs + ys"),
            format!("my xs:list int = [1]\nmy ys:list {ty} = []\nxs + ys"),
            format!("my xs:list int = [1]\nmy ys:list {ty} = xs + []\nys"),
        ] {
            let err = Prelude::standard()
                .unwrap()
                .compile_script(bad.clone().into())
                .err()
                .unwrap_or_else(|| panic!("{bad}"));
            assert_eq!(err.cause, Cause::InconsistentTypes, "{bad}");
        }
    }
}

#[test]
fn constraints_reach_list_elements_and_reject_inconsistent_unused_definitions() {
    check(
        "our mix x = [1,x]\nour empty () = []",
        &[
            ("mix", "'a -> array ('a | int)"),
            ("empty", "() -> array 'a"),
        ],
    );
    let src = "my want (x:list int) = x
my also (x:list bool) = x
our split () = {my e = []; my f = e; my _ = want e; also f}
split()";
    check(src, &[("split", "() -> list bool")]);
    check(
        "our bad () = [true] + 1",
        &[(
            "bad",
            "() -> (('a | int) | array bool) where (('a | int) | array bool): Add",
        )],
    );
    for bad in [
        "my nil () = []
my want (x:list int) = x
my also (x:list bool) = x
our split () = {my e = nil(); my f = e; my _ = want e; also f}
split()",
        "our raw f = nondet::list (f())
our wrong () : [] list bool = raw (\\x -> nondet::branch())",
        "our bad () : [] list int = [true]",
        "our bad () : int = [1]",
        "our bad () : list int = 1",
        "our bad () = [true] + 1\nbad ()",
        "my want (xs:list int) = 0\nour bad () = want false",
        "my want (xs:list int) = xs\nour bad (v:list rat) = want v",
    ] {
        let e = Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .err()
            .unwrap_or_else(|| panic!("{bad}"));
        assert_eq!(e.cause, Cause::InconsistentTypes, "{bad}");
    }
}

#[test]
fn reopening_a_list_reader_keeps_the_element_in_the_result() {
    check(
        "our elem xs =
    my ys = xs + []
    opt::just ys[0]
our indirect xs = elem xs
our known() = elem [1]
our indirect2 (xs: list str) = indirect xs",
        &[
            ("elem", "list 'a -> opt 'a"),
            ("indirect", "list 'a -> opt 'a"),
            ("known", "() -> opt int"),
            ("indirect2", "list str -> opt str"),
        ],
    );
}

#[test]
fn fold_each_forwards_the_inferred_role_and_row_before_method_selection() {
    check(
        "our pick xs = xs.each\nour collect xs = (xs.each).list",
        &[
            ("pick", "'a -> [nondet] 'b where 'a: Fold(item = 'b)"),
            ("collect", "'a -> list 'b where 'a: Fold(item = 'b)"),
        ],
    );
    let src =
        "my each x = x + 100\n([1,2].each.list, (3..5).each.list, each 1, {each: true,}.each)";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 100).unwrap(),
        ["([1, 2], [3, 4, 5], 101, true)"]
    );
}

#[test]
fn list_cases_cover_lengths_and_share_the_element_type() {
    let src = "our first xs = case xs: [] -> 0, [x] -> x, [x,..] -> x
our last_item xs = case xs: [] -> 0, [..,x] -> x
our trim xs = case xs: [_,..middle,_] -> middle, _ -> []
(first [],first [2],first [3,4],last_item [3,4],trim ([1,2]+[3,4]),trim [1])";
    for spread in ["..", ".._", "..tail"] {
        let src = src.replace("[x,..]", &format!("[x,{spread}]"));
        check(
            &src,
            &[
                ("first", "list 'a -> ('a | int)"),
                ("last_item", "list 'a -> ('a | int)"),
                ("trim", "list 'a -> list 'a"),
            ],
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 256).unwrap(),
            ["(0, 2, 3, 4, [2, 3], [])"]
        );
    }
}

#[test]
fn projections_and_guards_run_only_after_the_length_test() {
    let src = "act read:
    pub get: () -> int
our first xs=case xs: [] -> read::get(), [x,..] -> x
my handle (x: [read] _) = catch x: read::get(),k -> k 42
my choose xs=case xs: [1,..] -> 10, [x,..] if x == 2 -> 20, _ -> 30
my pair xs=case xs: [(x,y),..] -> x+y, [] -> 0
(handle:first [],handle:first [3],choose [],choose [1],choose [2,3],pair [(4,5)])";
    check(src, &[("first", "list 'a -> [read] ('a | int)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["(42, 3, 30, 10, 20, 9)"]
    );
}

#[test]
fn list_cases_reject_gaps_and_duplicate_binders_even_if_unused() {
    let prelude = Prelude::standard().unwrap();
    for (arms, cause) in [
        ("[] -> 0, [x] -> x", Cause::NonExhaustiveCase),
        ("[] -> 0, [x,y,..] -> x", Cause::NonExhaustiveCase),
        ("[] -> 0, [x,..] if true -> x", Cause::NonExhaustiveCase),
        ("[x,..x] -> x, _ -> 0", Cause::Duplicate("x".into())),
        ("[x,..tail,..] -> x, _ -> 0", Cause::Arity),
    ] {
        let src = format!("our f xs = case xs: {arms}");
        for result in [
            prelude.inspect_script(src.as_str().into()).err(),
            prelude.compile_script(src.as_str().into()).err(),
        ] {
            assert_eq!(
                result.unwrap_or_else(|| panic!("{src}")).cause,
                cause,
                "{src}"
            );
        }
    }
}

#[test]
fn list_parameter_fixes_the_receiver_before_solving_callback_requirements() {
    for item in ["'a", "_"] {
        let source = format!("pub show_all (xs: list {item}) = xs.map (\\x -> x.show)");
        check(
            &source,
            &[("show_all", "list 'a -> list str where 'a: Display")],
        );
        let run = format!("{source}\n(show_all [1,2], show_all [true,false])");
        assert_eq!(
            compile(&run).run(&mut Vec::new(), 256).unwrap(),
            [r#"(["1", "2"], ["true", "false"])"#]
        );
    }
    check(
        "act ask:
    pub get: () -> int
pub map_all (items: list 'elem) f = items.map f
pub produce () = map_all [1,2] (\\x -> ask::get())",
        &[
            ("map_all", "list 'a -> ('a -> ['e] 'b) -> ['e] list 'b"),
            ("produce", "() -> [ask] list int"),
        ],
    );
}

#[test]
fn list_parameter_shares_named_centers_but_not_holes() {
    let source = "pub first (xs:list _) (ys:list _) = xs
my xs:list int = [1,2]
my ys:list str = [\"a\"]
first xs ys";
    assert_eq!(
        compile(source).run(&mut Vec::new(), 128).unwrap(),
        ["[1, 2]"]
    );
    let prelude = Prelude::standard().unwrap();
    for wrong in [
        source.replace("list _", "list 'e"),
        source.replace("first xs ys", "first true ys"),
    ] {
        for result in [
            prelude.inspect_script(wrong.as_str().into()).err(),
            prelude.compile_script(wrong.as_str().into()).err(),
        ] {
            assert_eq!(
                result.unwrap_or_else(|| panic!("{wrong}")).cause,
                Cause::InconsistentTypes,
                "{wrong}"
            );
        }
    }
}

#[test]
fn a_record_pattern_in_a_list_reads_the_actual_fields_across_calls() {
    let src = r#"my first xs = case xs: [{x}] -> x, _ -> 0
my relay xs = first xs
my a:list {x:int}=[{x:3,}]
my $p:list {x:int}=[{x:5,}]
(first a, relay $p)"#;
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["(3, 5)"]);
    let typed = src.replace("first xs =", "first(xs:list {x:int}) =");
    let wider = typed.replace(
        "a:list {x:int}=[{x:3,}]",
        "a:list {x:int,y:bool}=[{x:3,y:true}]",
    );
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(wider.into())
            .is_err()
    );
}

#[test]
fn declared_list_rows_keep_both_bounds_and_shared_variables_when_forwarded() {
    let src = r#"our first(xs:list {v:int})=xs[0].v
our relay xs=first xs
our inner(xs:array ({v:'a},int))=xs[0].0.v
our again xs=inner xs
(relay [{v:3,extra:true}],again [({v:"ok",},4)],again [({v:5,},6)])"#;
    check(
        src,
        &[
            ("first", "list {v: int} -> int"),
            ("relay", "list {v: int} -> int"),
            ("inner", "array ({v: 'a}, int) -> 'a"),
            ("again", "array ({v: 'a}, int) -> 'a"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [r#"(3, "ok", 5)"#]
    );
}

#[test]
fn an_existing_list_cannot_change_a_fixed_record_or_tuple_center() {
    let lib = Prelude::standard().unwrap();
    for (target, source, value) in [
        ("{v:int}", "{v:any}", "{v:1,}"),
        ("{v:any}", "{v:int}", "{v:1,}"),
        ("{v:int}", "{v:float}", "{v:1.0,}"),
        ("(float,bool)", "(int,bool)", "(1,true)"),
        ("({v:any},int)", "({v:any,w:int},int)", "({v:true,w:2},1)"),
        ("{v:list {n:int}}", "{v:list {n:any}}", "{v:[{n:1,}],}"),
    ] {
        for callee in ["take", "relay"] {
            let src = format!(
                "our take(xs:list {target})=42\nour relay ys=take ys\nour bad ()={{my a:list {source}=[{value}]; {callee} a}}"
            );
            assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
            assert!(lib.inspect_script(src.clone().into()).is_err(), "{src}");
        }
    }
}

#[test]
fn a_tuple_in_an_input_list_keeps_its_ports_across_wrapper_functions() {
    let src = r#"our rev (items:list (_,_)) = items.fold []: \s (k,v) -> s + [(v,k)]
our via xs = rev xs
our select (xs:list (_,_)) = xs[0]
our caller xs = select xs
say: via [((1,2),"a"), ((0,0),"no")]
say: via []
say: caller [(7, "ok")]"#;
    check(
        src,
        &[
            ("rev", "list ('a, 'b) -> list ('b, 'a)"),
            ("via", "list ('a, 'b) -> list ('b, 'a)"),
            ("select", "list ('a, 'b) -> ('a, 'b)"),
            ("caller", "list ('a, 'b) -> ('a, 'b)"),
        ],
    );
    let mut output = Vec::new();
    compile(src).run(&mut output, 128).unwrap();
    assert_eq!(output, b"[(a, (1, 2)), (no, (0, 0))]\n[]\n(7, ok)\n");
    for bad in [
        "our gather (xs:list (_,_)) = xs\nsay: gather [(1,2,3)]",
        "our gather (xs:list (int,_)) = xs\nsay: gather [(\"a\",2)]",
    ] {
        assert!(
            Prelude::standard()
                .unwrap()
                .compile_script(bad.into())
                .is_err(),
            "{bad}"
        );
    }
}
