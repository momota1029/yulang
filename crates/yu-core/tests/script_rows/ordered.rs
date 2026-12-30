//! §8.5. These scripts use only the public modules. In particular no test
//! assumes a Rust representation for the persistent nodes.
use super::*;
use std::collections::BTreeMap;

fn interpreter(src: &str) -> String {
    let mut out = Vec::new();
    compile(src).run(&mut out, 512).unwrap();
    String::from_utf8(out).unwrap()
}

fn output(src: &str) -> String {
    let (script, program) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap_or_else(|e| panic!("{src}\n{e:?}"));
    let mut expected = Vec::new();
    script.run(&mut expected, 512).unwrap();
    assert_eq!(program.run(512).unwrap(), expected, "{src}");
    assert_eq!(program.observe(512).unwrap().0, expected, "{src}");
    String::from_utf8(expected).unwrap()
}

#[test]
fn a_library_accessor_need_not_construct_a_value() {
    assert_eq!(output("my size = std::data::map::size\nsay 7"), "7\n");
    assert_eq!(output("my size = std::data::set::size\nsay 9"), "9\n");
}

#[test]
fn comparison_order_survives_rotations_and_successor_selection() {
    let src = r#"use std::data::map::*
my lt x y =
    say (x,y)
    x < y
my a = from_list lt [(3,"c"),(1,"a"),(2,"b"),(4,"d")]
say: to_list a
my b = remove a 2
say: to_list b
say: to_list a
say: get b 3
say: contains b 2"#;
    assert_eq!(
        output(src),
        concat!(
            "(1, 3)\n(2, 3)\n(2, 1)\n(1, 2)\n(4, 2)\n(2, 4)\n(4, 3)\n(3, 4)\n",
            "[(1, a), (2, b), (3, c), (4, d)]\n",
            "(2, 2)\n(2, 2)\n[(1, a), (3, c), (4, d)]\n",
            "[(1, a), (2, b), (3, c), (4, d)]\n",
            "(3, 3)\n(3, 3)\njust \"c\"\n(2, 3)\n(2, 1)\n(1, 2)\nfalse\n"
        )
    );
}

#[test]
fn same_key_replaces_the_representative_and_keeps_the_old_version() {
    let src = r#"use std::data::map::*
my lt a b = a.0 < b.0
my start = from_list lt []
say: get start (1,"absent")
say: contains start (1,"absent")
my original = insert start (2,"old") 7
my changed = insert original (2,"new") 42
say: get changed (2,"search")
say: to_list changed
say: to_list original
say: to_list (remove changed (2,"probe"))
say: size changed
say: size start"#;
    assert_eq!(
        output(src),
        "nil\nfalse\njust 42\n[((2, new), 42)]\n[((2, old), 7)]\n[]\n1\n0\n"
    );
    let set = r#"use std::data::set::*
my lt a b = a.0 < b.0
my s = from_list lt [(2,"old"),(1,"first"),(2,"new")]
say: to_list s
say: get s (2,"search")
say: size (insert s (2,"end"))
say: contains s (1,"?")
say: to_list (remove s (2,"?"))
say: size (empty lt)"#;
    assert_eq!(
        output(set),
        "[(1, first), (2, new)]\njust (2, \"new\")\n2\ntrue\n[(1, first)]\n0\n"
    );
}

#[test]
fn replacing_a_callback_keeps_each_versions_own_capture() {
    let src = r#"use std::data::map::*
my less (a:int) (b:int) = a < b
my plus (x:int) (n:int) = x+n
my first = insert (empty less) 4 (plus 8)
my next_map = insert first 4 (plus 5)
my evaluate m k n = case get m k:
    just f -> f n
    nil -> 0
say: size next_map
say: evaluate next_map 4 3
say: evaluate first 4 2
say: evaluate (remove next_map 4) 4 1"#;
    assert_eq!(output(src), "1\n8\n10\n0\n");
}

#[test]
fn a_callback_returned_through_a_map_preserves_the_callers_grant() {
    let prefix = r#"act ask:
    our get: () -> int
my inc a n = a+n+ask::get()
my lt x y=x<y
use std::data::map::*
my pack f=insert (empty lt) 1 f
my again v=insert v 2 (inc 20)
"#;
    let hidden = format!(
        "{prefix}{}",
        r#"my a=again (pack (inc 10))
my view m =
    catch (case get m 1: just f -> f 3, _ -> 0):
        ask::get(), k -> k 2"#
    );
    let err = Prelude::standard()
        .unwrap()
        .compile_script(format!("{hidden}\nview a").into())
        .err()
        .expect("the callback is hidden from the local handler");
    assert!(matches!(err.cause, Cause::Unhandled(_)));
    assert_eq!(
        output(&format!(
            "{hidden}\nsay: catch (view a):\n    ask::get(), k -> k 1"
        )),
        "14\n"
    );

    let exposed = format!(
        "{prefix}{}",
        r#"my view (f:int -> [ask] int) =
    my v=again (pack f)
    catch (case get v 1: just f -> f 3, _ -> 0):
        ask::get(), k -> k 2
say: catch (view (inc 10)):
    ask::get(), k -> k 1"#
    );
    assert_eq!(output(&exposed), "15\n");
}

#[test]
fn passing_a_tree_back_to_its_caller_releases_only_that_crossing() {
    let prefix = r#"act ask:
    our get: () -> int
my inc a n = a+n+ask::get()
my lt x y=x<y
use std::data::map::*
my pack f = insert (insert (empty lt) 1 f) 2 (inc 20)
my again v = v
my m = again (again (pack (inc 10)))
"#;
    let read = "case get m 1: just r -> r 3, _ -> 0";
    let direct = format!("{prefix}say: catch ({read}):\n    ask::get(), k -> k 1");
    assert_eq!(output(&direct), "14\n");
    let hidden =
        format!("{prefix}my inside m =\n    catch ({read}):\n        ask::get(), k -> k 2");
    let err = Prelude::standard()
        .unwrap()
        .compile_script(format!("{hidden}\ninside m").into())
        .err()
        .expect("an inner function cannot handle a hidden field");
    assert!(matches!(err.cause, Cause::Unhandled(_)));
    assert_eq!(
        output(&format!(
            "{hidden}\nsay: catch (inside m):\n    ask::get(), k -> k 1"
        )),
        "14\n"
    );
}

#[test]
fn folding_a_map_built_from_pairs_calls_the_selected_capture() {
    let src = r#"use std::data::map::*
my lt x y=x<y
my plus (x:int) (n:int) = x+n
my xs = [(3,plus 30),(1,plus 10),(4,plus 40),(2,plus 20),(3,plus 9)]
my m = from_list lt xs
my evaluate m k x = case get m k: just f -> f x, _ -> 0
say: size m
say: evaluate m 3 10
say: fold m 0 (\sum p -> sum*10 + p.1 p.0)
say: evaluate m 1 2"#;
    assert_eq!(output(src), "4\n19\n13364\n12\n");
}

#[test]
fn a_callback_stored_in_the_first_fold_step_keeps_its_effect() {
    let src = r#"act ask:
    our get: () -> int
my add a x = a+x+ask::get()
use std::data::map::*
my lt a b = a<b
my wrap f = from_list lt [(1,f),(2,add 30)]
my same x=x
my m=same (wrap (add 8))
say: catch (case get m 1: just f -> f 3, _ -> 0):
    ask::get(), k -> k 7"#;
    assert_eq!(output(src), "18\n");
    let missing = src.split_once("say: catch").unwrap().0;
    let err = Prelude::standard()
        .unwrap()
        .compile_script(format!("{missing}case get m 1: just f -> f 3, _ -> 0").into())
        .err()
        .expect("the stored function still performs ask");
    assert!(matches!(err.cause, Cause::Unhandled(_)));
}

#[test]
fn compare_can_abort_or_resume_twice_without_changing_the_input() {
    let src = r#"use std::data::map::*
act gate:
    pub probe: () -> ()
my cmp a b =
    gate::probe()
    a < b
my run () =
    my m = insert (empty cmp) 2 200
    my n = catch size (insert m 1 100):
        gate::probe(), _ -> 77
        value -> value
    (n, size m)
say: catch run():
    gate::probe(), _ -> (3,3)
    value -> value"#;
    assert_eq!(output(src), "(77, 1)\n");
    let again = src.replace("probe(), _ -> 77", "probe(), k -> k () + k ()");
    assert_eq!(output(&again), "(4, 1)\n");
    let branch = r#"use std::data::map::*
my cmp a b =
    my x = nondet::branch()
    a < b
my run () =
    my m = insert (empty cmp) 2 200
    my n = insert m 1 100
    (to_list m, to_list n)
say: run().list"#;
    assert_eq!(
        output(branch),
        "[([(2, 200)], [(1, 100), (2, 200)]), ([(2, 200)], [(1, 100), (2, 200)])]\n"
    );
}

#[test]
fn comparison_effect_and_fold_effect_do_not_leak_into_each_other() {
    check(
        "our build lt xs = std::data::map::from_list lt xs
our size_here m = std::data::map::size m
our take m = std::data::map::to_list m
our read s k = std::data::set::get s k
our app s z f = std::data::set::fold s z f",
        &[
            (
                "build",
                "('a -> ['e] 'a -> ['e1] bool) -> list ('a, 'b) -> ['e, 'e1] std::data::map::map('a, 'b, '['e, 'e1])",
            ),
            ("size_here", "std::data::map::map('a, any, 'e) -> int"),
            ("take", "std::data::map::map('a, 'b, 'e) -> list ('a, 'b)"),
            (
                "read",
                "std::data::set::set(('a | 'b), 'e) -> 'a -> ['e] opt ('a | 'b)",
            ),
            (
                "app",
                "std::data::set::set('a, 'e) -> 'b -> (('b | 'c) -> ['e1] 'a -> ['e2] 'c) -> ['e1, 'e2] ('b | 'c)",
            ),
        ],
    );
    check(
        "our number (d:std::data::map::map 'k 'v 'e) = 0",
        &[("number", "std::data::map::map('a, any, 'e) -> int")],
    );
}

#[test]
fn iteration_uses_the_declared_order_and_propagates_control() {
    let src = r#"use std::data::map::*
my lt x y = x > y
my m = from_list lt [(2,20),(1,10),(3,30)]
say: (each m).list
say: m.map: \p -> p.0
my walk () =
    for 'outer (k,v) in m:
        if k == 3: next 'outer
        if k == 1: last 'outer
        say (k,v)
    7
say: walk ()
my visit z p =
    say p
    z + p.1
say: fold m 0 visit
my s = std::data::set::from_list lt [2,1,2,3]
say: s.fold 0: \z k -> z+k
say: std::data::set::fold s 0: \z k -> z+k
say: s.map: \x -> x+1
say: (each s).list
for x in s: say x"#;
    assert_eq!(
        interpreter(src),
        concat!(
            "[(3, 30), (2, 20), (1, 10)]\n[3, 2, 1]\n(2, 20)\n7\n",
            "(3, 30)\n(2, 20)\n(1, 10)\n60\n6\n6\n[4, 3, 2]\n[3, 2, 1]\n3\n2\n1\n"
        )
    );
}

#[test]
fn updates_retain_the_comparison_capture_in_an_accumulator() {
    let src = r#"use std::data::map::*
my lt a b = a < b
my start = empty lt
my d = [1,2,3].fold start: \m k -> insert m k (k,"h")
my final = [2,4].fold d remove
say: to_list final
say: to_list d
say: to_list start
my trim m i =
    if i > 0: trim (remove m i) (i - 1)
    else: size m
say: trim d 2"#;
    assert_eq!(
        output(src),
        "[(1, (1, h)), (3, (3, h))]\n[(1, (1, h)), (2, (2, h)), (3, (3, h))]\n[]\n1\n"
    );
    let src = r#"use std::data::set::*
my cmp a b = a.0 < b.0
my xs = [(2,"old"),(2,"new"),(1,"fst")]
my d = xs.fold (empty cmp) insert
say: to_list d"#;
    assert_eq!(output(src), "[(1, fst), (2, new)]\n");
}

#[test]
fn a_fold_with_an_open_value_type_keeps_the_maps_comparator() {
    let src = r#"use std::data::map::*
my lt (a:int) (b:int) = a < b
my bump delta =
    [1,2,1,3,2,1].fold (empty lt) \m k ->
        insert m k: case get m k:
            just v -> v+delta
            nil -> k
say: to_list (bump 17)"#;
    assert_eq!(output(src), "[(1, 35), (2, 19), (3, 3)]\n");
}

#[test]
fn a_fold_can_receive_its_initial_map_through_a_parameter() {
    let src = r#"use std::data::map::*
my lt (a:int) (b:int) = a < b
my change m k = insert m k 7
my fill m = [1,2].fold m change
say: get (fill (empty lt)) 1"#;
    assert_eq!(output(src), "just 7\n");
}

#[test]
fn a_map_join_distinguishes_captures_of_the_same_comparator() {
    let src = r#"use std::data::map::*
my order (reverse:bool) (x:int) (y:int) = if reverse: x > y else: x < y
my run b =
    my a = empty (order true)
    my c = empty (order false)
    my picked = if b: a else: c
    to_list (insert (insert picked 4 1) 2 5)
say: run true
say: run false"#;
    assert_eq!(output(src), "[(4, 1), (2, 5)]\n[(2, 5), (4, 1)]\n");
}

#[test]
fn absent_keys_stored_options_and_nested_sequences_are_distinct() {
    let src = r#"use std::data::map::*
my lt x y = x < y
my m = from_list lt [(1,just [1,2]),(2,nil)]
say: to_list m
say: get m 1
say: get m 2
say: get m 3
say: to_list (remove m 1)
my n = from_list lt [(1,[("a",2)]),(2,[("b",3),("c",4)])]
say: get n 2
say: to_list n"#;
    assert_eq!(
        output(src),
        concat!(
            "[(1, just [1, 2]), (2, nil)]\njust(just [1, 2])\njust nil\nnil\n[(2, nil)]\n",
            "just [(\"b\", 3), (\"c\", 4)]\n[(1, [(a, 2)]), (2, [(b, 3), (c, 4)])]\n"
        )
    );
}

#[test]
fn library_declarations_are_lexical_and_private_and_unused_calls_are_checked() {
    let src = r#"enum tree = empty_node | node
use tree::*
my height a = 0
my put a b c d = 0
my lt a b = a < b
my d = std::data::map::insert (std::data::map::empty lt) 7 42
say: std::data::map::get d 7"#;
    assert_eq!(interpreter(src), "just 42\n");
    // Qualified constructors with the same spelling must stay distinct
    // even when both families occur in the register program.
    let qualified = src.replace("use tree::*", "say: tree::empty_node\nsay: tree::node");
    assert_eq!(output(&qualified), "empty_node\nnode\njust 42\n");
    let p = Prelude::standard().unwrap();
    for bad in [
        "use std::data::map::*\nsay: std::data::map::tree::empty_node",
        r#"use std::data::map::*
my lt (a:int) (b:int) = a < b
my d = from_list lt [(2,4),(1,2)]
our bad () = get d "bad"
say 1"#,
        r#"use std::data::map::*
my lt (a:int) (b:int) = a < b
my d = from_list lt [(2,4),(1,2)]
our bad () = insert d "bad" 1
say 1"#,
        "our bad () = std::data::map::insert (std::data::map::empty 1) 2 3\nsay 1",
        "use std::data::map::*\nmy lt a b = a < b\nmy m = empty lt\nsay m.root",
        "use std::data::map::*\nmy lt (a:int) (b:int) = a < b\nmy m = from_list lt [(2,4)]\nsay: get m \"x\"",
        "use std::data::set::*\nmy lt a b = a < b\nmy s = empty lt\nsay s.entries",
    ] {
        assert!(p.compile_script(bad.into()).is_err(), "{bad}");
    }
}

#[test]
fn mixed_orders_and_deletions_agree_with_an_independent_ordered_map() {
    let mut seed: u32 = 43;
    let mut next = || {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        (seed >> 16) % 161
    };
    let items: Vec<_> = (0..420).map(|i| (next(), i)).collect();
    let deletes: Vec<_> = (0..157).map(|_| next()).collect();
    let original: BTreeMap<_, _> = items.iter().copied().collect();
    let mut current = original.clone();
    for k in &deletes {
        current.remove(k);
    }
    let src = format!(
        r#"use std::data::map::*
my lt a b = a < b
my original = from_list lt {items:?}
my changed = {deletes:?}.fold original remove
say: to_list changed
say: size changed
say: to_list original
say: size original"#
    );
    assert_eq!(
        output(&src),
        format!(
            "{:?}\n{}\n{:?}\n{}\n",
            current.iter().collect::<Vec<_>>(),
            current.len(),
            original.iter().collect::<Vec<_>>(),
            original.len()
        )
    );
}

#[test]
fn an_unannotated_comparator_preserves_integer_keys_in_an_uncalled_function() {
    let lib = Prelude::standard().unwrap();
    let prefix = "use std::data::map::*\nmy lt x y = x < y\nmy d = from_list lt [(1,2),(3,4)]";
    for expr in [
        "get d \"bad\"",
        "insert d \"bad\" 2",
        "remove d \"bad\"",
        "contains d \"bad\"",
        "{my f = get d; f \"bad\"}",
        "get d (1,2)",
    ] {
        let src = format!("{prefix}\nmy hidden() = {expr}\n42");
        let err = lib
            .compile_script(src.clone().into())
            .err()
            .unwrap_or_else(|| panic!("{src}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
    assert_eq!(
        output(&format!("{prefix}\nmy f = get d\nsay: f 3")),
        "just 4\n"
    );
}

#[test]
fn captures_of_a_descending_string_map_retain_their_root() {
    let src = r#"use std::data::map::*
my cmp (a: str) (b: str) = b < a
my first = from_list cmp [("水",3),("空",7),("朝",1),("夜",8)]
my original = get first
my write = insert first "空"
my last_map = remove (write 11) "朝"
say: to_list last_map
say: original "空"
say: get last_map "空"
say: original "朝"
say: get last_map "朝"
say: size first
say: size last_map"#;
    assert_eq!(
        output(src),
        "[(空, 11), (水, 3), (夜, 8)]\njust 7\njust 11\njust 1\nnil\n4\n3\n"
    );
}

#[test]
fn scalar_order_preserves_depth_errors_during_updates() {
    let items: Vec<_> = (0..127).map(|i| ((i * 23) % 127, i)).collect();
    let src = format!(
        r#"use std::data::map::*
my lt (a: int) (b: int) = a < b
my tree = from_list lt {items:?}
my next_tree = remove (insert tree 142 22) 69
say: get next_tree 142
say: get next_tree 69"#
    );
    let (_, program) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    for depth in 1..=36 {
        let normal = program.run(depth).map_err(|e| format!("{e:?}"));
        let observed = program
            .observe(depth)
            .map(|r| r.0)
            .map_err(|e| format!("{e:?}"));
        assert_eq!(normal, observed, "depth {depth}");
    }
    assert_eq!(program.run(512).unwrap(), b"just 22\nnil\n");
}
