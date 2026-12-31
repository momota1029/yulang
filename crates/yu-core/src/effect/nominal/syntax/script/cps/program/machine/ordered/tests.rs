use super::*;

fn compare(src: &str, fast: usize) {
    let lib = Prelude::standard().unwrap();
    let (script, p) = lib.compile_cps_at(src.into(), None).unwrap();
    let mut expected = Vec::new();
    script
        .run_with_host(
            &mut expected,
            65536,
            crate::effect::nominal::syntax::script::Host::Preview,
        )
        .unwrap();
    let mut t = Report::default();
    let actual = execute::<false>(&p.0, 65536, &mut t, None).unwrap();
    assert_eq!(expected, actual);
    assert_eq!(t.tree_folds, fast, "{src}");
    for d in [0, 1, 2, 3, 5, 10, 12, 13, 14, 15, 16, 17, 18, 24, 33] {
        assert_eq!(p.run(d), p.observe(d).map(|r| r.0), "{d}");
    }
}

#[test]
fn old_maps_survive_growth_and_repeated_updates() {
    compare(
        r#"my less (a: str) (b: str) = a < b
my bump m k = std::data::map::insert m k: case std::data::map::get m k:
    opt::just v -> v+1
    opt::nil -> 1
my start = std::data::map::insert (std::data::map::empty less) "the" 7
my result = ("the quick brown fox jumps over the lazy dog the the".split " ").fold start bump
say: std::data::map::get start "the"
say: std::data::map::get result "the"
say: result.fold 0 \s (k,v) -> s+v*k.len"#,
        1,
    );
}

#[test]
fn either_order_of_the_absent_and_present_arms_works() {
    compare(
        r#"my greater (a: int) (b: int) = a > b
my change m k = std::data::map::insert m k: case std::data::map::get m k:
    opt::nil -> k
    opt::just v -> k-v
my result = [42,3,5,42,4,3,1,2,1,2,4,3].fold (std::data::map::empty greater) change
say: result.fold 0 \s (k,v) -> s*97 + k+v"#,
        1,
    );
}

#[test]
fn overflow_and_unknown_comparisons_use_the_ordinary_loop() {
    for (less, op) in [("a < b", "v*2000000000"), ("a+1 < b+1", "v+2")] {
        compare(
            &format!(
                r#"my less (a: int) (b: int) = {less}
my change m k = std::data::map::insert m k: case std::data::map::get m k:
    opt::just v -> {op}
    opt::nil -> 7
my result = [1,2,1,2,1,2,1,1,1].fold (std::data::map::empty less) change
say: std::data::map::get result 1"#
            ),
            0,
        );
    }
}

#[test]
fn a_discarded_operation_still_needs_evaluation() {
    compare(
        r#"my less (a: str) (b: str) = a < b
my bump m k = std::data::map::insert m k: case std::data::map::get m k:
    opt::just v ->
        my scratch = k+k
        v+1
    opt::nil -> 1
my result = ("the the the the the".split " ").fold (std::data::map::empty less) bump
say: std::data::map::get result "the""#,
        0,
    );
}

#[test]
fn entries_use_the_captured_order_and_keep_the_original_map() {
    compare(
        r#"use std::data::map::*
my lt (a:int) (b:int) = a > b
my xs = [(8,1),(7,2),(9,3),(5,4),(8,5),(12,6)]
my original = from_list lt xs
my result = (0..<129).fold original \m i -> insert m (std::int::mod (i*17) 31) (i+1)
say: to_list original
say: to_list result"#,
        2,
    );
}

#[test]
fn pairs_update_a_shared_seed_and_run_all_the_arithmetic() {
    compare(
        r#"use std::data::map::*
my lt (a:int) (b:int) = a < b
my bump m (k,n) = insert m k: case get m k:
    just v -> v*3+n
    nil -> n
my start = insert (empty lt) 3 7
my xs = [(3,1),(2,5),(3,8),(8,12),(8,1),(3,2)]
my endmap = xs.fold start bump
say: (to_list start, to_list endmap)"#,
        1,
    );
}

#[test]
fn effects_and_different_keys_must_remain_visible() {
    for update in ["k+1", "k"] {
        compare(
            &format!(
                r#"use std::data::map::*
my less (a:int) (b:int) = a < b
my change m k = insert m ({update}): case get m k:
    just n -> {{say: k; n+1}}
    nil -> 7
my table = [1,2,1,2,3,2,4,1].fold (empty less) change
say: to_list table"#
            ),
            0,
        );
    }
    compare(
        r#"use std::data::map::*
my less (a:int) (b:int) = a < b
my change m k = insert m (k+1): case get m k:
    just n -> n+1
    nil -> 7
my table = [1,2,1,2,3,2,4,1].fold (empty less) change
say: to_list table"#,
        0,
    );
}

#[test]
fn captured_increments_reuse_the_checked_arithmetic() {
    compare(
        r#"use std::data::map::*
my lt (a:int) (b:int) = a < b
my bump (delta:int) =
    [1, 2, 1, 3, 2, 1].fold (empty lt) \m k ->
        insert m k: case get m k:
            just v -> v+delta
            nil -> k
say: to_list (bump 17)"#,
        1,
    );
}

#[test]
fn lookup_carries_old_fields_in_parallel_and_keeps_the_tree() {
    compare(
        r#"use std::data::map::*
my lt (a:int) (b:int) = a > b
my table = from_list lt [(2,5),(6,7),(5,2),(1,3),(3,6)]
my visit (a,b,c) i =
    my k = std::int::mod (i*7) 9
    case get table k:
        nil -> (c,b,a)
        just v -> (b+v,c+k,a-i)
say: (1..<35).fold (7,11,13) visit
say: to_list table"#,
        2,
    );
}

#[test]
fn captured_maps_and_factors_are_bound_for_each_fold() {
    compare(
        r#"use std::data::map::*
my lt (a:int) (b:int) = a < b
my table = from_list lt [(1,8),(3,7),(4,6),(9,1)]
my query m factor =
    (0..<38).fold (0,0): \(hits,total) i ->
        case get m (std::int::mod (i*factor) 13):
            just v -> (hits+1,total+v)
            nil -> (hits,total)
say: query table 3
say: query (insert table 1 42) 5"#,
        3,
    );
}

#[test]
fn text_keys_and_only_the_selected_arithmetic_are_evaluated() {
    compare(
        r#"use std::data::map::*
my lt (a:str) (b:str) = a < b
my table = from_list lt [("木",3),("水",2),("森",4),("🌲",7)]
my visit total k = case get table k:
    just v -> total+v
    nil -> std::int::mod total 0
say: ["木","水","木","🌲","森"].fold 0 visit"#,
        2,
    );
}

#[test]
fn lookup_retries_use_the_original_seed_and_preserve_effects() {
    for (order, op) in [
        ("a < b", "s*v"),
        ("a+1 < b+1", "s+v"),
        ("a < b", "{say: k; s+v}"),
    ] {
        compare(
            &format!(
                r#"use std::data::map::*
my lt (a:int) (b:int) = {order}
my table = insert (empty lt) 1 2000000000
my visit s k = case get table k:
    just v -> {op}
    nil -> s+7
say: [1,2,1,3,1,1].fold 1 visit"#
            ),
            0,
        );
    }
}

#[test]
fn failure_in_the_last_arm_and_unused_prefix_is_replayed() {
    for (prefix, absent) in [
        ("", "std::int::mod s 0"),
        ("my unused = std::int::div 1 (5-i)\n    ", "s"),
    ] {
        let src = format!(
            r#"use std::data::map::*
my lt (a:int) (b:int) = a < b
my table = insert (empty lt) 2 17
my step s i =
    {prefix}case get table i:
        just v -> s+v
        nil -> {absent}
say: [2,2,2,2,5].fold 3 step"#
        );
        let lib = Prelude::standard().unwrap();
        let p = lib.compile_cps_program_at(src.into(), None).unwrap();
        let expected = p.observe(65536).unwrap_err();
        assert!(matches!(&expected, RuntimeError::Abort(s) if s.as_ref() == "division by zero"));
        let mut report = Report::default();
        assert_eq!(
            execute::<false>(&p.0, 65536, &mut report, None).unwrap_err(),
            expected
        );
        assert_eq!(report.tree_folds, 0);
    }
}

#[test]
fn removal_repairs_the_entire_path_and_keeps_the_previous_map() {
    for op in ["<", ">"] {
        compare(
            &format!(
                r#"use std::data::map::*
my lt (a:int) (b:int) = a {op} b
my entries = (0..<17).map: \i -> (std::int::mod (i*233) 17, i+1)
my original = from_list lt entries
my smaller = remove original 8
my changed = insert smaller 0 12345
my trimmed = remove (remove (remove changed 1) 2) 3
say: (size original, size smaller, size changed, size trimmed)
say: to_list trimmed
say: to_list original"#
            ),
            1,
        );
    }
}

#[test]
fn checked_pairs_survive_insertion_and_repeated_observation() {
    let src = r#"use std::data::map::*
my lt (a:int) (b:int) = a < b
my rows n = (0..<35).map: \i -> (std::int::mod (i*17) n,i+1)
my xs = rows 11
my table = from_list lt xs
say: (size table, xs[19])
say: to_list table
say: xs"#;
    let (_, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    let mut t = Report::default();
    let output = execute::<false>(&p.0, 65536, &mut t, None).unwrap();
    assert_eq!(output, p.observe(65536).unwrap().0);
    assert_eq!(t.pair_maps, 1);
    assert_eq!(t.tree_folds, 1);
    compare(src, 1);
}

#[test]
fn pair_mapping_replays_large_results_and_observable_operations() {
    for (body, fast) in [
        ("(i+1,i*3)", 1),
        ("(i*2000000000*500000000,i)", 0),
        ("{say: i; (i+1,i)}", 0),
    ] {
        let src = format!(
            r#"my xs = (0..<12).map: \i -> {body}
say: xs"#
        );
        let (_, p) = Prelude::standard()
            .unwrap()
            .compile_cps_at(src.clone().into(), None)
            .unwrap();
        let mut t = Report::default();
        let out = execute::<false>(&p.0, 65536, &mut t, None).unwrap();
        assert_eq!(out, p.observe(65536).unwrap().0);
        assert_eq!(t.pair_maps, fast, "{body}");
        compare(&src, 0);
    }
}

#[test]
fn indexed_pairs_only_replace_their_own_unpack_window() {
    let src = r#"my xs = (0..<17).map: \i -> (i, i+1)
my step s i =
    my (k,v) = xs[std::int::mod (i*421) 17]
    s+k+v
say: (0..<48).fold 0 step
say: xs[7]"#;
    let lib = Prelude::standard().unwrap();
    let (_, p) = lib.compile_cps_at(src.into(), None).unwrap();
    let mut t = Report::default();
    let output = execute::<false>(&p.0, 65536, &mut t, None).unwrap();
    assert_eq!(output, p.observe(65536).unwrap().0);
    assert_eq!(t.pair_reads, 48, "{:?}", p.0.code);

    for index in ["-1", "17"] {
        let src = src.replace("std::int::mod (i*421) 17", index);
        let (_, p) = lib.compile_cps_at(src.into(), None).unwrap();
        assert_eq!(p.run(65536).unwrap_err(), p.observe(65536).unwrap_err());
    }
}
