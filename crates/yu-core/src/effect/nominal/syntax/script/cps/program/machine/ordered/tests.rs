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
    assert_eq!(t.ordered_folds, fast, "{src}");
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
