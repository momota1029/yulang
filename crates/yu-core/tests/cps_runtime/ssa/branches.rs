//! A short list must never expose a padded element, or evaluate its callback.
use super::*;

fn branch(body: &str, expected: &str) -> Report {
    trial(&format!("{ROWS}{body}"), expected)
}

#[test]
fn length_and_checked_projections_follow_the_selected_row() {
    let r = branch(
        r"my ys = xs.map: \(x,y) -> if std::int::mod x 2 == 0: [x] else: [y,x]
my pick row = if builtin::length row == 2: row[1] else: row[0]
say: ys.fold 0 \s row -> s+pick row",
        "8515\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (262, 0));
}

#[test]
fn keys_follow_labels_even_if_the_arms_disagree_on_order() {
    let r = branch(
        r"my ys = xs.map: \(x,y) -> if x < 5: {z:x,r:[y]} else: {r:[y,x],z:y}
say: ys.fold 0 \s row -> s+row.z+row.r[0]",
        "17287\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (262, 0));
}

#[test]
fn selecting_an_existing_prefix_again_preserves_its_length() {
    let r = branch(
        r"my ys = xs.map: \(x,y) -> if std::int::mod x 2 == 0: [x] else: [y,x]
my zs = ys.map: \row -> if row[0] < 8: row else: [row[0],0,1]
say: zs.fold 0 \s row -> s+builtin::length row",
        "382\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (393, 0));
}

#[test]
fn unused_fields_are_checked_only_on_their_own_edge() {
    let r = branch(
        r"my ys = xs.map: \(x,y) -> if x < 1: [y] else: [x,(9223372036854775807-x)+1]
say: ys.fold 0 \s row -> s+row[0]",
        "8516\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (262, 0));
}

#[test]
fn three_lengths_include_the_empty_prefix() {
    let r = branch(
        r"my ys = xs.map: \(x,y) -> if x < 80: (if x < 4: [] else: [y]) else: [x,y,x]
say: (ys[0],ys[7],ys[80],ys[130])",
        "([], [8], [80, 81, 80], [130, 131, 130])\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (131, 0));
}

#[test]
fn nested_prefixes_preserve_their_next_sibling() {
    let r = branch(
        r"my ys = xs.map: \(x,y) -> if x < 80: ([[x], [y,x]],y) else: ([[y]],x)
say: (ys[0],ys[80],ys[130])",
        "(([[0], [1, 0]], 1), ([[81]], 80), ([[131]], 130))\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (131, 0));
}

#[test]
fn each_real_member_consumes_one_resumption() {
    let src = r"act out:
    our give: int -> int
my run n =
    my xs = (0..<n).map: \i -> (i,i+1)
    my ys = xs.map: \(x,y) -> if x < 100: [x] else: [x,y]
    my add s row = row.fold s \t x -> t+out::give x
    ys.fold 0 add
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> if v < 500: total(k (v+s), s+1) else: s
    ans -> ans+s
say: total(run 131, 0)";
    let r = trial(src, "25314\n");
    assert_eq!((r.ssa_requests, r.ssa_stops), (162, 0));
    let r = trial(&src.replace("v < 500", "v < 101"), "101\n");
    assert_eq!((r.ssa_requests, r.ssa_stops), (102, 1));
    let empty = src.replace("if x < 100: [x]", "if x < 200: []");
    let r = trial(&empty, "0\n");
    assert_eq!((r.ssa_steps, r.ssa_requests), (262, 0));
}

#[test]
fn a_short_row_at_the_end_still_reports_the_index_error() {
    let src = format!(
        "{ROWS}{}",
        r"my ys = xs.map: \(x,y) -> if x < 130: [x,y] else: [x]
say: ys.fold 0 \s row -> s+row[1]"
    );
    let (script, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    let err = script
        .run_with_host(&mut vec![], 65536, Host::Preview)
        .unwrap_err();
    assert_eq!(
        format!("{err:?}"),
        r#"Abort("index 1 out of bounds for length 1")"#
    );
    for _ in 0..3 {
        let actual = p.run(65536).unwrap_err();
        assert_eq!(format!("{actual:?}"), format!("{err:?}"));
        assert_eq!(p.evaluate_ssa(65536).err().unwrap(), actual);
    }
}

#[test]
fn overflow_on_the_selected_arm_discards_earlier_rows() {
    let r = branch(
        r"my ys = xs.map: \(x,y) -> if x < 130: [x] else: [x,9223372036854775807+y]
say: ys[130]",
        "[130, 9223372036854775938]\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (0, 1));
}

#[test]
fn a_length_word_may_use_the_final_slot_but_never_exceed_the_budget() {
    for (width, steps) in [(15, 131), (16, 0)] {
        let fields = vec!["y"; width].join(",");
        let r = branch(
            &format!(
                r"my ys = xs.map: \(x,y) -> if x < 30: [x] else: [{fields}]
say: (ys[0],builtin::length ys[130])"
            ),
            &format!("([0], {width})\n"),
        );
        assert_eq!(r.ssa_steps, steps);
    }
}

#[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_joins_pass_lengths_and_fields_between_checked_loops() {
    let src = r"my xs = (0..<32768).map: \i -> (i,i+1)
my ys = xs.map: \(x,y) -> if x < 80: (if x < 4: [] else: [y]) else: [x,y,x]
my pick row = if builtin::length row == 3: row[2] else: 1
say: ys.fold 0 \s row -> s+pick row";
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    for _ in 0..2 {
        let (actual, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(
            actual,
            format!("{}\n", 80 + (80..32768_i64).sum::<i64>()).as_bytes()
        );
        assert_eq!((r.ssa_native_steps, r.ssa_rollbacks), (3 * 32768, 0));
    }
}

#[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_prefix_bounds_and_effects_are_checked_on_the_live_edge() {
    let lookup = r"my xs = (0..<32768).map: \i -> (i,i+1)
my ys = xs.map: \(x,y) -> if x < 32767: [x,y] else: [x]
say: ys.fold 0 \s row -> s+row[1]";
    let lib = Prelude::standard().unwrap();
    let p = lib.compile_cps_program_at(lookup.into(), None).unwrap();
    for _ in 0..2 {
        assert_eq!(
            format!("{:?}", p.run(65536).unwrap_err()),
            r#"Abort("index 1 out of bounds for length 1")"#
        );
    }

    for (cut, answer, requests, stops) in [(50000, 65536, 16384, 0), (12000, 5999, 6000, 1)] {
        let src = send(32768, cut)
            .replace(
                "-> out::give (x+y)",
                "-> if std::int::mod x 2 == 0: [x] else: [x,out::give y]",
            )
            .replace("s+x\nmy total", "s+builtin::length x\nmy total");
        let p = lib.compile_cps_program_at(src.into(), None).unwrap();
        for _ in 0..2 {
            let (out, r) = p.evaluate_ssa(65536).unwrap();
            assert_eq!(out, format!("{answer}\n").as_bytes());
            assert_eq!(
                (r.ssa_requests, r.ssa_stops, r.ssa_rollbacks),
                (requests, stops, 0)
            );
            assert!(r.ssa_native_steps > 32768);
        }
    }
}

// Observe every answer, including the contribution of the live handler state.
#[test]
fn conditional_replies_survive_storage_and_a_second_traversal() {
    for n in [131, 4096] {
        let src = send(n, 3 * n)
            .replace(
                "-> out::give (x+y)",
                "-> if std::int::mod x 2 == 0: [x] else: [x,out::give y]",
            )
            .replace(
                "ys.fold 0 \\s x -> s+x",
                "my add s row = row.fold s \\t v -> t+v\n    ys.fold 0 add",
            );
        let replies = n / 2;
        let expected =
            (0..n).sum::<usize>() + (0..replies).map(|j| 3 * j + 2).sum::<usize>() + replies;
        let r = trial(&src, &format!("{expected}\n"));
        assert_eq!((r.ssa_requests, r.ssa_stops), (replies, 0));
        let p = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(src.into(), None)
            .unwrap();
        for _ in 0..10 {
            assert_eq!(p.run(65536).unwrap(), format!("{expected}\n").as_bytes());
        }
        let (out, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(out, format!("{expected}\n").as_bytes());
        assert_eq!(
            (r.ssa_requests, r.ssa_stops, r.ssa_rollbacks),
            (replies, 0, 0)
        );
        #[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
        if n == 4096 {
            assert_eq!(r.ssa_native_steps, 3 * n);
        }
    }
}
