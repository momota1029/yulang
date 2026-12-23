//! Compare the actual ordered steps with expressions for exact prefixes.
use super::*;

#[test]
fn rounded_mean_can_prove_only_the_check_and_still_reduces_in_order() {
    let template = r#"use std::stats::*
my xs = (0..<35001).map: \i -> 1.0/(DENOM)
say: mean xs > 0.0"#;
    use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};
    // All series are finite. The last denominator interval contains zero.
    for (denom, certified) in [
        ("i+1.0", 35001),
        ("std::int::mod(7919*i,16381)+1.0", 35001),
        ("i-17499.5", 0),
    ] {
        let src = template.replace("DENOM", denom);
        RunInput::standard(&src.into(), None, true, true)
            .unwrap()
            .execute(|target| {
                let RunTarget::Registers(p) = target else {
                    panic!("mean must use the register machine")
                };
                let (out, t) = p.observe(65536).unwrap();
                assert_eq!(out, b"true\n");
                assert_eq!(out, p.run(65536).unwrap());
                assert_eq!(t.certified_steps, certified, "{denom} {t:?}");
                assert_eq!(t.checked_steps, 35001);
                assert!(t.reduced >= 35001 && t.grouped_steps > 3 * 34950);
                // Both engines now read a rounded sum and its residual
                // in one stream. Only the finite check can be certified
                // before touching the data. At least the seeded block
                // and the final incomplete block are still sequential.
                assert_eq!(t.streamed_steps, 35001, "{denom} {t:?}");
                assert!((128..35001).contains(&t.rounded_steps), "{denom} {t:?}");
                assert_eq!(t.rounded_steps % 128, 0);
                #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                assert_eq!(
                    t.native_steps + certified + t.streamed_steps,
                    t.grouped_steps
                );
                Ok(Vec::new())
            })
            .unwrap();
    }
}

#[test]
fn a_piecewise_projection_can_feed_multiple_ordered_sums() {
    let mut expected = String::new();
    for d in [2_i64, -3] {
        let xs = (0..709_i64).map(|i| (i * d - 5) as f64 * 0.25);
        let w = (0..709).map(|i| {
            if i < 151 || i == 320 {
                0.0
            } else {
                1.0 + i as f64 * 0.0625
            }
        });
        let (mut s, mut q) = (2.0, 1.0);
        for (x, y) in xs.zip(w).skip(9).take(677) {
            s += x * y;
            q -= x * x;
        }
        expected.push_str(&format!("({s:?}, {q:?})\n"));
    }
    let t = check(
        r#"my run d =
    my xs = (0..<709).map: \i -> 0.25*(i*d-5)
    my ws = (0..<709).map: \i -> if i<151 or i==320: 0.0 else: 1.0+i*0.0625
    my step (s,q) i = (s+xs[i]*ws[i],q-xs[i]*xs[i])
    say: (9..<686).fold (2.0,1.0) step
run 2
run (-3)"#,
        &expected,
    );
    assert_eq!(t.certified_steps, 2 * 677, "{t:?}");
}

#[test]
fn cancellation_does_not_hide_rounding_of_an_intermediate() {
    let t = check(
        r#"my xs = (0..<521).map: \i -> i*0.0+1.0
my step (s,x) i = ((s+9007199254740992.0)-9007199254740992.0,x+i)
say: xs.fold (1.0,0.0) step"#,
        "(0.0, 521.0)\n",
    );
    assert_eq!(t.certified_steps, 0);
}

#[test]
fn a_branch_depending_on_the_old_state_must_agree_for_all_updates() {
    let t = check(
        r#"my xs = (0..<521).map: \i -> 1.0+i*0.0
my step (s,c) x = if s<400.0: (s+x,c) else: (s,c+x)
say: xs.fold (0.0,0.0) step"#,
        "(400.0, 121.0)\n",
    );
    assert_eq!(t.certified_steps, 0);
}

#[test]
fn a_negative_zero_seed_keeps_its_sign_when_adding_negative_zeros() {
    let t = check(
        r#"my xs = (0..<521).map: \i -> (-0.0)*(i+1.0)
my step (s,t) x = (s+x,t+x)
my (a,b) = xs.fold (-0.0,0.0) step
say (1.0/a,1.0/b)"#,
        "(-inf, inf)\n",
    );
    assert_eq!(t.certified_steps, 0);
}

#[test]
fn non_monotone_increments_and_products_use_their_actual_rows() {
    let src = r#"my xs = ((-515)..<520).map: \i -> 0.25*std::int::mod(79*i,101)
my ys = (0..<1035).map: \i -> 3.0-0.5*std::int::mod(31*i,113)
my step (s,c) x = (s+x,c+((s-(s+x))+x))
say: xs.fold (2.0,-3.0) step
say: (5..<1028).fold 1.0: \s i -> s+xs[i]*ys[i]"#;
    let xs = |i: i32| 0.25 * ((i - 515) * 79 % 101) as f64;
    let ys = |i: i32| 3.0 - 0.5 * (31 * i % 113) as f64;
    let sum = (0..1035).fold(2.0, |s, i| s + xs(i));
    let dot = (5..1028).fold(1.0, |s, i| s + xs(i) * ys(i));
    let t = check(src, &format!("({sum:?}, -3.0)\n{dot:?}\n"));
    assert_eq!(t.certified_steps, 1035 + 1023, "{t:?}");
}

#[test]
fn a_free_input_slot_cannot_stand_for_another_old_field() {
    let src = r#"my xs = (0..<521).map: \i -> 1.0*std::int::mod(i,2)
my step (s,c) x = (s+c,c+x)
say: xs.fold (0.0,1.0) step"#;
    let (s, c) = (0..521).fold((0, 1), |(s, c), i| (s + c, c + i % 2));
    let t = check(src, &format!("({s}.0, {c}.0)\n"));
    assert_eq!(t.certified_steps, 0);
}

#[test]
fn irregular_grid_declines_rounding_before_cancellation_and_a_rounded_seed() {
    let src = r#"my xs = (0..<521).map: \i -> std::int::mod(i,2)*1.0
my step (s,c) x = (s+x, c+((9007199254740992.0+x)-9007199254740992.0))
say: xs.fold (0.0,0.0) step
my t = xs.fold 9007199254740992.0: \s x -> s+x
say: t-9007199254740992.0"#;
    let t = check(src, "(260.0, 0.0)\n0.0\n");
    assert_eq!(t.certified_steps, 0);
}

#[test]
fn whole_column_bounds_and_the_last_row_can_determine_a_choice() {
    let xs = r#"my x = (0..<521).map: \i -> i*0.25-25.0
my y = (0..<521).map: \i -> if i == 258: 199.0 else: i*0.25-25.0
my high a v = if v>a: v else: a
my low a v = if a<v: a else: v
my ok a v = a and (v-v == 0.0)
say (x.fold 0.0 high,x.fold 0.0 low,x.fold true ok)"#;
    let t = check(xs, "(105.0, -25.0, true)\n");
    assert!(t.certified_steps >= 3 * 500, "{t:?}");
    let interior = xs.replace("x.fold", "y.fold");
    let t = check(&interior, "(199.0, -25.0, true)\n");
    assert!(
        t.certified_steps >= 2 * 500 && t.certified_steps <= 2 * 521,
        "{t:?}"
    );
}

#[test]
fn a_false_interior_predicate_and_a_zero_sign_need_the_actual_rows() {
    let src = r#"my a = (0..<521).map: \i -> if i == 258: 900.0 else: i*1.0
my z = a.map: \v -> if v == 900.0: -0.0 else: 0.0
my last_if s x = if x == 0.0: x else: s
my leq s x = s and x<600.0
my low s x = if x<s: x else: s
say (a.fold true leq,1.0/(z.fold (-0.0) low),1.0/(z.fold (-0.0) last_if))"#;
    let out = "(false, -inf, inf)\n";
    // The exceptional row is a singleton segment. Reading that row
    // establishes false for the rest. Neither signed zero is unique.
    let t = check(src, out);
    assert!((500..=521).contains(&t.certified_steps), "{t:?}");
    let t = check(&src.replace("a.fold true leq", "false"), out);
    assert_eq!(t.certified_steps, 0);
    // A quadratic has the same interior peak without a segment
    // boundary there. The first and last values are insufficient.
    let hidden = src.replace(
        "if i == 258: 900.0 else: i*1.0",
        "900.0-(i-258.0)*(i-258.0)",
    );
    let t = check(&hidden, out);
    assert_eq!(t.certified_steps, 0);
}

#[test]
fn the_first_transition_must_cover_every_reachable_old_value() {
    let t = check(
        r#"my xs = (0..<521).map: \i -> i*0.0+1.0
my update s x = if s<200.0: s+x else: s
say: xs.fold 0.0 update"#,
        "200.0\n",
    );
    assert_eq!(t.certified_steps, 0);
}

#[test]
fn a_first_nonzero_item_can_bound_the_rest_of_a_segment() {
    let src = r#"my run xs =
    my $best = 0.0
    for x in xs:
        if x < 0.0: builtin::abort "negative"
        if x > 0.0 and ($best == 0.0 or x < $best): &best = x
    say $best
run: (0..<521).map: \i -> if i<137: 0.0 else: 0.125*i"#;
    let t = check(src, "17.125\n");
    assert_eq!(t.certified_steps, 521, "{t:?}");
    let bad = src.replace("0.125*i", "if i==398: -3.0 else: 0.125*i");
    let lib = Prelude::standard().unwrap();
    let p = lib.compile_cps_program_at(bad.into(), None).unwrap();
    assert_eq!(p.run(64), Err(RuntimeError::Abort("negative".into())));
}

#[test]
fn segment_bounds_follow_the_offset_and_all_secondary_columns() {
    let src = r#"my xs = (0..<900).map: \i -> if i<203: 0.0 else: 1.0*i
my ys = (0..<900).map: \i -> if i==559: -400.0 else: 1.0
my low s i =
    my v = xs[i]+ys[i]
    if v<s: v else: s
say: (123..<703).fold 800.0 low"#;
    // The initial 1.0 is smaller than every sum on the second segment.
    let t = check(&src.replace("i==559", "i==759"), "1.0\n");
    assert!(t.certified_steps >= 550, "{t:?}");
    // A different boundary on ys must affect the result in the interior.
    let other = src.replace("-400.0", "-590.0");
    let t = check(&other, "-31.0\n");
    assert_eq!(t.certified_steps, 0);
}

#[test]
fn a_contiguous_projection_rebases_a_piecewise_column() {
    let s = (193..904).fold(0.0, |s, i| {
        s + if i < 359 {
            0.125 * i as f64
        } else {
            4.0 - i as f64
        }
    });
    let out = format!("{s:?}\n");
    let t = check(
        r#"my xs = (0..<1335).map: \i -> if i<359: i*0.125 else: 4.0-i
my ids = (193..<904).map: \i -> i
my ys = ids.map: \i -> xs[i]
say: ys.fold 0.0: \s x -> s+x"#,
        &out,
    );
    assert!(t.certified_steps >= 690, "{t:?}");
}
