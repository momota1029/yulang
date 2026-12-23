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
                #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                assert!(t.native_steps + certified > 3 * 34950);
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
