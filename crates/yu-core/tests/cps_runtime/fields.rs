//! All components are read from the old tuple, even across a branch.
use super::*;

#[test]
fn linked_mean_checks_and_reduces_the_whole_numeric_column() {
    use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};

    let src = r#"use std::stats::*
my xs = (0..<35001).map: \i -> 0.25*i-1024.0
say: mean xs"#;
    RunInput::standard(&src.into(), None, true, true)
        .unwrap()
        .execute(|target| {
            let RunTarget::Registers(p) = target else {
                panic!("mean must use the register machine")
            };
            let (bytes, t) = p.observe(65536).unwrap();
            assert_eq!(bytes, b"3351.0\n");
            assert_eq!(t.checked_steps, 35001);
            assert!(t.reduced >= 35001 && t.grouped_steps > 3 * 34950);
            // The map materializes the column. Its finite check and
            // both carried fields are exact on every prefix.
            assert_eq!(t.certified_steps, 2 * 35001, "{t:?}");
            #[cfg(all(feature = "jit", target_pointer_width = "64"))]
            assert!(t.native_steps > 34950 && t.native_steps + t.certified_steps > 3 * 34950);
            Ok(Vec::new())
        })
        .unwrap();
}

#[test]
fn a_captured_scale_and_a_shared_tuple_survive_repeated_folds() {
    let t = check(
        r#"my run k =
    my move (s,n) x = (s+k*x,n+1)
    my initial = (5.0,2)
    say: (0..<521).fold initial move
    say initial
run 0.5
run (-1.0)"#,
        "(67735.0, 523)\n(5.0, 2)\n(-135455.0, 523)\n(5.0, 2)\n",
    );
    assert_eq!(t.grouped_steps, 1042);
}

#[test]
fn each_item_receives_the_previous_tuple() {
    let t = check(
        r#"my turn (a,b) i = (b,a+i)
my reverse (a,b,c) i = if i<200: (c,a,b) else: (a,c,b)
say: (0..<521).fold (1,2) turn
say: (0..<521).fold (1,2,3) reverse"#,
        &format!(
            "{:?}\n{:?}\n",
            (0..521).fold((1, 2), |(a, b), i| (b, a + i)),
            (0..521).fold((1, 2, 3), |(a, b, c), i| if i < 200 {
                (c, a, b)
            } else {
                (a, c, b)
            })
        ),
    );
    assert_eq!(t.grouped_steps, 1042);
    assert_eq!(t.reduced, 1042);
}

#[test]
fn a_compensated_sum_keeps_the_low_part() {
    let t = check(
        r#"my magnitude(x: float) = if x<0.0: -1*x else: x
my accumulate (s,c) (x: float) =
    my t = s+x
    my e = if magnitude s > magnitude x: (s-t)+x else: (x-t)+s
    (t,c+e)
my xs = (0..<521).map: \i ->
    if i==0: 1.0e20 else if i==520: -1.0e20 else: 1.0
my (s,c) = xs.fold (0.0,0.0) accumulate
say (s,c,s+c)"#,
        "(0.0, 519.0, 519.0)\n",
    );
    assert_eq!(t.reduced, 521);
    assert!(t.grouped_steps >= 1000);
    assert_eq!(t.streamed_steps, 521);
    assert_eq!(t.rounded_steps, 0);
}

#[test]
fn independent_fields_stream_distinct_orders_without_a_history() {
    let src = r#"my xs = (0..<521).map: \i -> 1.0/(i+1.0)
my ys = (0..<521).map: \i -> 0.25*i-37.0
my step (s,t,z) i = (s+xs[i],ys[i]-t,z-xs[i]*ys[i])
say: (0..<521).fold (0.0,1.0,-2.0) step"#;
    let t = diff(&Prelude::standard().unwrap(), src, None, None);
    assert_eq!(t.streamed_steps, 521, "{t:?}");
    assert_eq!(t.rounded_steps, 0);
}

#[test]
fn a_dot_product_can_share_rounding_intervals_without_accumulating_the_error() {
    let src = r#"my xs = (0..<2051).map: \i -> 1.0/(i+1.0)
my ys = (0..<2051).map: \i -> if i<256: 0.0 else: 1.0+0.0625*i
my step s i = s+xs[i]*ys[i]
say: (0..<2051).fold 1.25 step"#;
    let t = diff(&Prelude::standard().unwrap(), src, None, None);
    assert_eq!(t.streamed_steps, 2051, "{t:?}");
    assert!((128..2051).contains(&t.rounded_steps), "{t:?}");
}

#[test]
fn residuals_use_the_selected_old_field_and_both_columns() {
    let lib = Prelude::standard().unwrap();
    let src = r#"my size(x:float) = if x<0.0: -x else: x
my xs = (0..<1025).map: \i -> 1.0/(i+1.0)
my ys = (0..<1025).map: \i -> (i+3.0)/(i+2.0)
my advance (lo,hi) i =
    my v = xs[i]*ys[i]
    my z = hi+v
    my correction = if size v < size hi: (hi-z)+v else: (v-z)+hi
    (lo+correction,z)
say: (0..<1025).fold (0.0,1.25) advance"#;
    let t = diff(&lib, src, None, None);
    assert_eq!(t.streamed_steps, 1025, "{t:?}");
    assert!(t.rounded_steps > 0 && t.rounded_steps < t.streamed_steps);
    for other in [
        src.replace("size v < size hi", "size v > size hi"),
        src.replace("(hi-z)+v", "(hi-z)-v"),
        src.replace("if x<0.0", "if x<0.25"),
        src.replace("hi+v", "hi+xs[i]"),
    ] {
        let t = diff(&lib, &other, None, None);
        assert_eq!(t.streamed_steps, 0, "{other} {t:?}");
    }
}

#[test]
fn a_late_overflow_keeps_the_initial_tuple_and_all_digits() {
    let t = check(
        r#"my add (s,k) x = (s+1,k+x)
my start = (9223372036854775400,0)
say: (0..<521).fold start add
say start"#,
        "(9223372036854775921, 135460)\n(9223372036854775400, 0)\n",
    );
    assert_eq!(t.grouped_steps, 0);
}

#[test]
fn an_observable_first_stage_is_still_called_once_per_element() {
    let t = check(
        r#"my step (s,k) =
    if k==473: say k
    \x -> (s+x,k+1)
say: (0..<521).fold (1,0) step"#,
        "473\n(135461, 521)\n",
    );
    assert_eq!(t.grouped_steps, 0);
}

// Linked program modules are selected by the ordinary entry point.
// The experimental comparison compiler has a separate import surface.
fn check_linked_columns(src: &str, expected: &str) {
    use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};
    let text = src.into();
    for registers in [false, true] {
        RunInput::standard(&text, None, true, registers)
            .unwrap()
            .execute(|target| {
                let mut bytes = Vec::new();
                match target {
                    RunTarget::Script(p, _) if !registers => {
                        p.run_with_host(&mut bytes, 65536, Host::Preview).unwrap();
                    }
                    RunTarget::Registers(p) if registers => {
                        bytes = p.run(65536).unwrap();
                        assert_eq!(p.observe(65536).unwrap().0, bytes);
                    }
                    _ => panic!("unexpected execution target for {src}"),
                }
                assert_eq!(bytes, expected.as_bytes());
                Ok(Vec::new())
            })
            .unwrap();
    }
}

#[test]
fn first_seen_codes_use_only_the_visible_text_slice() {
    check_linked_columns(
        r#"use std::stats::group::*
my keys = ["ignored", "青", "e\u{301}", "青", "", "é", "tail"]
my inside = case keys:
    [_,..xs,_] -> xs
    _ -> []
my f = factor inside
say f.levels
say f.codes"#,
        "[青, e\u{301}, , é]\n[0, 1, 0, 2, 3]\n",
    );
}

#[test]
fn numeric_fields_keep_zero_signs_and_missing_positions() {
    check_linked_columns(
        r#"use std::stats::table::*
my t = delimited "," "k,v\n A, -0.0\nB, NA\nY, 1.25\nZ,-5.0e-1"
my a = numeric_column "v" t
say a.values
say a.present"#,
        "[-0.0, 0.0, 1.25, -0.5]\n[true, false, true, true]\n",
    );
}

#[test]
fn repeated_projections_preserve_raw_fields_and_row_order() {
    check_linked_columns(
        r#"use std::stats::table::*
my t = delimited "," "k,x,y\r\n A, 001.00,bad\r\n \r\n B,-0,NA"
say: required_column "x" t
say: column "k" t
say: column_at 1 t
say t[1]"#,
        "[1.0, -0.0]\n[A, B]\n[001.00, -0]\n[A, 001.00, bad]\n",
    );
}

#[test]
fn tagged_record_aliases_use_the_payload_type_from_the_declaring_module() {
    use yu_core::effect::nominal::syntax::script::RunTarget;
    let src = r"mod origin:
    my type number = float
    pub type state = {tag: :ready | :some number}
type number = str
type packet = {payload: origin::state}
pub read(x:packet) = case x.payload.tag: :ready -> 0.0, :some v -> v
say: read {payload: {tag: :some 7,},}
say: read {payload: {tag: :ready,},}";
    let lib = Prelude::standard().unwrap();
    // Linked type aliases currently require the script path. Check
    // the ordinary selector too, including the declaration's scope.
    for prefer_registers in [false, true] {
        let mut bytes = Vec::new();
        lib.run_selected(
            src.into(),
            None,
            false,
            prefer_registers,
            |target| match target {
                RunTarget::Script(p, _) => p.run_with_host(&mut bytes, 65536, Host::Preview),
                RunTarget::Registers(p) => {
                    p.run_to(&mut bytes, 65536)?;
                    Ok(Vec::new())
                }
            },
        )
        .unwrap();
        assert_eq!(bytes, b"7.0\n0.0\n");
    }
}
