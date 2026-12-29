use super::*;

const SPLIT: &str = r#"my cut(n, xs, out) =
    if n == 0: (out,xs)
    else: case xs:
        [] -> (out,[])
        [x, ..rest] -> cut(n-1,rest,out+[x])
say: cut(2, [10,20,30], [])"#;

fn inspect(src: &str, check: impl FnOnce(&Program, u32)) {
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let p = &program.0;
    let id = p
        .functions
        .iter()
        .position(|f| f.charged && f.arity == 3)
        .unwrap() as u32;
    check(p, id)
}

fn ints(v: &V) -> Vec<i64> {
    (0..v.len().unwrap())
        .map(|i| match v.at(i).unwrap() {
            V::Small(n) => n,
            _ => panic!("expected integer"),
        })
        .collect()
}

#[test]
fn views_respect_both_bounds_and_the_result_order() {
    let swapped = SPLIT
        .replace("(out,xs)", "(xs,out)")
        .replace("(out,[])", "([],out)");
    for (src, swap) in [(SPLIT, false), (swapped.as_str(), true)] {
        inspect(src, |p, id| {
            assert_eq!(lower::split(p, id, [1, 0, 2]), Some(swap));
            assert_eq!(lower::split(p, id, [2, 0, 1]), None);
            let values: Vec<_> = (-3..64).collect();
            let packed = V::packed(Base::Int, values.clone(), None);
            let flat = V::list(
                values.iter().copied().map(V::Small).collect(),
                value::Elements::Numbers(Base::Int),
            );
            let mut cache = Cache::default();
            for whole in [packed, flat] {
                let xs = whole.project(&Projection::Rest(3, 4)).unwrap();
                let mut run = |n| cache.run(p, id, 2, &[V::Small(n), xs.clone(), V::Empty]);
                assert!(run(-1).is_none());
                for n in [0, 1, 14, 30, 59, 60, 61, 999] {
                    let V::Tuple(pair, false) = run(n).unwrap() else {
                        unreachable!()
                    };
                    let k = usize::min(n as usize, 60);
                    assert_eq!(ints(&pair[swap as usize]), values[3..3 + k]);
                    assert_eq!(ints(&pair[!swap as usize]), values[3 + k..63]);
                    if k == 60 {
                        assert!(matches!(pair[!swap as usize], V::Empty));
                    }
                }
                assert_eq!(ints(&whole), values);
            }
            assert_eq!(cache.splits.len(), 1);
        });
    }
}

#[test]
fn an_unchecked_arm_or_a_different_transition_is_rejected() {
    for src in [
        SPLIT.replace("out+[x]", "out+[x+1]"),
        SPLIT.replace("out+[x]", "[x]+out"),
        SPLIT.replace("cut(n-1,rest", "cut(n-2,rest"),
        SPLIT.replace("cut(n-1,rest", "cut(n-1,xs"),
        SPLIT.replace("-> (out,[])", "-> ([],out)"),
        SPLIT.replace("-> (out,[])", "->\n            say n\n            (out,[])"),
        SPLIT.replace("out+[x]", "(if x == x: out+[x] else: out)"),
    ] {
        inspect(&src, |p, id| {
            assert!(lower::split(p, id, [1, 0, 2]).is_none(), "{src}")
        });
    }
}

#[test]
fn elements_are_opaque_and_the_source_is_persistent() {
    let src = SPLIT.replace(
        "say: cut(2, [10,20,30], [])",
        "my xs = [\"a\",\"b\",\"c\"]\nsay: cut(1,xs,[])\nsay: cut(5,xs,[])\nsay xs",
    );
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.as_str().into(), None)
        .unwrap();
    assert_eq!(p.run(4).unwrap(), p.observe(4).unwrap().0);
    inspect(&src, |p, id| {
        assert_eq!(lower::split(p, id, [1, 0, 2]), Some(false))
    });
}

#[test]
fn a_literal_accumulator_can_share_the_remaining_input_from_source() {
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(SPLIT.into(), None)
        .unwrap();
    let mut report = Report::default();
    let bytes = execute::<false>(&program.0, 64, &mut report, None).unwrap();
    assert_eq!(bytes, b"([10, 20], [30])\n");
    assert_eq!(report.reduced, 1);
    assert_eq!(program.observe(64).unwrap().0, bytes);
}
