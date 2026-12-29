use super::*;

fn warm(src: &str, args: &[Word]) -> (Cache, u32) {
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let p = &program.0;
    let id = p
        .functions
        .iter()
        .position(|f| f.charged && f.arity == args.len())
        .unwrap() as u32;
    let constants: Vec<_> = p.constants.iter().cloned().map(V::pack).collect();
    let mut cache = Cache::default();
    for _ in 1..WARMUP {
        cache.warm(p, &constants, id, args);
    }
    assert!(cache.0[0].code.is_none());
    cache.warm(p, &constants, id, args);
    (cache, id)
}

#[test]
fn different_edges_commit_all_parameters_or_none() {
    let src = r#"my walk (n:int) (x:int) (d:int):int =
    if n == 0: x
    else if n < 4: walk (n-1) (x + builtin::int_div 42 d) (d-1)
    else: walk (n-1) (x+3) d
say: walk 5 0 3"#;
    let (mut cache, id) = warm(src, &[Word::Int(0); 3]);
    assert!(cache.0[0].code.is_some());
    assert!(matches!(
        cache.run(1024, id, &mut [5, 10, 3].map(Word::Int)),
        Some(Word::Int(93))
    ));
    for (input, header) in [
        ([5, 0, 2], [1, 69, 0]),
        ([5, i64::MAX - 4, 2], [4, i64::MAX - 1, 2]),
        ([4, 0, i64::MIN], [3, 3, i64::MIN]),
    ] {
        let mut args = input.map(Word::Int);
        assert!(cache.run(1024, id, &mut args).is_none());
        assert_eq!(args.map(|x| Kind::Int.pack(x).unwrap()), header);
    }
    assert!(
        cache
            .run(1024, id + 1, &mut [0, 0, 0].map(Word::Int))
            .is_none()
    );
    assert!(
        cache
            .run(1024, id, &mut [Word::Float(0), Word::Int(0), Word::Int(0)])
            .is_none()
    );
}

#[test]
fn carried_bits_and_arithmetic_nan_have_distinct_contracts() {
    let src = r#"my turn(x:float, y:float, n:int):float =
    if n == 0: x
    else if n == 1: y
    else: turn(y, x+y, n-1)
say: turn(1.0, 2.0, 5)"#;
    // An explicit result cast still follows the call. It must
    // keep its return frame, even for an identity conversion.
    let args = [Word::Float(0), Word::Float(0), Word::Int(0)];
    let (non_tail, _) = warm(src, &args);
    assert!(non_tail.0[0].code.is_none());
    let src = src.replace("):float =", ") =");
    let (mut cache, id) = warm(&src, &args);
    assert!(cache.0[0].code.is_some());
    let mut run = |x: f64, y: f64, n| {
        let mut args = [
            Word::Float(x.to_bits()),
            Word::Float(y.to_bits()),
            Word::Int(n),
        ];
        Kind::Real
            .pack(cache.run(1024, id, &mut args).unwrap())
            .unwrap() as u64
    };
    let nan = f64::from_bits(0xfff8_0000_0000_1234);
    assert_eq!(run(nan, 0., 0), nan.to_bits());
    assert_eq!(run(1., -0., 1), (-0f64).to_bits());
    assert_eq!(run(-0., -0., 2), (-0f64).to_bits());
    assert_eq!(run(f64::INFINITY, f64::NEG_INFINITY, 2), f64::NAN.to_bits());
    assert_eq!(run(nan, 1., 2), f64::NAN.to_bits());
    assert_eq!(run(1., 2., 5), 13f64.to_bits());
}

#[test]
fn an_unvisited_effect_in_one_arm_rejects_the_site() {
    let src = r#"my walk (n:int) (x:int):int =
    if n == 0: x
    else if n < 0:
        say "stop"
        x
    else: walk (n-1) (x+n)
say: walk 12 1"#;
    let (cache, _) = warm(src, &[Word::Int(12), Word::Int(1)]);
    assert_eq!(cache.0[0].pending, 0);
    assert!(cache.0[0].code.is_none());
}

#[test]
fn a_late_arithmetic_error_keeps_the_emitted_prefix_once() {
    use crate::effect::nominal::syntax::script::RunError;
    let src = r#"my walk (n:int) (d:int):int =
    if n == 0: d
    else if n == 1: builtin::int_div 42 d
    else: walk (n-1) d
my $s = 0
for _ in 0..<180: &s = $s + walk 15 2
say "before"
say: walk 15 0
say "after""#;
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut out = Vec::new();
    let error = program.run_to(&mut out, 1).unwrap_err();
    assert!(matches!(error, RunError::Abort(m) if m.as_ref() == "division by zero"));
    assert_eq!(out, b"before\n");
    assert_eq!(
        program.observe(1).unwrap_err(),
        RuntimeError::Abort("division by zero".into())
    );
}

fn tree<const N: usize>(src: &str, input: [i64; N], remaining: usize) -> Option<i64> {
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let p = &program.0;
    let id = p
        .functions
        .iter()
        .position(|f| f.charged && f.arity == N)
        .unwrap() as u32;
    let constants: Vec<_> = p.constants.iter().cloned().map(V::pack).collect();
    let mut cache = Cache::default();
    let mut args = input.map(Word::Int);
    let result = cache.subtree(p, &constants, id, &mut args, remaining);
    assert_eq!(args.map(|w| Kind::Int.pack(w).unwrap()), input);
    assert!(cache.0[0].nested);
    assert_eq!(cache.0[0].code.is_some(), result.is_some());
    if result.is_some() {
        assert!(matches!(
            cache.run(remaining, id, &mut args),
            Some(Word::Int(_))
        ));
    }
    result.map(|w| Kind::Int.pack(w).unwrap())
}

#[test]
fn siblings_restore_their_prefix_and_return_their_depth() {
    let src = r#"my sum(a:int,n:int):int =
    if n == 0: a
    else: sum(a+1,n-1) + sum(a-1,n-1)
say: sum(7,12)"#;
    assert_eq!(tree(src, [7, 12], 12), Some(28672));
    assert_eq!(tree(src, [7, 12], 11), None);
    assert_eq!(tree(src, [7, 0], 0), Some(7));
    assert_eq!(tree(src, [i64::MIN, 1], 3), None);
    assert_eq!(tree(src, [i64::MAX / 2 + 1, 1], 4), None);
    assert_eq!(tree(src, [1, 21], 23), None); // fuel
    assert_eq!(tree(src, [1, 257], 1000), None); // frame limit
}

#[test]
fn tail_edges_and_different_return_labels_share_the_same_stack() {
    let src = r#"my f(a:int,b:int,n:int) =
    if n == 0: a-b
    else if n > 2: f(f(a,b,n-2), f(b,a,n-2), n-1)
    else: f(b,a,n-1)
say: f(7,2,5)"#;
    fn f(a: i64, b: i64, n: i64) -> i64 {
        if n == 0 {
            a - b
        } else if n > 2 {
            f(f(a, b, n - 2), f(b, a, n - 2), n - 1)
        } else {
            f(b, a, n - 1)
        }
    }
    assert_eq!(tree(src, [7, 2, 5], 32), Some(f(7, 2, 5)));
    assert_eq!(tree(src, [7, 2, 2], 0), Some(5));
    assert_eq!(tree(src, [7, 2, 3], 0), None);
    let unsafe_arm = src.replace("n == 0: a-b", "n == 0:\n        say a\n        a-b");
    assert_eq!(tree(&unsafe_arm, [7, 2, 5], 32), None);
}

#[test]
fn a_failed_sibling_does_not_publish_temporaries_or_output_twice() {
    use crate::effect::nominal::syntax::script::RunError;
    let src = r#"my join(a:int,n:int):int =
    if n == 0: builtin::int_div 42 a
    else: join(a,n-1) + join(a-1,n-1)
say "start"
say: join(14,14)"#;
    assert_eq!(tree(src, [12, 12], 15), None);
    assert!(tree(src, [13, 12], 12).is_some());
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut out = Vec::new();
    assert!(
        matches!(p.run_to(&mut out,128),Err(RunError::Abort(m)) if m.as_ref()=="division by zero")
    );
    assert_eq!(out, b"start\n");
}

#[test]
fn only_an_overwriting_zero_test_may_use_low_bits() {
    use Arithmetic::Eq;
    let mask = |d: i64, op| lower::remainder_mask(d, 3, &op);
    let forward = Instr::Binary(3, Eq, Src::Local(3), Src::Small(0));
    let reverse = Instr::Binary(3, Eq, Src::Small(0), Src::Take(3));
    for d in [0, 1, -1, 3, -6, i64::MAX] {
        assert_eq!(mask(d, forward), None);
    }
    assert_eq!(
        mask(8, Instr::Binary(4, Eq, Src::Local(3), Src::Small(0))),
        None
    );
    assert_eq!(
        mask(8, Instr::Binary(3, Eq, Src::Local(2), Src::Small(0))),
        None
    );
    assert_eq!(
        mask(8, Instr::Binary(3, Eq, Src::Local(3), Src::Small(-1))),
        None
    );
    for d in [2, 4, -8, 1i64 << 33, i64::MIN] {
        let m = mask(d, forward).unwrap();
        assert_eq!(mask(d, reverse), Some(m));
        for x in (-65..=65).chain([i64::MIN, i64::MAX, d, d + 1]) {
            assert_eq!(x & m == 0, x % d == 0, "{x} {d}");
        }
    }
}

#[test]
fn branching_on_a_negative_multiple_preserves_signed_values() {
    let src = r#"my walk(n:int,x:int):int =
    if n == 0: x
    else if std::int::mod x 8 == 0: walk(n-1,x+3)
    else: walk(n-1,x+1)
say: walk(2,-9)"#;
    for target in [0, -1] {
        let code = src.replace("8 == 0", &format!("8 == ({target})"));
        let (mut cache, id) = warm(&code, &[Word::Int(0); 2]);
        assert!(cache.0[0].code.is_some());
        for x in (-40..=40).chain([i64::MIN, i64::MAX - 40]) {
            let mut y = x;
            for _ in 0..9 {
                y += if y % 8 == target { 3 } else { 1 };
            }
            let result = cache.run(1024, id, &mut [9, x].map(Word::Int));
            assert!(matches!(result,Some(Word::Int(z)) if z==y), "{x} {target}");
        }
    }
}

#[test]
fn a_divisibility_test_only_refines_its_own_value_on_success() {
    let src = r#"my walk(n:int,x:int,y:int):int =
    if n == 0: x
    else if std::int::mod x 8 == 0: walk(n-1,std::int::div ARG DIV,y)
    else: walk(n-1,std::int::div x 8,y)
say: walk(2,-17,-11)"#;
    for (arg, d) in [
        ("x", 8),
        ("x", 2),
        ("x", 16),
        ("x", 3),
        ("y", 2),
        ("(x+1)", 4),
    ] {
        let code = src.replace("ARG", arg).replace("DIV", &d.to_string());
        let (mut cache, id) = warm(&code, &[Word::Int(0); 3]);
        assert!(cache.0[0].code.is_some(), "{code}");
        for x in (-128..=128).chain([i64::MIN, i64::MIN + 1, i64::MAX]) {
            for count in [1, 5] {
                let mut z = x;
                for _ in 0..count {
                    z = if z % 8 == 0 {
                        let value = match arg {
                            "x" => z,
                            "y" => -11,
                            _ => z + 1,
                        };
                        value / d
                    } else {
                        z / 8
                    };
                }
                let actual = cache.run(1024, id, &mut [count, x, -11].map(Word::Int));
                assert!(
                    matches!(actual,Some(Word::Int(got)) if got==z),
                    "{x} {arg} {d} {count}"
                );
            }
        }
    }
}
