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
    let (cache, id) = warm(src, &[Word::Int(0); 3]);
    assert!(cache.0[0].code.is_some());
    assert!(matches!(
        cache.run(id, &mut [5, 10, 3].map(Word::Int)),
        Some(Word::Int(93))
    ));
    for (input, header) in [
        ([5, 0, 2], [1, 69, 0]),
        ([5, i64::MAX - 4, 2], [4, i64::MAX - 1, 2]),
        ([4, 0, i64::MIN], [3, 3, i64::MIN]),
    ] {
        let mut args = input.map(Word::Int);
        assert!(cache.run(id, &mut args).is_none());
        assert_eq!(args.map(|x| Kind::Int.pack(x).unwrap()), header);
    }
    assert!(cache.run(id + 1, &mut [0, 0, 0].map(Word::Int)).is_none());
    assert!(
        cache
            .run(id, &mut [Word::Float(0), Word::Int(0), Word::Int(0)])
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
    let (cache, id) = warm(&src, &args);
    assert!(cache.0[0].code.is_some());
    let run = |x: f64, y: f64, n| {
        let mut args = [
            Word::Float(x.to_bits()),
            Word::Float(y.to_bits()),
            Word::Int(n),
        ];
        Kind::Real.pack(cache.run(id, &mut args).unwrap()).unwrap() as u64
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
