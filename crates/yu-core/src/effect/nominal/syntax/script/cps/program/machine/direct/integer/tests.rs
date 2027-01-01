use super::*;
use crate::effect::nominal::syntax::script::RunError;

fn checked_batch(path: &mut Path) -> Option<usize> {
    match sum::run::<true>(path)? {
        Batch::Checked(count) => Some(count),
        Batch::Wide(_) => panic!("observation must retain the first wide operation"),
    }
}

#[test]
fn checked_steps_keep_the_last_complete_permutation() {
    let src = r#"my shift (n:int) (x:int) (y:int) =
    if n > 0: shift (n - 1) y (x + builtin::int_div n 2)
    else: x
say: shift 25 1 3"#;
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let p = &program.0;
    let f = p
        .functions
        .iter()
        .find(|f| f.charged && f.arity == 3)
        .unwrap();
    let end = f.pc
        + p.code[f.pc..]
            .iter()
            .position(|op| matches!(op, Instr::Call { tail: true, .. }))
            .unwrap();
    let mut regs = [Word::Function(0), Word::Int(25), Word::Int(1), Word::Int(3)];
    let mut report = Report::default();
    assert!(
        repeat::<true>(
            p,
            f.pc,
            end,
            &mut regs,
            0,
            #[cfg(all(feature = "jit", target_pointer_width = "64"))]
            &mut None,
            &mut report,
        )
        .is_none()
    );
    let (mut x, mut y) = (1, 3);
    for n in (1..=25).rev() {
        (x, y) = (y, x + n / 2);
    }
    assert!(matches!(regs,[_,Word::Int(0),Word::Int(a),Word::Int(b)] if (a,b)==(x,y)));
    assert_eq!(
        (report.direct, report.primitives, report.calls),
        (25, 25, 50)
    );
    let expected = format!("{x}\n").into_bytes();
    assert_eq!(program.run(1).unwrap(), expected);
    let (out, trace) = program.observe(1).unwrap();
    assert_eq!(out, expected);
    assert_eq!(
        (trace.tails, trace.primitives, trace.expansions),
        (25, 25, 0)
    );
}

#[test]
fn overflow_resumes_before_the_first_unrepresentable_step() {
    let src = r#"my grow (n:int) (x:int) =
    if n == 0: x
    else: grow (n-1) (x*2)
say: grow 65 1"#;
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (bytes, trace) = program.observe(65536).unwrap();
    assert_eq!(bytes, b"36893488147419103232\n");
    assert_eq!(program.run(65536).unwrap(), bytes);
    assert_eq!(trace.tails, 65);
    assert!(trace.expansions > 0);
}

#[test]
fn zero_divisor_after_a_successful_primitive_does_not_commit_a_partial_step() {
    let src = r#"my walk (n:int) (x:int) =
    if n == 0: x
    else: walk (n-1) (x + builtin::int_mod n 5 + builtin::int_div 22 (n-4))
say "before"
say: walk 25 0
say "after""#;
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut out = Vec::new();
    assert!(
        matches!(program.run_to(&mut out,65536), Err(RunError::Abort(m)) if m.as_ref()=="division by zero")
    );
    assert_eq!(out, b"before\n");
    assert_eq!(
        program.observe(65536).unwrap_err(),
        RuntimeError::Abort("division by zero".into())
    );
}

fn two_argument_path(p: &Program, n: i64, s: i64) -> Path {
    let start = p
        .functions
        .iter()
        .find(|f| f.charged && f.arity == 2)
        .unwrap()
        .pc;
    let end = start
        + p.code[start..]
            .iter()
            .position(|op| matches!(op, Instr::Call { tail: true, .. }))
            .unwrap();
    Path::read(p, start, end, &[Word::Int(n), Word::Int(s)]).unwrap()
}

#[test]
fn counted_folds_commit_only_whole_steps_in_source_order() {
    let lib = Prelude::standard().unwrap();
    for (guard, advance, body, inputs) in [
        (
            "n > 0",
            "n-1",
            "s + builtin::int_div n (-7) + builtin::int_mod (-n) 13",
            &[(0, 5), (1, 3), (10001, 7), (93, i64::MIN + 50)][..],
        ),
        (
            "n < 12",
            "n+3",
            "s - builtin::int_mod (3*n) (-5) + n",
            &[(-71, 5), (10, 2), (12, i64::MAX), (i64::MIN, 0)],
        ),
        (
            "n > 0",
            "n-1",
            "s + n - n",
            &[(17, 9), (17, i64::MAX - 13), (1, i64::MAX)],
        ),
        (
            "n < 0",
            "n+1",
            "s + builtin::int_div n (-1)",
            &[(i64::MIN, 1), (-7, 0)],
        ),
        (
            "n < 0",
            "n+1",
            "s + builtin::int_mod n (-1)",
            &[(i64::MIN, 1)],
        ),
        (
            "n > 0",
            "n+1",
            "s + n + builtin::int_mod (2*n) 7",
            &[(i64::MAX / 2, -(i64::MAX / 2))],
        ),
        ("n > 0", "n-1", "s + builtin::int_mod n 0", &[(14, 0)]),
        ("n > 0", "n+2", "s + n", &[(i64::MAX, -1)]),
    ] {
        let source = format!(
            "my walk (n:int) (s:int):int = if {guard}: walk ({advance}) ({body}) else: s\nsay: walk 1 0"
        );
        let program = lib.compile_cps_program_at(source.into(), None).unwrap();
        let p = &program.0;
        for &(n, s) in inputs {
            let decode = || two_argument_path(p, n, s);
            let mut reference = decode();
            let mut folded = decode();
            let steps = reference.portable::<true>();
            assert_eq!(
                checked_batch(&mut folded),
                Some(steps),
                "{body} at {n}, {s}"
            );
            assert_eq!(
                folded.values[..2],
                reference.values[..2],
                "{body} at {n}, {s}"
            );
        }
    }
}

#[test]
fn varying_divisors_are_not_literals() {
    let source = r#"my step (n:int) (s:int):int =
    if n > 0: step (n-1) (s + builtin::int_div n s)
    else: s
say: step 19 2"#;
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(source.into(), None)
        .unwrap();
    let mut path = two_argument_path(&program.0, 19, 2);
    assert_eq!(checked_batch(&mut path), None);
    assert_eq!(path.values[..2], [19, 2]);
}

#[test]
fn signed_quotient_fold_preserves_tail_and_primitive_counts() {
    let src = r#"my walk (n:int) (s:int):int =
    if n < 90000: walk (n+3) (s + builtin::int_div (5*n) (-7) - builtin::int_mod n 13)
    else: s
say: walk (-90000) 42"#;
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut path = two_argument_path(&program.0, -90000, 42);
    let expected = (-90000i64..90000)
        .step_by(3)
        .fold(42, |s, n| s + 5 * n / -7 - n % 13);
    assert_eq!(checked_batch(&mut path), Some(60000));
    assert_eq!(&path.values[..2], &[90000, expected]);
    let bytes = format!("{expected}\n").into_bytes();
    assert_eq!(program.run(1).unwrap(), bytes);
    let (out, trace) = program.observe(1).unwrap();
    assert_eq!(out, bytes);
    assert_eq!(
        (trace.tails, trace.primitives, trace.expansions),
        (60000, 120000, 0)
    );
}

#[test]
fn simultaneous_differences_match_checked_calls_before_any_commit() {
    let lib = Prelude::standard().unwrap();
    for (test, args, seed, expected) in [
        ("n > 0", "(a+n) (b+a) (n-1)", [1, -7, 4096], Some(4096)),
        ("n < 100", "(a-2) (b+3*a) (n+3)", [3, 5, -100], Some(67)),
        (
            "n > 0",
            "(a+1) (b+a) (n-1)",
            [-40, i64::MIN + 100, 100],
            None,
        ),
        ("n > 0", "(a+n-n) (b+a) (n-1)", [i64::MAX, 0, 64], None),
        ("n > 0", "(a*2) (b-a) (n-1)", [1, 0, 42], None),
        ("n > 0", "(a+b) (a-b) (n-1)", [1, 3, 42], None),
        ("n > 0", "b a (n-1)", [1, 2, 40], None),
        ("n > 0", "b (b-a) (n-1)", [1, 7, 1025], Some(1025)),
        ("n > 0", "b (0-a) (n-1)", [1, i64::MIN, 512], None),
        ("n > 0", "b (a+1-1) (n-1)", [1, i64::MAX, 1024], None),
        ("n < 1024", "(b+5) (a-3) (n+2)", [3, 5, 0], Some(512)),
        ("n > 0", "b a (n-1)", [1, 1, 40], Some(40)),
    ] {
        let src = format!(
            "my step (a:int) (b:int) (n:int):int = if {test}: step {args} else: b\nsay: step 3 5 1"
        );
        let compiled = lib.compile_cps_program_at(src.into(), None).unwrap();
        let p = &compiled.0;
        let start = p
            .functions
            .iter()
            .find(|f| f.charged && f.arity == 3)
            .unwrap()
            .pc;
        let end = start
            + p.code[start..]
                .iter()
                .position(|op| matches!(op, Instr::Call { tail: true, .. }))
                .unwrap();
        let decode = || Path::read(p, start, end, &seed.map(Word::Int)).unwrap();
        let mut path = decode();
        assert_eq!(checked_batch(&mut path), expected, "{args}");
        if let Some(count) = expected {
            let mut checked = decode();
            assert_eq!(checked.portable::<true>(), count);
            assert_eq!(path.values[..3], checked.values[..3]);
        } else {
            assert_eq!(path.values, decode().values);
        }
    }
}

#[test]
fn counted_differences_preserve_logical_tail_calls() {
    let src = r#"my walk n a b = if n == 0: b else: walk (n-1) (a+n) (b+a)
say: walk 4096 3 5"#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (mut a, mut b) = (3i64, 5i64);
    for n in (1..=4096).rev() {
        (a, b) = (a + n, b + a);
    }
    let (bytes, t) = p.observe(1).unwrap();
    assert_eq!(bytes, format!("{b}\n").into_bytes());
    assert_eq!(p.run(1).unwrap(), bytes);
    assert_eq!(t.tails, 4096);
    assert_eq!(t.expansions, 0);
}

#[test]
fn small_affine_maps_match_every_checked_intermediate() {
    use crate::effect::nominal::syntax::script::cps::program::series::{Input::*, Series};
    let mut accepted = 0;
    for mut code in 0..81 {
        let factors: [i32; 4] = std::array::from_fn(|_| {
            let digit = code % 3 - 1;
            code /= 3;
            digit
        });
        let mut batch = Series::default();
        let mut row = |j: usize, c| {
            let x = batch
                .push(Arithmetic::Mul, Slot(0), Literal(factors[j]))
                .unwrap();
            let y = batch
                .push(Arithmetic::Mul, Literal(factors[j + 1]), Slot(1))
                .unwrap();
            let v = batch.push(Arithmetic::Add, x, y).unwrap();
            batch.push(Arithmetic::Add, v, Literal(c)).unwrap()
        };
        let next = [row(0, 1), row(2, -1)];
        let batch = batch.finish(&next);
        let [a, b, c, d] = factors.map(i64::from);
        for initial in [[-3, 5], [0, 0], [i64::MIN, 1], [i64::MAX, -1]] {
            for n in [1, 2, 3, 32, 257] {
                if let Some(actual) = batch.run(&initial, n) {
                    let reference = (0..n).try_fold(initial, |[x, y], _| {
                        Some([
                            x.checked_mul(a)?
                                .checked_add(y.checked_mul(b)?)?
                                .checked_add(1)?,
                            x.checked_mul(c)?
                                .checked_add(y.checked_mul(d)?)?
                                .checked_sub(1)?,
                        ])
                    });
                    assert_eq!(
                        reference,
                        Some([actual[0], actual[1]]),
                        "{initial:?} {n} {factors:?}"
                    );
                    accepted += 1;
                }
            }
        }
    }
    assert!(accepted > 300);
}

#[test]
fn powers_resume_at_entry_with_the_entire_caller_window() {
    let src = r#"my go n a b = if n == 0: a else: go (n-1) b (a+b)
my outer i j = i + go 1025 0 1 - j
say: outer 37 19"#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (mut a, mut b) = (BigInt::from(0), BigInt::from(1));
    for _ in 0..1025 {
        (a, b) = (b.clone(), a + b);
    }
    let expected = format!("{}\n", a + 18).into_bytes();
    assert_eq!(p.run(2).unwrap(), expected);
    for depth in 0..=4 {
        assert_eq!(p.run(depth), p.observe(depth).map(|r| r.0));
    }
    let t = p.observe(2).unwrap().1;
    assert_eq!(t.tails, 1025);
    assert!(t.expansions > 0 && t.direct < 1025);
}

#[test]
fn a_wide_answer_still_executes_the_effect_in_the_exit_arm() {
    let src = r#"act ask:
    our get: int -> int
my go a n = if n < 900: go (1-2*a) (n+3) else: ask::get (a+n)
say: catch (go 1 0 + 7):
    ask::get x, k -> k x + k (x+1)
    v -> 0"#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let a = (0..300).fold(BigInt::from(1), |a, _| 1 - 2 * a);
    let answer = format!("{}\n", (a + 907) * 2 + 1);
    assert_eq!(p.run(64).unwrap(), answer.as_bytes());
    let (out, report) = p.observe(64).unwrap();
    assert_eq!(out, answer.as_bytes());
    assert_eq!(report.resumes, 2);
}
