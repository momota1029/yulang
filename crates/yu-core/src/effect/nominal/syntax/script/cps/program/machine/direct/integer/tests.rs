use super::*;
use crate::effect::nominal::syntax::script::RunError;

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
    repeat::<true>(
        p,
        f.pc,
        end,
        &mut regs,
        0,
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        &mut None,
        &mut report,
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
                sum::run::<true>(&mut folded),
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
    assert_eq!(sum::run::<true>(&mut path), None);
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
    assert_eq!(sum::run::<true>(&mut path), Some(60000));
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
