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
