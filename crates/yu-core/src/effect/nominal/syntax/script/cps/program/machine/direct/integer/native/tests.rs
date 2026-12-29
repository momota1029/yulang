use super::*;

fn body(p: &Program, arity: usize) -> (usize, usize) {
    let start = p
        .functions
        .iter()
        .find(|f| f.charged && f.arity == arity)
        .unwrap()
        .pc;
    let end = start
        + p.code[start..]
            .iter()
            .position(|op| matches!(op, Instr::Call { tail: true, .. }))
            .unwrap();
    (start, end)
}

#[test]
fn a_warm_site_reloads_the_arguments_and_commits_simultaneous_swaps() {
    let src = r#"my shift (n:int) (x:int) (y:int) (d:int):int =
    if n == 0: x
    else: shift (n - 1) y (x + builtin::int_div n d + builtin::int_mod (-n) d) d
say: shift 9001 3 7 (-5)"#;
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let p = &program.0;
    let (start, end) = body(p, 4);
    let mut engine = None;
    for input in [
        [9, 5, 8, 2],
        [9001, 3, 7, -5],
        [121, -4, 9, 6],
        [10, 2, 3, 0],
    ] {
        let mut path = Path::read(p, start, end, &input.map(Word::Int)).unwrap();
        let [mut n, mut x, mut y, d] = input;
        while n != 0 && d != 0 {
            (x, y) = (y, x + n / d + (-n) % d);
            n -= 1;
        }
        let count = run::<true>(&mut path, start, end, &mut engine);
        assert_eq!(count as i64, input[0] - n);
        assert_eq!(path.values[..4], [n, x, y, d]);
        if input[0] == 9 {
            assert!(engine.is_none());
        } else {
            let sites = &engine.as_ref().unwrap().tails.0;
            assert_eq!(sites.len(), 1);
            assert!(sites[0].function.is_some());
        }
        if input[0] == 9001 {
            let expected = format!("{x}\n").into_bytes();
            assert_eq!(program.run(1).unwrap(), expected);
            let (out, t) = program.observe(1).unwrap();
            assert_eq!(out, expected);
            assert_eq!((t.tails, t.primitives, t.expansions), (9001, 18002, 0));
        }
    }
}

#[test]
fn checked_arithmetic_exits_at_the_last_complete_call() {
    let lib = Prelude::standard().unwrap();
    for op in [
        "x + y",
        "x - y",
        "x * y",
        "builtin::int_div x y",
        "builtin::int_mod x y",
    ] {
        let src = format!(
            "my step (n:int) (x:int) (y:int):int = if n > 0: step (n - 1) ({op}) y else: x\nsay: step 5 3 2"
        );
        let program = lib.compile_cps_program_at(src.into(), None).unwrap();
        let p = &program.0;
        let key = body(p, 3);
        let decode = |input: [i64; 3]| Path::read(p, key.0, key.1, &input.map(Word::Int)).unwrap();
        let template = decode([4, 5, 6]);
        let site = Site {
            key: (key.0, key.1, 3),
            function: Function::new(|module| compile(module, &template)),
        };
        for input in [
            [5, i64::MIN, -1],
            [5, -19, 0],
            [5, i64::MAX - 1, 1],
            [5, i64::MIN + 1, 1],
            [5, i64::MAX / 2, 2],
            [3, -23, -5],
            [-1, 1, 0],
        ] {
            let mut path = decode(input);
            let mut reference = decode(input);
            let steps = reference.portable::<true>();
            assert_eq!(site.call(&mut path), Some(steps), "{op} {input:?}");
            assert_eq!(path.values[..3], reference.values[..3], "{op} {input:?}");
        }
    }
}

#[test]
fn a_late_zero_divisor_returns_to_the_original_diagnostic() {
    use crate::effect::nominal::syntax::script::RunError;
    let src = r#"my walk (n:int) (x:int):int =
    if n == 0: x
    else: walk (n-1) (x + builtin::int_div n (n-3))
say "before"
say: walk 9001 0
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
