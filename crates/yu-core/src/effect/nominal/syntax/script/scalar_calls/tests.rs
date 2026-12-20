use super::*;

fn compile(src: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap()
}

const CURVE: &str = "my curve (x: float) =
    my a = x*x-1.0
    my b = a*a-2.0
    my c = b*b-3.0
    if c > x: c else: x-c
";

#[test]
fn repeated_calls_share_code_but_keep_separate_results() {
    let int_curve = CURVE.replace("float", "int").replace(".0", "");
    let one = compile(&format!("{int_curve}curve (0+1)"));
    let mut script = compile(&format!(
        "{int_curve}my a = curve (0+1)
my b = curve (2+1)
my c = curve (2+2)
a
b
c"
    ));
    assert!(script.code.initializer_count() < 2 * one.code.initializer_count());
    assert!(
        script
            .steps
            .iter()
            .any(|s| matches!(s, Step::EvalRange { start, end } if end - start > 1))
    );
    assert!(script.words.is_some());
    for _ in 0..2 {
        assert_eq!(script.run(&mut vec![], 1).unwrap(), ["0", "3841", "49726"]);
        // Also exercise the general VM on the same checked control.
        script.words = None;
    }
}

#[test]
fn first_call_can_be_skipped() {
    let s = compile(&format!(
        "{CURVE}my n = 3.0+0.0
my a = if n < 0.0: curve n else: 7.0
my b = curve n
my c = curve (0.0+1.0)
(a,b,c)"
    ));
    assert!(s.steps.iter().any(|s| matches!(s, Step::EvalRange { .. })));
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(7.0, 3841.0, 0.0)"]);
}

#[test]
fn the_first_argument_can_also_be_a_free_variable() {
    let s = compile(
        "my seed = 2.0+1.0
my curve (x: float) =
    my a = x*x
    my b = a*a
    my c = b+x
    c+seed
(curve seed, curve (1.0+1.0), curve seed)",
    );
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(87.0, 21.0, 87.0)"]);
}

#[test]
fn preserve_numeric_instances() {
    let s = compile(
        "my curve x =
    my a = x*x
    my b = a*a
    my c = b+x
    c+x
(curve (1+2), curve (1.0+1.0), curve (3+1), curve (0.5+0.5))",
    );
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(87, 20.0, 264, 3.0)"]);
}

#[test]
fn output_is_still_published_once_per_call() {
    let s = compile(
        "my curve (x: float) =
    my a = x*x
    my b = a*a
    my c = b+x
    say x
    c+x
(curve (1.0+1.0), curve (2.0+1.0))",
    );
    let mut out = Vec::new();
    assert_eq!(s.run(&mut out, 1).unwrap(), ["(20.0, 87.0)"]);
    assert_eq!(out, b"2.0\n3.0\n");
}

#[test]
fn a_private_partition_can_abort_on_a_later_input() {
    let src = r#"my field(s: str) = {
    my (lf,_,_) = builtin::str_partition s "\n"
    my (cr,_,_) = builtin::str_partition s "\r"
    if lf or cr: builtin::abort "newline"
    s
}
my a = field ("a"+"1")
my b = field ("b"+"2")
(a,b)"#;
    let s = compile(src);
    assert!(s.steps.iter().any(|s| matches!(s, Step::EvalRange { .. })));
    assert_eq!(s.run(&mut vec![], 1).unwrap(), [r#"("a1", "b2")"#]);
    let s = compile(&src.replace("b\"+", "b\\n\"+"));
    assert!(matches!(s.run(&mut vec![], 1), Err(RunError::Abort(s)) if s.as_ref() == "newline"));
}
