#![cfg(feature = "syntax")]

use yu_core::{
    effect::nominal::syntax::{Cause, Diagnostic, Prelude},
    mono::{
        Entry, Outcome, Scalar, Value,
        direct::{CompileError, Compiled},
    },
    recursive,
};

const PARITY: &str = "my even n = if n == 0: true else: odd (n - 1)\n\
                      my odd n = if n == 0: false else: even (n - 1)";
const STD: &str = include_str!("../../../lib/std/prelude.yu");

fn compile(src: &str) -> Result<Compiled, Diagnostic> {
    Prelude::standard().unwrap().compile_scalar(src.into())
}

fn reject(src: &str) -> Diagnostic {
    compile(src).unwrap_err()
}

fn evaluate(src: &str, depth: usize) -> Outcome {
    let code = compile(src).unwrap().link().unwrap();
    let answer = code.run(depth);
    #[cfg(feature = "jit")]
    assert_eq!(code.jit().unwrap().run(depth), answer);
    answer
}

#[test]
fn mutual_recursion_and_nested_polymorphic_calls_from_source() {
    let text = format!("{PARITY}\nmy id x = x\nmy a = id 6\nid (even (id a))");
    let code = compile(&text).unwrap();
    assert_eq!(code.output, Scalar::Bool);
    assert_eq!(code.image().code.len(), 3);
    assert_eq!(
        code.image().entries,
        [
            Entry::IntInt(2),
            Entry::IntInt(2),
            Entry::IntBool(0),
            Entry::BoolBool(2)
        ]
    );
    assert_eq!(evaluate(&text, 6), Outcome::Timeout);
    assert_eq!(evaluate(&text, 7), Outcome::Ok(Value::Bit(true)));
    assert_eq!(
        evaluate(&format!("{PARITY}\nodd(-1)"), 1000),
        Outcome::Timeout
    );
}

#[test]
fn declaration_order_and_shadowing_keep_old_rhs_and_call_targets() {
    let src = "my a = id (b + 1)\nmy id x = x\nmy b = (4)\nmy a = id (a - 1)\nmy id _ = true\nmy c = id a\na";
    let compiled = compile(src).unwrap();
    assert_eq!(
        compiled.image().entries,
        [Entry::IntInt(0), Entry::IntInt(0), Entry::IntBool(1)]
    );
    assert_eq!(evaluate(src, 1), Outcome::Ok(Value::Num(4.into())));
    assert_eq!(
        evaluate("my f x = later\nmy later = 7\nf false", 1),
        Outcome::Ok(Value::Num(7.into()))
    );
    let forward = "my id x = x\nmy a = id b\nmy b = id 3\na";
    let err = reject(forward);
    assert_eq!(err.cause, Cause::BeforeInitialization("b".into()));
    assert_eq!(forward[err.range].trim(), "b");
}

#[test]
fn signatures_are_inferred_together_and_all_bodies_are_checked() {
    let err = reject(&format!("{PARITY}\nmy id x = x\neven (id true)"));
    assert_eq!(
        err.cause,
        Cause::Recursive(recursive::Error::Client(CompileError::NoSolution))
    );
    let bad = "my f n = if n == 0: true else: f false\n42";
    let err = reject(bad);
    assert_eq!(
        err.cause,
        Cause::Recursive(recursive::Error::InconsistentComponent(0))
    );
    assert_eq!(bad[err.range].trim(), "if n == 0: true else: f false");
    assert!(
        matches!(reject("my f x = absent x\nf 0").cause,Cause::Unknown(name) if name=="absent")
    );
    assert!(matches!(
        reject("my f f = f 1\nf 2").cause,
        Cause::Unsupported(_)
    ));
    assert!(matches!(
        reject("my f x = x\nf(1, 2)").cause,
        Cause::Unsupported(_)
    ));
}

#[test]
fn operator_dispatch_comes_from_the_imported_rhs_and_name() {
    let lib = Prelude::load(
        // Rename both the binding and its uses in >= and <=.
        STD.replace("==", "===")
            .replace("infix (-)", "infix (%%)")
            .into(),
    )
    .unwrap();
    let source = "my f n = if n === 0: 8 else: f (n %% 1)\nf 2";
    let code = lib.compile_scalar(source.into()).unwrap().link().unwrap();
    assert_eq!(code.run(3), Outcome::Ok(Value::Num(8.into())));
    assert!(
        lib.compile_scalar("my f n = if n == 0: 8 else: f (n - 1)\nf 2".into())
            .is_err()
    );
    let swapped = Prelude::load(STD.replace("x.add y", "x.sub y").into()).unwrap();
    assert_eq!(
        swapped
            .compile_scalar("7 + 2".into())
            .unwrap()
            .link()
            .unwrap()
            .run(1),
        Outcome::Ok(Value::Num(5.into()))
    );
    assert!(Prelude::load(STD.replace("x.eq y", "y.eq x").into()).is_err());
    let unknown = Prelude::load(STD.replace("x.eq y", "x.unknown y").into()).unwrap();
    unknown.compile_scalar("7 + 2".into()).unwrap();
    let src = "1 == 0";
    let err = unknown.compile_scalar(src.into()).unwrap_err();
    assert_eq!(
        err.cause,
        Cause::Unsupported(yu_syntax::SyntaxKind::InfixOperatorUse)
    );
    assert_eq!(src[err.range].trim(), "==");
}

#[test]
fn arbitrary_precision_and_radices_survive_calls_and_decrement() {
    assert_eq!(
        evaluate("my next x = x - 1\nnext 0x1_0000_0000_0000_0000", 1),
        Outcome::Ok(Value::Num(u64::MAX.into()))
    );
    assert_eq!(
        evaluate("my id x = x\nid (0b101 + 0o12)", 1),
        Outcome::Ok(Value::Num(15.into()))
    );
    assert_eq!(
        evaluate("my id x = x\nid (-0x2a)", 1),
        Outcome::Ok(Value::Num((-42).into()))
    );
    assert_eq!(
        evaluate("my id x = x\nid ((0o7 - 7) == 0)", 1),
        Outcome::Ok(Value::Bit(true))
    );
}

#[test]
fn standalone_image_rechecks_the_client_and_preserves_large_captures() {
    use yu_core::mono::direct::{ModuleError, ModuleImage};
    let code = compile("my id x = x\nmy v = 18446744073709551616\nmy w = id true\nid v").unwrap();
    let data = serde_json::to_vec(&code.into_module()).unwrap();
    let load = || serde_json::from_slice::<ModuleImage>(&data).unwrap();
    let program = load().link().unwrap();
    assert_eq!(
        program.run(1),
        Outcome::Ok(Value::Num((u64::MAX as u128 + 1).into()))
    );
    let mut changed = load();
    changed.image.entries.swap(0, 1);
    assert_eq!(changed.link().unwrap_err(), ModuleError::Client);
    let mut changed = load();
    changed.client.captured.clear();
    assert_eq!(changed.link().unwrap_err(), ModuleError::Client);
    let mut changed = load();
    changed.output = Scalar::Bool;
    assert_eq!(changed.link().unwrap_err(), ModuleError::Client);
    let mut changed = load();
    changed.image.code.clear();
    assert!(matches!(changed.link(), Err(ModuleError::Code(_))));
}
