//! Run a local scope, emit its image, or compare source cases with Lean.
use serde::Deserialize;
use std::{
    io::{self, BufRead},
    process::ExitCode,
};
use yu_core::{
    effect::nominal::syntax::{
        Cause, Prelude,
        local::{Bindings, Scope},
    },
    fatal::{Exit, index},
    interval::{Problem, Term},
    mono::{Image, Outcome, Value},
};

fn main() -> ExitCode {
    let names = Bindings {
        family: "var",
        handler: "run",
        factory: "var_ref",
        reader: "get",
    };
    let scope = Prelude::standard()
        .expect("bundled prelude")
        .local(names, 0)
        .expect("local binding definitions");
    let arg = std::env::args().nth(1);
    if arg.as_deref() == Some("--check") {
        check(&scope);
        return ExitCode::SUCCESS;
    }
    if arg.as_deref() == Some("--check-fatal") {
        check_fatal(&scope);
        return ExitCode::SUCCESS;
    }
    let text = match io::read_to_string(io::stdin().lock()) {
        Ok(src) => src,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    let program = match scope.specialize(text.into(), Term::Any, Problem::default()) {
        Ok(Exit::Return(program)) => program,
        Ok(Exit::Abort(message)) => {
            if arg.as_deref() == Some("--image") {
                println!("{}", serde_json::json!({"Abort": message}));
                return ExitCode::SUCCESS;
            }
            eprintln!("{message}");
            return ExitCode::FAILURE;
        }
        Err(e) => {
            eprintln!("{:?} at {:?}", e.cause, e.range);
            return ExitCode::FAILURE;
        }
    };
    if arg.as_deref() == Some("--image") {
        println!("{}", serde_json::to_string(&program.image).unwrap());
        return ExitCode::SUCCESS;
    }
    match execute(program.image, program.initial) {
        Value::Bit(b) => println!("{b}"),
        Value::Num(x) => println!("{x}"),
    }
    ExitCode::SUCCESS
}

fn execute(image: Image, x: Value) -> Value {
    let p = image.link().unwrap();
    #[cfg(feature = "jit")]
    let result = p.jit().unwrap().run(0, x, 1);
    #[cfg(not(feature = "jit"))]
    let result = p.run(0, x, 1);
    match result {
        Outcome::Ok(v) => v,
        other => panic!("closed entry failed: {other:?}"),
    }
}

#[derive(Deserialize)]
struct Case {
    source: String,
    target: Term,
    image: Option<Image>,
    value: Value,
}

fn check(scope: &Scope<'_>) {
    let mut counts = [0usize; 2];
    for (i, line) in io::stdin().lock().lines().enumerate() {
        let case: Case = serde_json::from_str(&line.unwrap()).unwrap();
        let actual = scope.compile(case.source.into(), case.target, Problem::default());
        match (actual, case.image) {
            (Ok(p), Some(expected)) => {
                assert_eq!(p.image, expected, "image {i}");
                assert_eq!(execute(p.image, p.initial), case.value, "result {i}");
                counts[0] += 1;
            }
            (Err(e), None) if e.cause == Cause::InconsistentTypes => counts[1] += 1,
            (Err(e), _) => panic!("unexpected error {e:?} at {i}"),
            (Ok(_), None) => panic!("unexpected acceptance at {i}"),
        }
    }
    assert!(counts.iter().all(|n| *n > 0));
    println!(
        "local handlers: {} images and results, {} rejections matched Lean",
        counts[0], counts[1]
    );
}

#[derive(Deserialize)]
struct Reads {
    source: String,
    xs: Vec<u64>,
    i: String,
    first: Option<u64>,
    item: Option<u64>,
    message: Option<String>,
}

fn check_fatal(scope: &Scope<'_>) {
    let mut counts = [0usize; 4];
    for (n, line) in io::stdin().lock().lines().enumerate() {
        let r: Reads = serde_json::from_str(&line.unwrap()).unwrap();
        let code = scope
            .specialize(r.source.into(), Term::Any, Problem::default())
            .unwrap();
        match (code, r.first) {
            (Exit::Return(p), Some(v)) => {
                assert_eq!(
                    execute(p.image, p.initial),
                    Value::Num(v.into()),
                    "field {n}"
                );
                counts[0] += 1;
            }
            (Exit::Abort(_), None) => counts[1] += 1,
            _ => panic!("wrong field outcome at {n}"),
        }
        let source = format!("{:?}[{}]", r.xs, r.i);
        let plan = scope
            .specialize(source.into(), Term::Any, Problem::default())
            .unwrap();
        match (plan, index(&r.xs, &r.i.parse().unwrap()), r.item) {
            (Exit::Return(p), Exit::Return(v), Some(expected)) => {
                assert!(r.message.is_none(), "unexpected diagnostic {n}");
                assert_eq!(
                    execute(p.image, p.initial),
                    Value::Num(expected.into()),
                    "compiled index {n}"
                );
                assert_eq!(*v, expected, "index {n}");
                counts[2] += 1;
            }
            (Exit::Abort(actual), Exit::Abort(expected), None) => {
                assert_eq!(actual, expected, "index failure {n}");
                assert_eq!(r.message.as_deref(), Some(&*actual), "index message {n}");
                counts[3] += 1;
            }
            _ => panic!("wrong index outcome at {n}"),
        }
    }
    assert!(counts.iter().all(|n| *n > 0));
    println!(
        "reads: {} returned, {} aborted; indices: {} returned, {} aborted matched Lean",
        counts[0], counts[1], counts[2], counts[3]
    );
}
