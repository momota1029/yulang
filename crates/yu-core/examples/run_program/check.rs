use super::{Exit, Image, Outcome, Prelude, Value, io, result};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use yu_core::{effect::nominal::syntax::Cause, recursive::branch::Error};

#[derive(Deserialize)]
struct Case {
    source: String,
    ty: Option<String>,
    samples: Vec<(usize, Json)>,
    entries: Vec<(usize, String, Vec<usize>)>,
}

fn outcome(exit: Exit<Outcome>) -> Json {
    match exit {
        Exit::Return(Outcome::Value(Value::Num(n))) => json!({"Num": n.to_string()}),
        Exit::Return(Outcome::Value(Value::Text(t))) => json!({"Text": t}),
        Exit::Return(Outcome::Value(Value::Bit(b))) => json!({"Bit": b}),
        Exit::Return(Outcome::Timeout) => json!("Timeout"),
        Exit::Abort(t) => json!({"Abort": t}),
    }
}

pub(super) fn check(lib: &Prelude) {
    let (mut accepted, mut rejected, mut executions) = (0, 0, 0);
    let (mut instances, mut direct, mut switches) = (0, 0, 0);
    for line in io::stdin().lines() {
        let Case {
            source,
            ty,
            samples,
            mut entries,
        } = serde_json::from_str(&line.unwrap()).unwrap();
        match lib.compile_program(source.as_str().into()) {
            Err(e) => {
                assert_eq!(e.cause, Cause::Branch(Error::Inconsistent), "{source}");
                assert!(
                    ty.is_none() && samples.is_empty() && entries.is_empty(),
                    "{source}"
                );
                rejected += 1;
            }
            Ok(p) => {
                assert_eq!(Some(result(&p)), ty, "{source}");
                assert!(!samples.is_empty(), "{source}");
                let wire = serde_json::to_vec(p.image()).unwrap();
                let image: Image = serde_json::from_slice(&wire).unwrap();
                entries.sort_unstable_by_key(|r| r.0);
                let actual: Vec<_> = image
                    .entries()
                    .map(|(pc, e)| (pc, e.returns.to_string(), e.calls.clone()))
                    .collect();
                assert_eq!(actual, entries, "{source}");
                instances += entries.len();
                for (_, _, calls) in entries {
                    for op in calls {
                        if op % 4 == 3 {
                            switches += 1;
                        } else {
                            direct += 1;
                        }
                    }
                }
                let linked = image.link().unwrap();
                for (depth, expected) in samples {
                    let actual = p.run(0, Value::Bit(false), depth).unwrap();
                    assert_eq!(
                        linked.run(0, Value::Bit(false), depth).as_ref(),
                        Some(&actual),
                        "{source}"
                    );
                    assert_eq!(outcome(actual), expected, "depth {depth}\n{source}");
                    executions += 1;
                }
                accepted += 1;
            }
        }
    }
    assert!(accepted > 0 && rejected > 0 && direct > 0 && switches > 0);
    println!("{instances} entries, {direct} direct calls, {switches} tag switches matched Lean");
    println!("union programs: {accepted} accepted, {rejected} rejected, {executions} observations");
}
