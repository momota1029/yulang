use super::{Exit, Image, Outcome, Prelude, Value, io, result};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use yu_core::{
    effect::{Mark, nominal::syntax::Cause},
    recursive::branch::Error,
};

type Captures = (usize, Vec<(usize, Json)>);
type Projection = (usize, Option<usize>, Vec<String>);

#[derive(Deserialize)]
struct Case {
    source: String,
    fuel: usize,
    handlers: Vec<(usize, Json)>,
    // Number of ordered initializers and the erased operands in body order.
    captures: Option<Captures>,
    rejection: Option<Rejection>,
    ty: Option<String>,
    samples: Vec<(usize, Json)>,
    // A missing result denotes an unavailable argument type or a private slot.
    #[serde(default)]
    calls: Vec<(usize, Value, usize, Option<Json>)>,
    entries: Vec<(usize, String, Vec<usize>)>,
    // The tagged compiler exports a vector of masks per input key.
    projections: Option<Vec<Projection>>,
}

// The default negative cases still require an inconsistent type. Name
// the precise earlier diagnostic for rejected action chains and initializers.
#[derive(Deserialize)]
enum Rejection {
    Unhandled(u64, u64),
    Ambiguous(String),
    Unknown(String),
    BeforeInitialization(String),
}

fn expected(rejection: Option<Rejection>) -> Cause {
    match rejection {
        None => Cause::Branch(Error::Inconsistent),
        Some(Rejection::Unhandled(parent, op)) => Cause::Unhandled(Mark {
            parent,
            op,
            weight: vec![],
        }),
        Some(Rejection::Ambiguous(name)) => Cause::Ambiguous(name),
        Some(Rejection::Unknown(name)) => Cause::Unknown(name),
        Some(Rejection::BeforeInitialization(name)) => Cause::BeforeInitialization(name),
    }
}

pub(super) fn outcome(exit: Exit<Outcome>) -> Json {
    match exit {
        Exit::Return(Outcome::Value(Value::Num(n))) => json!({"Num": n.to_string()}),
        Exit::Return(Outcome::Value(Value::Text(t))) => json!({"Text": t}),
        Exit::Return(Outcome::Value(Value::Bit(b))) => json!({"Bit": b}),
        Exit::Return(Outcome::Tagged { name, payload, .. }) => json!({"Tagged":[name,payload]}),
        Exit::Return(Outcome::Timeout) => json!("Timeout"),
        Exit::Abort(t) => json!({"Abort": t}),
    }
}

pub(super) fn check(lib: &Prelude) {
    let (mut accepted, mut rejected, mut executions) = (0, 0, 0);
    let (mut handler_count, mut tokens) = (0, 0);
    let mut projected = 0;
    let (mut callable, mut unavailable) = (0, 0);
    let mut reads = 0;
    let (mut instances, mut direct, mut switches) = (0, 0, 0);
    for line in io::stdin().lines() {
        let Case {
            source,
            fuel,
            handlers,
            captures,
            rejection,
            ty,
            samples,
            calls,
            mut entries,
            projections,
        } = serde_json::from_str(&line.unwrap()).unwrap();
        match lib.compile_program_with_fuel(source.as_str().into(), fuel) {
            Err(e) => {
                assert_eq!(e.cause, expected(rejection), "{source}");
                assert!(
                    ty.is_none() && samples.is_empty() && entries.is_empty() && handlers.is_empty(),
                    "{source}"
                );
                assert!(projections.is_none_or(|p| p.is_empty()));
                assert!(calls.is_empty());
                rejected += 1;
            }
            Ok(p) => {
                assert!(rejection.is_none(), "{source}");
                assert_eq!(Some(result(&p)), ty, "{source}");
                assert!(!samples.is_empty(), "{source}");
                let wire = serde_json::to_vec(p.image()).unwrap();
                let json: Json = serde_json::from_slice(&wire).unwrap();
                let mut actual = Vec::new();
                let mut cells = Vec::new();
                for (i, body) in json["bodies"].as_array().unwrap().iter().enumerate() {
                    for item in body["code"].as_array().unwrap() {
                        if item.get("Capture").is_some() || item.get("CapturedIndex").is_some() {
                            cells.push((i, item.clone()));
                        }
                        if let Some(h) = item.get("Action") {
                            actual.push((i, h.clone()));
                            handler_count += 1;
                            tokens += h["code"].as_array().unwrap().len();
                        }
                    }
                }
                assert_eq!(actual, handlers, "{source}");
                let (initializers, expected_reads) = captures.unwrap_or_default();
                assert_eq!(
                    json.get("initializers").and_then(Json::as_u64).unwrap_or(0),
                    initializers as u64,
                    "{source}"
                );
                assert_eq!(cells, expected_reads, "{source}");
                reads += cells.len();
                let image: Image = serde_json::from_slice(&wire).unwrap();
                if let Some(mut expected) = projections {
                    assert!(entries.is_empty(), "{source}");
                    expected.sort_unstable_by_key(|r| r.0);
                    let actual: Vec<_> = image
                        .entries()
                        .map(|(pc, e)| match &e.nominal {
                            Some(n) => (
                                pc,
                                Some(n.owner),
                                n.columns.iter().map(ToString::to_string).collect(),
                            ),
                            None => (pc, None, vec![e.returns.to_string()]),
                        })
                        .collect();
                    assert_eq!(actual, expected, "{source}");
                    projected += actual.len();
                } else {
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
                }
                let linked = image.link().unwrap();
                for (entry, arg, depth, expected) in calls {
                    let actual = p.run(entry, arg.clone(), depth);
                    assert_eq!(
                        linked.run(entry, arg.clone(), depth),
                        actual,
                        "reloaded {entry}({arg}) at depth {depth}\n{source}"
                    );
                    assert_eq!(
                        actual.map(outcome),
                        expected,
                        "{entry}({arg}) at depth {depth}\n{source}"
                    );
                    if expected.is_some() {
                        callable += 1;
                    } else {
                        unavailable += 1;
                    }
                }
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
    println!("{reads} captured reads matched Lean");
    println!("{projected} entry signatures matched Lean for enum programs");
    println!("{callable} calls and {unavailable} unavailable entries matched Lean after startup");
    println!("{handler_count} stored handlers, {tokens} tokens matched Lean");
    println!("{instances} entries, {direct} direct calls, {switches} tag switches matched Lean");
    println!("union programs: {accepted} accepted, {rejected} rejected, {executions} observations");
}
