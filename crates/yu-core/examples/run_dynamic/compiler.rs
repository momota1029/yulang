use super::{Call, Deserialize, Exit, Value, runtime};
use std::io::{self, BufRead};
use yu_core::{
    effect::nominal::syntax::{Cause, Prelude},
    interval::{Problem, Term},
    mono::{Image, Scalar},
};

pub(super) fn emit(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut types = || {
        let text = args
            .next()
            .ok_or("expected comma separated input types or -")?;
        if text == "-" {
            return Ok(Vec::new());
        }
        text.split(',')
            .map(|t| match t {
                "int" => Ok(Scalar::Int),
                "bool" => Ok(Scalar::Bool),
                _ => Err("expected int or bool"),
            })
            .collect::<Result<Vec<_>, _>>()
    };
    let params = types()?;
    let extra = types()?;
    if args.next().is_some() {
        return Err("extra command arguments".into());
    }
    let src = io::read_to_string(io::stdin().lock()).map_err(|e| e.to_string())?;
    let compiled = Prelude::standard()
        .and_then(|lib| lib.case_function(src.into()))
        .and_then(|f| f.specialize(&params, &extra, Term::Any, Problem::default()))
        .map_err(|e| format!("{e:?}"))?;
    println!(
        "{}",
        serde_json::to_string(&compiled.image).map_err(|e| e.to_string())?
    );
    Ok(())
}

#[derive(Deserialize)]
struct Case {
    source: String,
    owner: usize,
    params: Vec<Scalar>,
    args: Vec<Scalar>,
    target: Term,
    image: Option<Image>,
    calls: Vec<Sample>,
}

#[derive(Deserialize)]
struct Sample {
    #[serde(flatten)]
    call: Call,
    expected: Expected,
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
enum Expected {
    Return(Value),
    Abort(String),
    Invalid,
}

fn classify(result: runtime::ResultValue) -> Expected {
    match result {
        Ok(Exit::Return(v)) => Expected::Return(v),
        Ok(Exit::Abort(msg)) => Expected::Abort(msg.to_string()),
        Err(runtime::Error::Machine(e)) => panic!("invalid machine result {e:?}"),
        Err(_) => Expected::Invalid,
    }
}

// The oracle and compiler allocate nominal IDs independently. Swap the two
// IDs so even an invalid call whose owner equals the compiled ID stays invalid.
fn rename_owner(owner: usize, model: usize, source: usize) -> usize {
    if owner == model {
        source
    } else if owner == source {
        model
    } else {
        owner
    }
}

/// Compare the complete scalar group with Lean, then call the same
/// reloaded instance repeatedly. Wrong frame shapes must be rejected.
pub(super) fn check() -> Result<(), String> {
    let mut counts = [0usize; 5];
    let lib = Prelude::standard().unwrap();
    for (i, line) in io::stdin().lock().lines().enumerate() {
        let case: Case = serde_json::from_str(&line.unwrap()).unwrap();
        let f = lib.case_function(case.source.into()).unwrap();
        let result = f.specialize(&case.params, &case.args, case.target, Problem::default());
        let compiled = match (result, case.image) {
            (Ok(p), Some(expected)) => {
                assert_eq!(p.image.code, expected, "image {i}");
                counts[0] += 1;
                p
            }
            (Err(e), None) if e.cause == Cause::InconsistentTypes => {
                counts[1] += 1;
                continue;
            }
            (Err(e), _) => panic!("unexpected diagnostic {e:?} at {i}"),
            _ => panic!("unexpected acceptance at {i}"),
        };
        let owner = f.key("left").expect("choice::left in the source").owner;
        assert_eq!(compiled.image.owner, owner, "image owner {i}");
        let bytes = serde_json::to_vec(&compiled.image).unwrap();
        let image: runtime::Image = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(image, compiled.image);
        let program = image.link().unwrap();
        #[cfg(feature = "jit")]
        let jit = program.jit().unwrap();
        for Sample { call, expected } in case.calls {
            let mut key = call.key();
            key.owner = rename_owner(key.owner, case.owner, owner);
            let v = call.payload.as_ref();
            assert_eq!(
                classify(program.run(key, v, &call.args)),
                expected,
                "VM {i}"
            );
            #[cfg(feature = "jit")]
            assert_eq!(classify(jit.run(key, v, &call.args)), expected, "JIT {i}");
            counts[match expected {
                Expected::Return(_) => 2,
                Expected::Abort(_) => 3,
                Expected::Invalid => 4,
            }] += 1;
        }
    }
    assert!(counts.iter().all(|n| *n > 0));
    let [accepted, rejected, values, stops, invalid] = counts;
    println!(
        "dynamic enum functions: {accepted} images, {rejected} rejections, {values} values, {stops} aborts, {invalid} invalid calls matched Lean"
    );
    Ok(())
}

#[test]
fn owner_renaming_preserves_wrong_enum_calls() {
    for model in 0..5 {
        for source in 0..5 {
            for owner in 0..5 {
                let mapped = rename_owner(owner, model, source);
                assert_eq!(mapped == source, owner == model);
                assert_eq!(rename_owner(mapped, model, source), owner);
            }
        }
    }
}
