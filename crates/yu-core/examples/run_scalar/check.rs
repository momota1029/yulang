use serde::Deserialize;
use std::io::{self, BufRead};
use yu_core::{
    effect::nominal::syntax::{Cause, Prelude},
    mono::{
        Image, Outcome,
        direct::{CompileError, ModuleImage},
    },
    recursive,
};

#[derive(Deserialize)]
struct Case {
    source: String,
    image: Option<Image>,
    samples: Vec<(usize, Outcome)>,
}

pub(super) fn check(lib: &Prelude) {
    let mut counts = [0usize; 4];
    for (i, line) in io::stdin().lock().lines().enumerate() {
        let Case {
            source,
            image,
            samples,
        } = serde_json::from_str(&line.unwrap()).unwrap();
        let compiled = match (lib.compile_scalar(source.clone().into()), image) {
            (Ok(code), Some(expected)) => {
                assert_eq!(code.image(), &expected, "image {i}");
                counts[0] += 1;
                code
            }
            (Err(e), None)
                if matches!(
                    e.cause,
                    Cause::Recursive(recursive::Error::Client(CompileError::NoSolution))
                ) =>
            {
                counts[1] += 1;
                continue;
            }
            (Err(e), _) => panic!("unexpected diagnostic {e:?} at {i} in {source}"),
            _ => panic!("unexpected acceptance {i} in {source}"),
        };
        let bytes = serde_json::to_vec(&compiled.into_module()).unwrap();
        let reloaded: ModuleImage = serde_json::from_slice(&bytes).unwrap();
        let program = reloaded.link().unwrap();
        #[cfg(feature = "jit")]
        let native = program.jit().unwrap();
        for (depth, expected) in samples {
            assert_eq!(program.run(depth), expected, "VM {i} at depth {depth}");
            #[cfg(feature = "jit")]
            assert_eq!(native.run(depth), expected, "JIT {i} at depth {depth}");
            counts[match expected {
                Outcome::Timeout => 2,
                Outcome::Ok(_) => 3,
                Outcome::Stuck => panic!("invalid source case {i}"),
            }] += 1;
        }
    }
    assert!(counts.iter().all(|n| *n > 0));
    let [images, rejected, timeouts, values] = counts;
    println!(
        "scalar modules: {images} images, {rejected} rejections, {timeouts} timeouts, {values} values matched Lean"
    );
}
