//! Check ordinary script execution against Lean's search observations.
use super::{Prelude, io};
use serde::Deserialize;
use std::io::BufRead;
use yu_core::effect::nominal::syntax::Cause;

#[derive(Deserialize)]
struct Case {
    source: String,
    #[serde(default)]
    reject: bool,
    writes: Vec<u32>,
    answers: Vec<u32>,
}

pub fn check(lib: &Prelude, count: usize) -> Result<(), String> {
    check_with_rejections(lib, count, 0)
}

pub fn check_with_rejections(lib: &Prelude, count: usize, rejected: usize) -> Result<(), String> {
    compare(lib, count, rejected, |cause| {
        matches!(cause, Cause::InconsistentTypes)
    })
}

pub fn families(lib: &Prelude) -> Result<(), String> {
    use yu_core::recursive::branch::Error;
    compare(lib, 16, 240, |cause| {
        matches!(cause, Cause::Branch(Error::Inconsistent))
    })
}

pub fn origins(lib: &Prelude, count: usize) -> Result<(), String> {
    compare(lib, count, count, |cause| {
        matches!(cause, Cause::Unhandled(_))
    })
}

fn compare(
    lib: &Prelude,
    count: usize,
    rejected: usize,
    expected: impl Fn(&Cause) -> bool,
) -> Result<(), String> {
    let mut failures = 0;
    let (mut cases, mut writes, mut answers) = (0, 0, 0);
    for line in io::stdin().lock().lines() {
        let line = line.map_err(|e| e.to_string())?;
        let case: Case = serde_json::from_str(&line).map_err(|e| e.to_string())?;
        let script = match lib.compile_script(case.source.as_str().into()) {
            Err(e) if case.reject && expected(&e.cause) => {
                failures += 1;
                continue;
            }
            Err(e) => return Err(format!("{}\n{e:?}", case.source)),
            Ok(_) if case.reject => return Err(format!("expected rejection\n{}", case.source)),
            Ok(script) => script,
        };
        let mut stdout = Vec::new();
        let roots = script
            .run(&mut stdout, 32)
            .map_err(|e| format!("{}\n{e:?}", case.source))?;
        let expected = case
            .writes
            .iter()
            .map(|x| format!("{x}\n"))
            .collect::<String>();
        let total = case.answers.iter().sum::<u32>();
        let want = [
            format!("{:?}", case.answers),
            "()".to_owned(),
            total.to_string(),
        ];
        if roots != want || stdout != expected.as_bytes() {
            return Err(format!(
                "{}\nexpected {want:?} {expected:?}, got {roots:?} {:?}",
                case.source,
                String::from_utf8_lossy(&stdout)
            ));
        }
        cases += 1;
        writes += case.writes.len();
        answers += case.answers.len();
    }
    if cases != count {
        return Err(format!("expected {count} search programs, got {cases}"));
    }
    if failures != rejected {
        return Err(format!("expected {rejected} type errors, got {failures}"));
    }
    println!(
        "{cases} programs, {failures} rejected, {writes} writes, {answers} answers matched Lean"
    );
    Ok(())
}
