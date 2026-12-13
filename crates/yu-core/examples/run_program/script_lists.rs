//! Check ordinary script execution against Lean's search observations.
use super::{Prelude, io};
use serde::Deserialize;
use std::io::BufRead;

#[derive(Deserialize)]
struct Case {
    source: String,
    writes: Vec<u32>,
    answers: Vec<u32>,
}

pub fn check(lib: &Prelude, count: usize) -> Result<(), String> {
    let (mut cases, mut writes, mut answers) = (0, 0, 0);
    for line in io::stdin().lock().lines() {
        let line = line.map_err(|e| e.to_string())?;
        let case: Case = serde_json::from_str(&line).map_err(|e| e.to_string())?;
        let script = lib
            .compile_script(case.source.as_str().into())
            .map_err(|e| format!("{}\n{e:?}", case.source))?;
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
    println!("{cases} search programs, {writes} writes, {answers} answers matched Lean");
    Ok(())
}
