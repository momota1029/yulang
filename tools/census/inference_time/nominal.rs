//! Compile with the additional evidence counters from yumark_build.py.
//! Each method projects one child with an inferred nominal result cap.
use serde_json::json;
use std::{fmt::Write, sync::Arc, time::Instant};
use yu_core::{census_probe, effect::nominal::syntax::Prelude};

fn input(depth: usize) -> Arc<str> {
    let mut s = String::from(
        "struct tag {text:str}
struct token {v:str}
struct wrap 'a {x:'a}
role Render 'self 'key:
    type out
    our self.render: 'key -> out
impl Render token int:
    type out=tag
    our t.render _ = tag {text:t.v}
impl Render (wrap 'a) int:
    type out=tag
    our t.render n = t.x.render n
my n0 = token {v:\"yes\"}\n",
    );
    for i in 0..depth {
        writeln!(s, "my n{} = wrap {{x:n{i}}}", i + 1).unwrap();
    }
    writeln!(s, "(n{depth}.render 1).text").unwrap();
    s.into()
}

fn main() {
    for depth in [16, 32, 64, 128, 256] {
        let source = input(depth);
        for round in 0..=3 {
            let prelude = Prelude::standard().unwrap();
            let start = Instant::now();
            census_probe::start();
            let checked = prelude.inspect_script(source.clone());
            let stats = census_probe::stop();
            let ns = start.elapsed().as_nanos();
            let mut row = json!({"depth":depth, "round":round, "inspect_ns":ns, "stats":stats});
            match checked {
                Ok((program, types)) => {
                    assert!(types.is_empty());
                    let mut trace = Vec::new();
                    let start = Instant::now();
                    let results = program.run(&mut trace, 65536).unwrap();
                    row["run_ns"] = json!(start.elapsed().as_nanos());
                    assert!(trace.is_empty());
                    assert_eq!(results, ["\"yes\""]);
                }
                Err(e) => {
                    assert_eq!(round, 0, "inconsistent result");
                    row["error"] = json!(format!("{:?}", e.cause));
                    println!("{row}");
                    break;
                }
            }
            println!("{row}");
        }
    }
}
