//! One receiver role, n implementations and n calls. Check the entire
//! output, so selecting a different implementation cannot improve timing.
use std::{fmt::Write, sync::Arc, time::Instant};
use yu_core::effect::nominal::syntax::Prelude;

fn document(n: usize) -> (Arc<str>, String) {
    let mut source = String::from("role Render 'a:\n    our a.render: int -> int\n");
    for i in 0..n {
        writeln!(
            source,
            "struct tag{i} {{x:int}} with:\n    impl Render:\n        our t.render v = v + {i}"
        )
        .unwrap();
    }
    let mut expected = Vec::new();
    source.push('[');
    for i in (0..n).rev() {
        write!(source, "(tag{i} {{x:0}}).render 1,").unwrap();
        expected.push((i + 1).to_string());
    }
    source.push_str("]\n");
    (source.into(), format!("[{}]", expected.join(", ")))
}

fn main() {
    println!("implementations,bytes,round,inspect_ns,run_ns");
    for n in [128, 512, 2048] {
        let (src, expected) = document(n);
        for round in 0..=3 {
            let prelude = Prelude::standard().unwrap();
            let start = Instant::now();
            let (program, types) = prelude.inspect_script(src.clone()).unwrap();
            let inspect = start.elapsed().as_nanos();
            assert!(types.is_empty());
            let mut trace = Vec::new();
            let start = Instant::now();
            let roots = program.run(&mut trace, 65536).unwrap();
            let run = start.elapsed().as_nanos();
            assert!(trace.is_empty());
            assert_eq!(roots.as_slice(), std::slice::from_ref(&expected));
            println!("{n},{},{round},{inspect},{run}", src.len());
        }
    }
}
