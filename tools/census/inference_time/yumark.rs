//! Run increasing document sizes in one Linux process per representation.
//! Measure inspect_at and run separately. Check the entire result each time.
use serde_json::json;
use std::{env, fs, io::Write, path::Path, sync::Arc, time::Instant};
use yu_core::{census_probe, effect::nominal::syntax::Prelude};

fn peak_kib() -> usize {
    fs::read_to_string("/proc/self/status")
        .unwrap()
        .lines()
        .find_map(|line| line.strip_prefix("VmHWM:"))
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

fn measure(file: &Path, max_kib: usize, max_seconds: u64) -> bool {
    let leaves: usize = file.file_stem().unwrap().to_str().unwrap().parse().unwrap();
    let source: Arc<str> = fs::read_to_string(file).unwrap().into();
    let html: String = (0..leaves).map(|i| format!("<p>{i}</p>")).collect();
    let md: String = (0..leaves).map(|i| i.to_string()).collect();
    let expected = format!("(\"{html}\", \"{md}\")");
    let mut schema = None;
    for round in 0..=3 {
        let prelude = Prelude::standard().unwrap();
        let start = Instant::now();
        census_probe::start();
        let result = prelude.inspect_at(source.clone(), Some(file));
        let stats = census_probe::stop();
        let inspect = start.elapsed();
        let (script, types) = match result {
            Ok(checked) => checked,
            Err(e) => {
                println!(
                    "{}",
                    json!({"leaves":leaves,"error":format!("{:?} {:?}",e.range,e.cause)})
                );
                return false;
            }
        };
        let [(name, ty)] = types.as_slice() else {
            panic!("expected one public document")
        };
        assert_eq!(name, "doc");
        assert_eq!(schema.get_or_insert_with(|| ty.clone()), ty);
        let type_chars = ty
            .as_ref()
            .filter(|t| !t.is_empty() && !t.contains('…'))
            .map_or(0, |t| t.chars().count());
        let mut output = Vec::new();
        let start = Instant::now();
        let roots = script.run(&mut output, 65_536).unwrap();
        let run_ns = start.elapsed().as_nanos();
        assert!(output.is_empty() && roots.len() == 1 && roots[0] == expected);
        let peak = peak_kib();
        println!(
            "{}",
            json!({"leaves":leaves, "round":round, "bytes":source.len(),
            "type_chars":type_chars, "words":script.control_words(),
            "inspect_ns":inspect.as_nanos(), "run_ns":run_ns, "peak_kib":peak, "stats":stats})
        );
        std::io::stdout().flush().unwrap();
        if peak >= max_kib || inspect.as_secs() >= max_seconds {
            return false;
        }
    }
    true
}

fn main() {
    let mut args = env::args().skip(1);
    let max_kib = args.next().unwrap().parse().unwrap();
    let max_seconds = args.next().unwrap().parse().unwrap();
    for file in args {
        if !measure(Path::new(&file), max_kib, max_seconds) {
            break;
        }
    }
}
