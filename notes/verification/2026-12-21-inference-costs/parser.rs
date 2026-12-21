use std::{sync::Arc, time::Instant};
#[global_allocator]
static ALLOC: mimalloc::MiMalloc = mimalloc::MiMalloc;

macro_rules! parser {
    ($engine:ident) => {{
        use std::hash::{DefaultHasher, Hash, Hasher};
        use $engine::*;
        let mut hash = DefaultHasher::new();
        let headers = ["lib/std/prelude.yu", "lib/std/testing.yu"].map(|p| {
            let source = std::fs::read_to_string(p).unwrap();
            source.hash(&mut hash);
            scan_header(source.into())
        });
        let sources = ["prelude", "std::testing"]
            .map(|name| SyntaxDependencyProvenance::new(name.into(), SourceRevision::UNTRACKED));
        let env = Arc::new(
            SyntaxEnvironment::from_imported_headers(
                SyntaxEnvironmentKey::from_fingerprint(hash.finish()),
                headers
                    .iter()
                    .enumerate()
                    .map(|(i, h)| (SyntaxDependencySlot::from_index(i).unwrap(), h)),
                sources.into(),
            )
            .unwrap(),
        );
        move |source: Arc<str>| {
            let header = Arc::new(scan_header(source.clone()));
            parse_file(source, header, env.clone())
        }
    }};
}

fn run() {
    let a = parser!(old);
    let b = parser!(new);
    let targets: Vec<_> = std::env::args().skip(1).collect();
    let paths = std::fs::read_to_string(std::env::var("CORPUS").unwrap()).unwrap();
    let read = |p: &str| -> Arc<str> { std::fs::read_to_string(p).unwrap().into() };
    for file in paths.lines().chain(targets.iter().map(String::as_str)) {
        let text = read(file);
        let before = a(text.clone());
        let after = b(text);
        assert_eq!(before.green(), after.green(), "{file}");
        assert_eq!(
            format!("{:?}", before.syntax_diagnostics()),
            format!("{:?}", after.syntax_diagnostics()),
            "{file}"
        );
        assert_eq!(
            format!("{:?}", before.try_structural_recoveries()),
            format!("{:?}", after.try_structural_recoveries()),
            "{file}"
        );
    }
    eprintln!(
        "matched {} + {} parses",
        paths.lines().count(),
        targets.len()
    );
    let inputs: Vec<_> = targets.iter().map(|p| read(p)).collect();
    println!("input\tbytes\tpair\told\tnew");
    for (name, files) in [
        ("ordinary", &inputs[..14]),
        ("example21", &inputs[14..15]),
        ("example22", &inputs[15..16]),
        ("article", &inputs[16..]),
    ] {
        let size: usize = files.iter().map(|s| s.len()).sum();
        for pair in 0..=3 {
            let mut ns = [0u128; 2];
            let mut measure = |i: usize| {
                for source in files {
                    let s = source.clone();
                    if i == 0 {
                        let start = Instant::now();
                        let parsed = std::hint::black_box(a(s));
                        ns[0] += start.elapsed().as_nanos();
                        drop(parsed);
                    } else {
                        let start = Instant::now();
                        let parsed = std::hint::black_box(b(s));
                        ns[1] += start.elapsed().as_nanos();
                        drop(parsed);
                    }
                }
            };
            for _ in 0..12 {
                if pair == 2 {
                    measure(1);
                    measure(0);
                } else {
                    measure(0);
                    measure(1);
                }
            }
            if pair > 0 {
                println!("{name}\t{size}\t{pair}\t{}\t{}", ns[0] / 12, ns[1] / 12);
            }
        }
    }
}
fn main() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}
