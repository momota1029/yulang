//! Parse resident inputs with the operators from the standard headers.
use std::{env, fs, hint::black_box, sync::Arc, time::Instant};
use yu_syntax::{
    SourceRevision, SyntaxDependencyProvenance, SyntaxDependencySlot, SyntaxEnvironment,
    SyntaxEnvironmentKey, parse_file, scan_header,
};

fn main() {
    let mut args = env::args().skip(1);
    let repeats = args.next().unwrap().parse::<usize>().unwrap();
    let labels = ["prelude", "testing"];
    let headers = labels.map(|name| {
        scan_header(
            fs::read_to_string(format!("lib/std/{name}.yu"))
                .unwrap()
                .into(),
        )
    });
    let sources =
        labels.map(|name| SyntaxDependencyProvenance::new(name.into(), SourceRevision::UNTRACKED));
    let syntax = Arc::new(
        SyntaxEnvironment::from_imported_headers(
            SyntaxEnvironmentKey::from_fingerprint(1),
            headers
                .iter()
                .enumerate()
                .map(|(i, h)| (SyntaxDependencySlot::from_index(i).unwrap(), h)),
            sources.into(),
        )
        .unwrap(),
    );
    for path in args {
        let input: Arc<str> = fs::read_to_string(&path).unwrap().into();
        let parse = || {
            let h = Arc::new(scan_header(input.clone()));
            parse_file(input.clone(), h, syntax.clone())
        };
        let parsed = parse();
        let root = parsed.source_root();
        assert_eq!(root.syntax().text().to_string(), &*input, "{path}");
        if repeats == 0 {
            println!("{path}\t{:?}", parsed.header());
            println!("{:#?}", root.syntax());
            println!(
                "{:?}\n{:?}",
                parsed.syntax_diagnostics(),
                parsed.structural_recoveries()
            );
        } else {
            let errors = parsed.syntax_diagnostics().unwrap().len();
            drop((root, parsed));
            let start = Instant::now();
            for _ in 0..repeats {
                drop(black_box(parse()));
            }
            println!(
                "{path}\t{}\t{errors}\t{repeats}\t{}",
                input.len(),
                start.elapsed().as_nanos()
            );
        }
    }
}
