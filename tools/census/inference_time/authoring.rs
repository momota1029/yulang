//! A fresh compiler per manuscript and byte-for-byte output outside the timers.
#[cfg(paired)]
extern crate previous;
extern crate yu_core;
#[path = "../../../crates/yu-core/native/allocator.rs"]
mod allocator;
#[allow(dead_code)]
#[path = "../../../crates/yu-core/examples/math_pdf/measure.rs"]
mod measure;
#[path = "../../../crates/yu-core/examples/math_pdf/texts.rs"]
mod texts;

use std::{
    collections::{BTreeSet, HashMap},
    env, fs,
    io::{self, Write},
    path::{Path, PathBuf},
    sync::Arc,
    time::Instant,
};
type Files = HashMap<PathBuf, Arc<str>>;

fn main() {
    let mut args = env::args().skip(1);
    let output = args.next().unwrap();
    let symbols = args.next().unwrap();
    let math = fs::read(args.next().unwrap()).unwrap();
    let bodies = [
        fs::read(args.next().unwrap()).unwrap(),
        fs::read(args.next().unwrap()).unwrap(),
    ];
    let scripts = args
        .map(|file| {
            let text: Arc<str> = fs::read_to_string(&file).unwrap().into();
            (file, text)
        })
        .collect::<Vec<_>>();
    assert_eq!(scripts.len(), 40);
    let table = measure::table(&math, &symbols, true).unwrap();
    let mut metrics = vec!["--flow".to_owned(), symbols];
    metrics.extend(table.values().map(|n| n.to_string()));
    let current = yu_core::effect::nominal::syntax::Prelude::standard().unwrap();
    #[cfg(paired)]
    let baseline = previous::effect::nominal::syntax::Prelude::standard().unwrap();
    let template = fs::read_to_string("notes/verification/yumark-math-script.yu").unwrap();
    let (header, _) = template.split_once("\n...\n").unwrap();
    let row = "$$x^2+1$$\n\n";
    let formulas = ["x", "y", "x"].map(|x| {
        let text = format!(
            "{header}\n...\n{}{}{}",
            row.repeat(50),
            row.replace('x', x),
            row.repeat(49)
        );
        Files::from([("main.yu".into(), text.into())])
    });
    let parent: Arc<str> = fs::read_to_string("examples/yumark_packages/main.yu")
        .unwrap()
        .into();
    let chapter = fs::read_to_string("examples/yumark_packages/method.yu").unwrap();
    let book = ["sqrt(3^2+4^2)", "sqrt(4^2+3^2)", "sqrt(3^2+4^2)"].map(|x| {
        Files::from([
            ("main.yu".into(), parent.clone()),
            (
                "method.yu".into(),
                chapter.replace("sqrt(3^2+4^2)", x).into(),
            ),
        ])
    });
    // Generate the same loop for both core versions. Fonts, input strings
    // and the allocator are shared. Every round gets fresh sessions.
    macro_rules! round {
        ($core:ident, $lib:ident) => {{
            use $core::effect::nominal::syntax::script::{Host, ManuscriptSession};
            let mut check = Vec::new();
            let mut total = 0;
            for (file, text) in &scripts {
                let start = Instant::now();
                let script = $lib
                    .compile_at(text.clone(), Some(Path::new(file)), false)
                    .unwrap();
                total += start.elapsed().as_nanos();
                writeln!(check, "{file} {}", script.control_words()).unwrap();
            }
            let mut times = vec![total];
            for cases in [&formulas, &book] {
                let root = Path::new("main.yu");
                let mut session = ManuscriptSession::new(root, "paper", "site");
                let mut initial = Vec::new();
                for (i, files) in cases.iter().enumerate() {
                    let mut literals = BTreeSet::new();
                    let start = Instant::now();
                    let (script, reused) = session
                        .compile_with_sources(files[root].clone(), files, |s| {
                            literals.insert(s.to_owned());
                        })
                        .unwrap();
                    times.push(start.elapsed().as_nanos());
                    assert_eq!(reused, i != 0);
                    let mut args = metrics.clone();
                    let _texts = texts::Texts::prepare(
                        bodies.iter().map(Vec::as_slice),
                        &mut args,
                        literals,
                    );
                    let mut stream = Vec::new();
                    let start = Instant::now();
                    let roots = script
                        .run_with_args(&mut stream, 65536, Host::Native, &args)
                        .unwrap();
                    times.push(start.elapsed().as_nanos());
                    if i == 0 {
                        initial = stream.clone()
                    } else {
                        assert_eq!(initial == stream, i == 2);
                    }
                    writeln!(check, "{:?} {}", roots, stream.len()).unwrap();
                    check.extend_from_slice(&stream);
                }
            }
            (times, check)
        }};
    }
    println!("ready");
    for line in io::stdin().lines() {
        let (times, check) = match line.unwrap().as_str() {
            #[cfg(paired)]
            "previous" => round!(previous, baseline),
            "round" => round!(yu_core, current),
            _ => panic!("unknown version"),
        };
        fs::write(&output, &check).unwrap();
        println!("{times:?}");
        io::stdout().flush().unwrap();
    }
}
