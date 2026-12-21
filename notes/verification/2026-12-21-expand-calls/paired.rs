use std::{path::PathBuf, sync::Arc, time::Instant};
#[global_allocator]
static ALLOC: mimalloc::MiMalloc = mimalloc::MiMalloc;
// Linux x86_64, CLOCK_THREAD_CPUTIME_ID.
#[repr(C)]
struct Timespec {
    tv_sec: i64,
    tv_nsec: i64,
}
unsafe extern "C" {
    fn clock_gettime(clock: i32, t: *mut Timespec) -> i32;
}
fn cpu() -> u64 {
    let mut ts = Timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    assert_eq!(unsafe { clock_gettime(3, &mut ts) }, 0);
    ts.tv_sec as u64 * 1_000_000_000 + ts.tv_nsec as u64
}
type Input = (PathBuf, Arc<str>);
fn read(p: &str) -> Input {
    (p.into(), std::fs::read_to_string(p).unwrap().into())
}
macro_rules! compile {
    ($lib:ident, $inputs:expr, $run:expr) => {{
        let (mut ns, mut wall, mut words) = (0, 0, 0);
        let mut checks = Vec::new();
        for (path, src) in $inputs {
            let text = src.clone();
            let mut out = Vec::new();
            let start = Instant::now();
            let t = cpu();
            let roots = $lib
                .run_entry(text, Some(path), true, |s, _| {
                    ns += cpu() - t;
                    wall += start.elapsed().as_nanos();
                    words += s.control_words();
                    if $run {
                        s.run(&mut out, 65536)
                    } else {
                        Ok(vec![])
                    }
                })
                .unwrap_or_else(|e| panic!("{} {e:?}", path.display()));
            checks.push((out, roots));
        }
        (ns, wall, words, checks)
    }};
}
fn run() {
    let old = old::effect::nominal::syntax::Prelude::standard().unwrap();
    let new = new::effect::nominal::syntax::Prelude::standard().unwrap();
    if let Ok(list) = std::env::var("CORPUS") {
        let mut ok = 0;
        let mut errors = 0;
        for file in std::fs::read_to_string(list).unwrap().lines() {
            let (path, text) = read(file);
            let before = old
                .inspect_at(text.clone(), Some(&path))
                .map(|(_, ty)| ty)
                .map_err(|e| format!("{e:?}"));
            let after = new
                .inspect_at(text, Some(&path))
                .map(|(_, ty)| ty)
                .map_err(|e| format!("{e:?}"));
            assert_eq!(before, after, "{file}");
            if before.is_ok() { ok += 1 } else { errors += 1 }
        }
        eprintln!("matched {ok} successes, {errors} diagnostics");
        return;
    }
    let small: Vec<_> = std::env::args().skip(1).map(|p| read(&p)).collect();
    assert_eq!(small.len(), 14);
    let mut fold =
        String::from("my sum (x: int) =\n    my add a i = a+x+i\n    (0..<4).fold 0 add\n");
    let mut method = String::new();
    let mut record = String::from(
        "struct badge {family:str,name:str,level:int}\nmy make family name = badge {family:family,name:name,level:1}\n",
    );
    let mut unique = record.clone();
    for i in 0..256 {
        fold.push_str(&format!("sum ({i}+1)\n"));
        method.push_str(&format!(
            r#"" item{i} ".trim.starts_with "item"
"#
        ));
        record.push_str("(make \"a\" \"b\").level\n");
        unique.push_str(&format!("(make \"a\" \"b{i}\").level\n"));
    }
    println!("input\tbytes\tpair\told_cpu\tnew_cpu\told_wall\tnew_wall\told_words\tnew_words");
    for (name, inputs) in [
        ("ordinary", small),
        ("example21", vec![read("examples/21_streaming_fit.yu")]),
        ("example22", vec![read("examples/22_variable_fit.yu")]),
        ("article", vec![read("examples/yumark_article/main.yu")]),
        ("fold", vec![("fold.yu".into(), fold.into())]),
        ("method", vec![("method.yu".into(), method.into())]),
        ("record", vec![("record.yu".into(), record.into())]),
        ("unique", vec![("unique.yu".into(), unique.into())]),
    ] {
        let bytes: usize = inputs.iter().map(|(_, s)| s.len()).sum();
        let execute = std::env::var_os("EXECUTE").is_some();
        for pair in 0..=if execute { 0 } else { 5 } {
            let before = || compile!(old, &inputs, execute && name != "article");
            let after = || compile!(new, &inputs, execute && name != "article");
            let (a, b) = if pair % 2 == 0 {
                let b = after();
                (before(), b)
            } else {
                (before(), after())
            };
            assert_eq!(a.3, b.3, "{name}");
            if pair > 0 || execute {
                println!(
                    "{name}\t{bytes}\t{pair}\t{}\t{}\t{}\t{}\t{}\t{}",
                    a.0, b.0, a.1, b.1, a.2, b.2
                );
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
