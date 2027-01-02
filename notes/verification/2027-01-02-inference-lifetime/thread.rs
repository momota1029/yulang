// Use the same four inputs on two fresh, strictly sequential driver threads.
// Construct Prelude and retain all sources outside the two workers.
use yu_core::effect::nominal::syntax::script::cache_probe as cache;

fn main() {
    let lib = Prelude::standard().unwrap();
    let mut inputs: Vec<_> = env::args_os()
        .skip(1)
        .take(3)
        .map(PathBuf::from)
        .map(|p| {
            let text: Arc<str> = fs::read_to_string(&p).unwrap().into();
            (p, text)
        })
        .collect();
    inputs.push((
        "series.yu".into(),
        "use std::stats::series::*\nsay: rolling_mean 2 [1,3]\n".into(),
    ));
    println!("thread,phase,round,file,live");
    let base = LIVE.load(Relaxed);
    let emit = |j: usize, phase: &str, round: usize, file: i32| {
        let net = LIVE.load(Relaxed) as i64 - base as i64;
        println!("{j},{phase},{round},{file},{net}");
    };
    for j in 0..2 {
        emit(j, "before", 0, -1);
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(32 << 20)
                .spawn_scoped(s, || {
                    emit(j, "start", 0, -1);
                    for (phase, rounds, files) in [
                        ("steady", 3, [0, 1, 2]),
                        ("rotate", 2, [0, 2, 3]),
                        ("return", 2, [0, 1, 2]),
                    ] {
                        for round in 0..rounds {
                            for file in files {
                                let (path, src) = &inputs[file];
                                drop(lib.check_at(src.clone(), Some(path), false).unwrap());
                                emit(j, phase, round, if file == 3 { 43 } else { file as i32 });
                            }
                        }
                    }
                    cache::clear();
                    emit(j, "clear", 0, -1);
                })
                .unwrap()
                .join()
                .unwrap();
        });
        emit(j, "joined", 0, -1);
    }
}
