// Included after the existing Counting allocator. No result, script or
// strong reference to a cached object crosses the next check.
use yu_core::effect::nominal::syntax::script::cache_probe as cache;

fn live() -> u64 {
    LIVE.load(Relaxed)
}

fn main() {
    let lib = Prelude::standard().unwrap();
    let mut inputs: Vec<_> = env::args_os()
        .skip(1)
        .map(PathBuf::from)
        .map(|p| {
            let src: Arc<str> = fs::read_to_string(&p).unwrap().into();
            (p, src)
        })
        .collect();
    assert_eq!(inputs.len(), 43);
    inputs.push((
        "series.yu".into(),
        "use std::stats::series::*\nsay: rolling_mean 2 [1,3]\n".into(),
    ));
    let large: Arc<str> = format!("//{}\n{}", "x".repeat(1 << 20), inputs[0].1).into();
    inputs.push((inputs[0].0.clone(), large));
    let check = |i: usize| {
        let (p, s) = &inputs[i];
        drop(lib.check_at(s.clone(), Some(p), false).unwrap());
    };
    if env::var_os("WATCH").is_some() {
        println!("stage,saved,books,total,live");
        let show = |label: &str, w: &cache::Watch| {
            let [s, b, t, n] = w.alive();
            println!("{label},{s},{b},{t},{n}");
        };
        for (j, name) in [(0, "stats"), (2, "bioc")] {
            cache::clear();
            check(j);
            let w = cache::watch();
            show(&format!("{name}-initial"), &w);
            check(if j == 0 { 1 } else { 2 });
            show(&format!("{name}-repeat"), &w);
            check(if j == 0 { 2 } else { 0 });
            show(&format!("{name}-second"), &w);
            check(43);
            show(&format!("{name}-third"), &w);
            cache::clear();
            show(&format!("{name}-clear"), &w);
            check(j);
            let v = cache::watch();
            show(&format!("{name}-new"), &v);
            cache::release(0, live);
            show(&format!("{name}-release"), &v);
            cache::clear();
            show(&format!("{name}-end"), &v);
        }
        return;
    }
    println!(
        "phase,run,file,live,peak,heads,steps,visits,answers,root,heads2,steps2,visits2,answers2,root2,dropped,last_root"
    );
    let initial = live();
    let emit = |phase: &str, run: usize, file: i32, dropped: u64, root: u64| {
        let [[a, b, c, d, e], [f, g, h, i, j]] = cache::snapshot();
        let peak = PEAK.load(Relaxed) as i64 - initial as i64;
        let net = live() as i64 - initial as i64;
        println!(
            "{phase},{run},{file},{net},{peak},{a},{b},{c},{d},{e},{f},{g},{h},{i},{j},{dropped},{root}"
        );
        PEAK.store(live(), Relaxed);
    };
    let series = |phase, run, files: &[usize]| {
        for &i in files {
            check(i);
            emit(phase, run, i as i32, 0, 0);
        }
    };
    let release = |phase, run, slot| {
        let [before, during, after] = cache::release(slot, live);
        emit(phase, run, slot as i32, before - during, during - after);
    };
    let clear = |phase, run| {
        let before = live();
        cache::clear();
        emit(phase, run, -1, before - live(), 0);
    };
    emit("start", 0, -1, 0, 0);
    let files: [usize; 43] = std::array::from_fn(|i| i);
    for run in 0..2 {
        series("corpus", run, &files);
    }
    clear("reset", 0);
    for run in 0..5 {
        series("steady", run, &[0, 1, 2]);
    }
    for run in 0..3 {
        release("release", run, 0);
        release("release", run, 1);
        series("rebuild", run, &[0, 1, 2]);
    }
    clear("reset", 1);
    for run in 0..4 {
        series("rotate", run, &[0, 2, 43]);
    }
    clear("reset", 2);
    for (run, i) in [0, 44, 0].into_iter().enumerate() {
        series("pad", run, &[i, 1]);
        release("entry", run, 0);
        clear("reset", 3 + run);
    }
    emit("end", 0, -1, 0, 0);
}
