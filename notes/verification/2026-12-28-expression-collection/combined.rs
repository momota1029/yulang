//! Compile the same input with two release libraries in a single Linux process.
use std::{collections::BTreeSet, fs, mem::MaybeUninit, path::PathBuf, sync::Arc, time::Instant};

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn usage() -> libc::rusage {
    let mut out = MaybeUninit::uninit();
    // SAFETY: getrusage initializes the writable rusage on success.
    unsafe {
        assert_eq!(libc::getrusage(libc::RUSAGE_SELF, out.as_mut_ptr()), 0);
        out.assume_init()
    }
}

fn micros(t: libc::timeval) -> i64 {
    t.tv_sec * 1_000_000 + t.tv_usec
}

fn main() {
    let old = before::effect::nominal::syntax::Prelude::standard().unwrap();
    let new = stages::effect::nominal::syntax::Prelude::standard().unwrap();
    println!("task,trial,version,compile_ns,user_us,system_us,minflt,majflt,nivcsw,words,literals");
    for task in ["paths", "graphics"] {
        let source = PathBuf::from(format!("examples/yumark_{task}/main.yu"));
        let text: Arc<str> = fs::read_to_string(&source).unwrap().into();
        let mut expected = None;
        for trial in 0..=24 {
            for after in [trial % 2 == 0, trial % 2 != 0] {
                let mut literals = BTreeSet::new();
                // Each library defines its own Script. End timing before
                // inspecting or dropping the image, for both variants.
                macro_rules! timed {
                    ($lib:ident) => {{
                        let start = usage();
                        let timer = Instant::now();
                        let script = $lib
                            .compile_with_math_literals(
                                text.clone(),
                                &source,
                                "paper",
                                "site",
                                |s| {
                                    literals.insert(s.to_owned());
                                },
                            )
                            .unwrap();
                        let ns = timer.elapsed().as_nanos();
                        let end = usage();
                        (start, end, ns, script.control_words())
                    }};
                }
                let (start, end, ns, words) = if after { timed!(new) } else { timed!(old) };
                let version = if after { "stages" } else { "before" };
                let user = micros(end.ru_utime) - micros(start.ru_utime);
                let system = micros(end.ru_stime) - micros(start.ru_stime);
                let minor = end.ru_minflt - start.ru_minflt;
                let major = end.ru_majflt - start.ru_majflt;
                let preempt = end.ru_nivcsw - start.ru_nivcsw;
                println!(
                    "{task},{trial},{version},{ns},{user},{system},{minor},{major},{preempt},{words},{}",
                    literals.len()
                );
                let result = (words, literals);
                if let Some(ref prior) = expected {
                    assert_eq!(prior, &result);
                } else {
                    expected = Some(result);
                }
            }
        }
    }
}
