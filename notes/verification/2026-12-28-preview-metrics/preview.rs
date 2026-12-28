use std::{
    collections::HashSet,
    env, fs,
    io::{self, BufRead},
    path::{Path, PathBuf},
    sync::Arc,
};
use yu_core::yumark::{Fonts, Reveal, Session};

#[cfg(not(count))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[cfg(count)]
mod heap {
    include!(env!("ALLOCATOR_RS"));
    pub(super) fn reset() -> usize {
        let initial = LIVE.load(Relaxed);
        PEAK.store(initial, Relaxed);
        for n in [&ALLOCS, &REALLOCS, &BYTES] {
            n.store(0, Relaxed);
        }
        initial
    }
    pub(super) fn stats(initial: usize) -> [i64; 5] {
        [
            ALLOCS.load(Relaxed) as i64,
            REALLOCS.load(Relaxed) as i64,
            BYTES.load(Relaxed) as i64,
            PEAK.load(Relaxed) as i64 - initial as i64,
            LIVE.load(Relaxed) as i64 - initial as i64,
        ]
    }
}
fn sample<T>(phase: &str, work: impl FnOnce() -> T) -> T {
    #[cfg(count)]
    let initial = heap::reset();
    #[cfg(not(count))]
    let start = std::time::Instant::now();
    let result = std::hint::black_box(work());
    #[cfg(not(count))]
    let numbers = [start.elapsed().as_nanos()];
    #[cfg(count)]
    let numbers = heap::stats(initial);
    println!("{phase} {numbers:?}");
    result
}
fn main() {
    let mut paths = env::args_os().skip(1).map(PathBuf::from);
    let root = paths.next().unwrap();
    let output = paths.next().unwrap();
    let folder = paths.next().unwrap();
    let read = |name: &str| fs::read(folder.join(name)).unwrap();
    let original: Arc<str> = fs::read_to_string(root.join("main.yu")).unwrap().into();
    let title = original
        .lines()
        .find(|s| s.starts_with(r"\title: "))
        .unwrap();
    let start = original.find(title).unwrap();
    let edited: Arc<str> = original.replacen(title, &format!("{title}　改"), 1).into();
    let reveal = Reveal {
        file: "main.yu".into(),
        start,
        end: start + title.len(),
    };
    let mut files = vec![(PathBuf::from("main.yu"), Some(original.clone()))];
    let mut others = fs::read_dir(&root)
        .unwrap()
        .map(|x| x.unwrap().file_name())
        .collect::<Vec<_>>();
    others.sort();
    for name in others {
        if name != "main.yu"
            && matches!(
                Path::new(&name).extension().and_then(|s| s.to_str()),
                Some("yu" | "bib")
            )
        {
            let text = fs::read_to_string(root.join(&name)).unwrap();
            files.push((name.into(), Some(text.into())));
        }
    }
    let fonts = Fonts {
        math: read("latinmodern-math.otf"),
        regular: read("HaranoAjiMincho-Regular.otf"),
        bold: read("HaranoAjiGothic-Medium.otf"),
    };
    let capture = |session: &Session, revision: u64, pages| {
        let value = session
            .canvas(revision, 0..pages, None, &mut HashSet::new())
            .unwrap();
        fs::write(&output, serde_json::to_vec(&value).unwrap()).unwrap();
    };
    println!("ready");
    let mut session = None;
    let mut rev = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        if line == "open" {
            drop(session.take());
            let fonts = Fonts {
                math: fonts.math.clone(),
                regular: fonts.regular.clone(),
                bold: fonts.bold.clone(),
            };
            session = Some(sample("open", || {
                Session::new("main.yu", fonts, "").unwrap()
            }));
        } else {
            let s = session.as_mut().unwrap();
            rev += 1;
            let (change, target) = match line.as_str() {
                "first" => (files.clone(), None),
                "reveal" => (vec![], Some(&reveal)),
                "edit" => (
                    vec![(Path::new("main.yu").to_owned(), Some(edited.clone()))],
                    None,
                ),
                "undo" => (
                    vec![(Path::new("main.yu").to_owned(), Some(original.clone()))],
                    None,
                ),
                _ => panic!(),
            };
            let pages = sample(&line, || s.build(rev, change, false, target).unwrap().count);
            assert!(pages > 0);
            capture(s, rev, pages);
        }
        println!("done");
    }
}
