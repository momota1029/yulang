use std::{
    fmt::Write,
    io::{self, BufRead},
    sync::Arc,
    time::Instant,
};
use yu_core::effect::nominal::syntax::script::Incremental;

fn main() {
    let mut base = String::from("our leaf x = 1\n");
    for i in 0..1023 {
        writeln!(base, "our f{i} x = leaf x").unwrap();
    }
    base.push_str("say (f1022 0)");
    let at = base.find("our f512 ").unwrap();
    let source: Arc<str> = base.into();
    let first = "our extra y = false\n";
    let second = "our another y = true\n";
    let mut expected = source.to_string();
    expected.insert_str(at, first);
    expected.insert_str(0, second);
    for line in io::stdin().lock().lines() {
        let id = line.unwrap();
        let mut s = Incremental::default();
        let start = Instant::now();
        let original = s.inspect_script(source.clone()).unwrap();
        let open = start.elapsed().as_nanos();
        drop(original);
        let start = Instant::now();
        let edited = s.inspect_edit(at..at, first).unwrap();
        assert_eq!(std::hint::black_box(edited.0.schemes()).len(), 1025);
        let edit = start.elapsed().as_nanos();
        drop(edited);
        let a = s.stats();
        let start = Instant::now();
        let (image, _) = s.inspect_edit(0..0, second).unwrap();
        assert_eq!(std::hint::black_box(image.schemes()).len(), 1026);
        let follow = start.elapsed().as_nanos();
        let b = s.stats();
        for (stats, n) in [(a, 1024), (b, 1025)] {
            assert!(stats.reused_syntax);
            assert_eq!((stats.solved, stats.reused, stats.reused_names), (1, n, n));
        }
        assert!(s.matches_source(&expected));
        let mut output = Vec::new();
        image.run(&mut output, 512).unwrap();
        assert_eq!(output, b"1\n");
        println!("{id} {open} {edit} {follow}");
    }
}
