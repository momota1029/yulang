use std::fmt::Write;
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{EditError, Incremental},
};

// Carry live uses across changes to the number of decimal digits in a
// statement position. Verify membership and output separately from the
// internal key spelling checked by the file_names unit test.
fn main() {
    let lib = Prelude::standard().unwrap();
    let mut src = "say (fin 0)\n".to_owned();
    for i in 1..=999 {
        let header = if i % 3 == 0 { "my" } else { "our" };
        writeln!(src, "{header} café{i} x = {i}").unwrap();
    }
    src.push_str("our fin x = café999 x\nsay (café9 0)\nsay (café99 0)\nsay (fin 0)");
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    let mut stored = Vec::new();
    let mut reused = 0;
    for (n, marker) in [
        "say (fin",
        "our café500 ",
        "my café999 ",
        "",
        "our fin ",
        "say (café9 ",
        "say (fin",
    ]
    .iter()
    .enumerate()
    {
        let at = if marker.is_empty() {
            src.len()
        } else {
            src.find(marker).unwrap()
        };
        let header = if n % 2 == 0 { "our" } else { "my" };
        let line = |body| {
            let binding = format!("{header} ajout{n} y = {body}");
            if at == src.len() {
                format!("\n()\n{binding}")
            } else {
                format!("{binding}\n")
            }
        };
        let bad = line("missing y");
        let mut broken = src.clone();
        broken.insert_str(at, &bad);
        let expected = lib.inspect_script(broken.into()).err().unwrap();
        assert_eq!(
            s.inspect_edit(at..at, &bad).err(),
            Some(EditError::Compile(expected))
        );
        assert!(s.matches_source(&src));
        let extra = line(if n % 2 == 0 { "y" } else { "false" });
        let (image, report) = s.inspect_edit(at..at, &extra).unwrap();
        src.insert_str(at, &extra);
        let stats = s.stats();
        assert_eq!(
            (stats.solved, stats.reused, stats.shared_declarations),
            (1, 1000 + n, 1000 + n)
        );
        reused += stats.shared_declarations;
        stored.push((src.clone(), image, report));
    }
    drop(s);
    let mut public = 0;
    for (text, image, report) in stored.into_iter().rev() {
        let (full, expected) = lib.inspect_script(text.into()).unwrap();
        assert_eq!(report, expected);
        let names = image.schemes();
        public += names.len();
        assert_eq!(names.len(), full.schemes().len());
        for ((a, x), (b, y)) in names.iter().zip(full.schemes()) {
            assert_eq!(a, b);
            assert_eq!(x.to_string(), y.to_string());
        }
        let mut out = vec![];
        image.run(&mut out, 512).unwrap();
        assert_eq!(out, b"999\n9\n99\n999\n");
    }
    println!("declarations={reused} public={public}");
}
