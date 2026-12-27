use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{EditError, Incremental},
};

fn main() {
    let lib = Prelude::standard().unwrap();
    let declarations = [
        "our leaf x = 17",
        "my café x = leaf x",
        "our twice x = café (café x)",
        "my relay x = twice (leaf x)",
        "our top x = relay (café (twice x))",
    ];
    let mut edits = 0;
    let mut reused = 0;
    // Factoradic enumeration. Every declaration order has the same
    // acyclic graph, including repeated edges and paths to private names.
    for mut code in 0..120 {
        let mut remaining = declarations.to_vec();
        let mut lines = vec!["say (top 0)"];
        while !remaining.is_empty() {
            let radix = remaining.len();
            lines.push(remaining.remove(code % radix));
            code /= radix;
        }
        lines.insert(3, "say (twice 3)");
        lines.push("say (leaf 5)");
        let base = lines.join("\n");
        for cut in 0..=lines.len() {
            let mut s = Incremental::default();
            s.inspect_script(base.as_str().into()).unwrap();
            let pos = if cut == lines.len() {
                base.len()
            } else {
                lines[..cut].iter().map(|l| l.len() + 1).sum()
            };
            let line = |rhs| {
                if pos == base.len() {
                    format!("\n()\nour début y = {rhs}")
                } else {
                    format!("our début y = {rhs}\n")
                }
            };
            let mut src = base.clone();
            let bad = line("missing y");
            src.insert_str(pos, &bad);
            let diagnostic = lib.inspect_script(src.as_str().into()).err().unwrap();
            assert_eq!(
                s.inspect_edit(pos..pos, &bad).err(),
                Some(EditError::Compile(diagnostic))
            );
            assert!(s.matches_source(&base));

            let good = line("false");
            src = base.clone();
            src.insert_str(pos, &good);
            let first = s.inspect_edit(pos..pos, &good).unwrap();
            let stats = s.stats();
            assert_eq!(
                (stats.solved, stats.reused, stats.reindexed_objects),
                (1, 5, 5)
            );
            reused += stats.reused;
            // Force one more solve on the relocated graph, then read both
            // reports after the original editor snapshot is gone.
            let at = src.find("17").unwrap();
            let mut changed = src.clone();
            changed.replace_range(at..at + 2, "902");
            let second = s.inspect_edit(at..at + 2, "902").unwrap();
            assert!(s.matches_source(&changed));
            assert!(s.stats().reused_edges > 0);
            drop(s);
            for (text, (image, report), value) in [(changed, second, 902), (src, first, 17)] {
                let (batch, expected) = lib.inspect_script(text.into()).unwrap();
                assert_eq!(report, expected);
                assert_eq!(image.schemes().len(), batch.schemes().len());
                for ((a, ty), (b, other)) in image.schemes().iter().zip(batch.schemes()) {
                    assert_eq!(a, b);
                    assert_eq!(ty.to_string(), other.to_string());
                }
                let (mut x, mut y) = (vec![], vec![]);
                assert_eq!(
                    image.run(&mut x, 512).unwrap(),
                    batch.run(&mut y, 512).unwrap()
                );
                assert_eq!(x, y);
                assert_eq!(x, format!("{value}\n").repeat(3).as_bytes());
            }
            edits += 1;
        }
    }
    println!("cuts={edits} reused={reused} reports={}", edits * 2);
}
