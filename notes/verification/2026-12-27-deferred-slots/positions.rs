use std::fmt::Write;
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{EditError, Incremental},
};

// Read every original binding twice. A statement number can cross a
// decimal boundary while its name and even its whole body stay the same.
fn main() {
    let lib = Prelude::standard().unwrap();
    let (mut edits, mut reused, mut reads) = (0, 0, 0);
    for n in [5usize, 50, 112] {
        let mut src = String::new();
        for i in 0..n {
            let visibility = if i % 2 == 0 { "my" } else { "our" };
            writeln!(src, "say (f{i} 0)").unwrap();
            writeln!(src, "{visibility} f{i} x = {i}").unwrap();
        }
        for i in (0..n).rev() {
            writeln!(src, "say (f{i} 1)").unwrap();
        }
        src.pop();
        let mut inc = Incremental::default();
        inc.inspect_script(src.as_str().into()).unwrap();
        for (j, boundary) in [0, n, 2 * n - 1, 3 * n, 0].into_iter().enumerate() {
            let at = std::iter::once(0)
                .chain(src.match_indices('\n').map(|(i, _)| i + 1))
                .nth(boundary)
                .unwrap();
            let old = inc.stats().cached;
            let decl = format!("our café{j} z = ");
            let bad = format!("{decl}missing z\n");
            let mut broken = src.clone();
            broken.insert_str(at, &bad);
            let expected = lib.inspect_script(broken.into()).err().unwrap();
            assert_eq!(
                inc.inspect_edit(at..at, &bad).err(),
                Some(EditError::Compile(expected))
            );
            assert!(inc.matches_source(&src));
            assert_eq!(inc.stats().reused_names, old);

            let rhs = ["false", "z", "5", "true", "z"][j];
            let line = format!("{decl}{rhs}\n");
            let (a, ta) = inc.inspect_edit(at..at, &line).unwrap();
            src.insert_str(at, &line);
            let (b, tb) = lib.inspect_script(src.as_str().into()).unwrap();
            assert!(inc.matches_source(&src));
            assert_eq!(ta, tb);
            assert!(
                a.schemes()
                    .iter()
                    .map(|v| &v.0)
                    .eq(b.schemes().iter().map(|v| &v.0))
            );
            assert!(
                a.external_value_schemes()
                    .map(|v| &v.0)
                    .eq(b.external_value_schemes().map(|v| &v.0))
            );
            let (mut x, mut y) = (vec![], vec![]);
            assert_eq!(a.run(&mut x, 256).unwrap(), b.run(&mut y, 256).unwrap());
            assert_eq!(x, y);
            let stats = inc.stats();
            assert!(stats.reused_syntax);
            assert_eq!(
                (stats.solved, stats.reused, stats.reindexed_objects),
                (1, old, old)
            );
            edits += 1;
            reused += old;
            reads += 2 * n;
        }
    }
    println!("restored={edits} accepted={edits} reused={reused} calls={reads}");
}
