use std::fmt::Write;
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{EditError, Incremental},
};

// Compile each new source independently, including a change to the set
// of reachable definitions and a failed unused declaration in each case.
fn main() {
    let lib = Prelude::standard().unwrap();
    let mut counts = [0; 4];
    for n in [2, 9, 31] {
        for end in [0, n / 2, n] {
            for visibility in ["my", "our"] {
                let mut src = String::from("our f0 x = x\n");
                for j in 1..=n {
                    writeln!(src, "{visibility} f{j} x = f{} x", j - 1).unwrap();
                }
                write!(src, "say (f{end} 7)\nsay (f0 5)").unwrap();
                let mut s = Incremental::default();
                s.inspect_script(src.as_str().into()).unwrap();
                for step in 0..6 {
                    let (at, len, add) = match step {
                        0 => (0, 0, "our début z = 1\n".to_owned()),
                        1 => (src.len(), 0, "\n()\nour bad z = absent z".to_owned()),
                        2 => (src.len(), 0, "\n()\nmy fin z = z".to_owned()),
                        3 => {
                            let root = format!("say (f{end} 7)");
                            (
                                src.find(&root).unwrap(),
                                root.len(),
                                format!("say (f{} 4)", n - end),
                            )
                        }
                        4 => (
                            src.find(" f1 x").unwrap() - visibility.len(),
                            0,
                            "our milieu é = false\n".to_owned(),
                        ),
                        _ => (src.len(), 0, "\nour client y = f0 (f0 y)".to_owned()),
                    };
                    let mut next = src.clone();
                    next.replace_range(at..at + len, &add);
                    let old = s.stats().cached;
                    let actual = s.inspect_edit(at..at + len, &add);
                    let cold = lib.inspect_script(next.as_str().into());
                    if step == 1 {
                        let err = cold.err().unwrap();
                        assert_eq!(actual.err(), Some(EditError::Compile(err)));
                        assert!(s.matches_source(&src));
                        assert_eq!(s.stats().cached, old);
                        counts[0] += 1;
                        continue;
                    }
                    let (a, ta) = actual.unwrap();
                    let (b, tb) = cold.unwrap();
                    assert_eq!(ta, tb);
                    assert!(
                        a.external_value_schemes()
                            .map(|v| &v.0)
                            .eq(b.external_value_schemes().map(|v| &v.0))
                    );
                    assert!(
                        a.schemes()
                            .iter()
                            .map(|v| &v.0)
                            .eq(b.schemes().iter().map(|v| &v.0))
                    );
                    let (mut x, mut y) = (vec![], vec![]);
                    assert_eq!(a.run(&mut x, 256).unwrap(), b.run(&mut y, 256).unwrap());
                    assert_eq!(x, y);
                    assert!(s.matches_source(&next));
                    if matches!(step, 0 | 2 | 4) {
                        assert_eq!(s.stats().solved, 1);
                        assert_eq!(s.stats().reused, old);
                        assert!(s.stats().reused_syntax);
                        counts[1] += 1;
                        counts[2] += old;
                    }
                    counts[3] += 1;
                    src = next;
                }
            }
        }
    }
    println!(
        "diagnostics={} independent={} reused={} success={}",
        counts[0], counts[1], counts[2], counts[3]
    );
}
