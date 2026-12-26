use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{EditError, Incremental},
};

fn main() {
    let lib = Prelude::standard().unwrap();
    let base = "our café été = 7\nmy f x = café x\nsay (f 0)\nmy f x = 4\nsay (f 0)\n";
    let mut counts = [0usize; 5];
    for at in std::iter::once(0).chain(base.match_indices('\n').map(|(i, _)| i + 1)) {
        for name in [
            "café",
            "f",
            "été",
            "say",
            "my",
            "our",
            "x",
            "_",
            "café2",
            "é",
            "e\u{301}",
            "café_é",
            "long_long_long_long_long_long_long_long_long_name",
        ] {
            for visibility in ["my", "our"] {
                let mut s = Incremental::default();
                let mut text = base.to_owned();
                s.inspect_script(text.as_str().into()).unwrap();
                let mut size = 0;
                for body in [
                    "missing z",
                    "café z",
                    "f (f z)",
                    "",
                    "false",
                    "",
                    "z",
                    "missing z",
                    "z",
                    "",
                ] {
                    let line = if body.is_empty() {
                        String::new()
                    } else {
                        format!("{visibility} {name} z = {body}\n")
                    };
                    if line.is_empty() && size == 0 {
                        continue;
                    }
                    let mut next = text.clone();
                    next.replace_range(at..(at + size), &line);
                    let cached = s.stats().cached;
                    match (
                        s.inspect_edit(at..(at + size), &line),
                        lib.inspect_script(next.as_str().into()),
                    ) {
                        (Ok((a, ta)), Ok((b, tb))) => {
                            assert_eq!(ta, tb, "{next}");
                            let cyclic = matches!(name, "café" | "f")
                                && matches!(body, "café z" | "f (f z)");
                            let depth = if cyclic { 0 } else { 128 };
                            counts[4] += usize::from(cyclic);
                            let (mut x, mut y) = (Vec::new(), Vec::new());
                            assert_eq!(
                                format!("{:?}", a.run(&mut x, depth)),
                                format!("{:?}", b.run(&mut y, depth)),
                                "{next}"
                            );
                            assert_eq!(x, y, "{next}");
                            text = next;
                            size = line.len();
                            counts[0] += 1;
                            counts[1] += usize::from(s.stats().reused_syntax);
                        }
                        (Err(EditError::Compile(a)), Err(b)) => {
                            assert_eq!(a, b, "{next}");
                            assert_eq!(cached, s.stats().cached);
                            counts[2] += 1;
                        }
                        _ => panic!("mismatch in {next:?}"),
                    }
                    assert!(s.matches_source(&text));
                }
                counts[3] += 1;
            }
        }
    }
    println!(
        "accepted={} local={} diagnostics={} series={} guarded={}",
        counts[0], counts[1], counts[2], counts[3], counts[4]
    );
}
