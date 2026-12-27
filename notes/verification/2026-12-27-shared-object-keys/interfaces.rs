use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{EditError, Incremental},
};

// Keep old images across successful and failed edits. Inspect the public
// slices in reverse order only after all editor state has been released.
fn main() {
    let lib = Prelude::standard().unwrap();
    let (mut accepted, mut rejected, mut entries, mut external, mut shared) = (0, 0, 0, 0, 0);
    for header in ["my", "our", "pub"] {
        for inserted in ["my", "our", "pub"] {
            for position in 0..3 {
                let mut s = Incremental::default();
                let mut src = format!(
                    "{header} café x = x\nmy helper y = café y\nsay (helper 7)\nour tail z = 1\n"
                );
                let mut saved = Vec::new();
                let (script, types) = s.inspect_script(src.as_str().into()).unwrap();
                saved.push((src.clone(), script, types));
                for (n, body) in ["false", "p", "123", "true", "p", "42"].iter().enumerate() {
                    let at = match position {
                        0 => 0,
                        1 => src.find("my helper").unwrap(),
                        _ => src.len(),
                    };
                    let prefix = format!("{inserted} étape{n} p = ");
                    let bad = format!("{prefix}missing p\n");
                    let mut invalid = src.clone();
                    invalid.insert_str(at, &bad);
                    let expected = lib.inspect_script(invalid.into()).err().unwrap();
                    assert_eq!(
                        s.inspect_edit(at..at, &bad).err(),
                        Some(EditError::Compile(expected))
                    );
                    assert!(s.matches_source(&src));
                    rejected += 1;
                    let line = format!("{prefix}{body}\n");
                    let (image, types) = s.inspect_edit(at..at, &line).unwrap();
                    shared += s.stats().shared_declarations;
                    src.insert_str(at, &line);
                    saved.push((src.clone(), image, types));
                }
                drop(s);
                for (text, image, mut report) in saved.into_iter().rev() {
                    let (ordinary, expected) = lib.inspect_script(text.into()).unwrap();
                    assert_eq!(report, expected);
                    report.clear();

                    let outside: Vec<_> = image
                        .external_value_schemes()
                        .map(|(name, scheme)| (name.clone(), scheme.to_string()))
                        .collect();
                    assert_eq!(
                        outside,
                        ordinary
                            .external_value_schemes()
                            .map(|(name, scheme)| (name.clone(), scheme.to_string()))
                            .collect::<Vec<_>>()
                    );
                    external += outside.len();
                    let public = image.schemes();
                    assert_eq!(
                        public
                            .iter()
                            .map(|(name, scheme)| (name.clone(), scheme.to_string()))
                            .collect::<Vec<_>>(),
                        ordinary
                            .schemes()
                            .iter()
                            .map(|(name, scheme)| (name.clone(), scheme.to_string()))
                            .collect::<Vec<_>>()
                    );
                    assert!(std::ptr::eq(public, image.schemes()));
                    entries += public.len();
                    let mut output = vec![];
                    image.run(&mut output, 512).unwrap();
                    assert_eq!(output, b"7\n");
                    accepted += 1;
                }
            }
        }
    }
    println!(
        "accepted={accepted} rejected={rejected} entries={entries} external={external} shared={shared}"
    );
}
