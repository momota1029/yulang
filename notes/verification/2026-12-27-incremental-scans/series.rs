use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{EditError, Incremental},
};

fn main() {
    let lib = Prelude::standard().unwrap();
    let mut checks = 0;
    let mut shared = 0;
    let mut rejected = 0;
    for depth in [0, 5, 13, 24] {
        let mut session = Incremental::default();
        let mut text = format!(
            "our café x = x\nour pass y = {}café y{}\nsay (pass 9)",
            "(".repeat(depth),
            ")".repeat(depth)
        );
        session.inspect_script(text.as_str().into()).unwrap();
        for n in 0..48 {
            let at = match n % 4 {
                0 => 0,
                1 => text.find("our pass").unwrap(),
                _ => text.len(),
            };
            let add = |rhs: &str| {
                let f = format!("our étape{n} z = {rhs}");
                match n % 4 {
                    2 => format!("\n()\n{f}"),
                    3 => format!("\n{f}"),
                    _ => format!("{f}\n"),
                }
            };
            let cached = session.stats().cached;
            let mut bad = text.clone();
            let error = add("missing (pass z)");
            bad.insert_str(at, &error);
            let diag = lib.inspect_script(bad.into()).err().unwrap();
            assert_eq!(
                session.inspect_edit(at..at, &error).err(),
                Some(EditError::Compile(diag))
            );
            assert!(session.matches_source(&text));
            assert_eq!(session.stats().cached, cached);
            rejected += 1;

            let line = add(if n % 3 == 0 { "pass (café z)" } else { "z" });
            text.insert_str(at, &line);
            let (got, a) = session.inspect_edit(at..at, &line).unwrap();
            let (expected, b) = lib.inspect_script(text.as_str().into()).unwrap();
            assert_eq!(a, b);
            assert!(session.matches_source(&text));
            let (mut x, mut y) = (vec![], vec![]);
            assert_eq!(
                got.run(&mut x, 256).unwrap(),
                expected.run(&mut y, 256).unwrap()
            );
            assert_eq!(x, y);
            assert_eq!(x, b"9\n");
            assert_eq!(session.stats().solved, 1);
            assert_eq!(session.stats().reused, cached);
            assert!(session.stats().reused_syntax);
            checks += 1;
            shared += session.stats().reused;
        }
    }
    println!("accepted={checks} failures={rejected} shared={shared}");
}
