//! Copy into the disposable yu-core/tests. Only the diagnostic build
//! enables counters. Their extra scan is absent from all benchmarks.
use rowan::counters;
use std::{fmt::Write, sync::Arc};
use yu_core::effect::nominal::syntax::{Prelude, script::Incremental};

#[test]
fn insertions_share_existing_tables_and_agree_with_a_fresh_check() {
    let mut text = String::from("our leaf x = 1\n");
    for i in 0..1023 {
        writeln!(text, "our f{i} x = leaf x").unwrap();
    }
    text.push_str("say (f1022 0)");
    let source: Arc<str> = text.as_str().into();
    for (label, at) in [
        ("first", 0),
        ("middle", text.find("our f512 ").unwrap()),
        ("last", text.find("say (").unwrap()),
    ] {
        let mut session = Incremental::default();
        counters::begin();
        session.inspect_script(source.clone()).unwrap();
        let setup = counters::finish();
        let insert = "our extra y = false\n";
        let mut changed = text.clone();
        changed.insert_str(at, insert);
        counters::begin();
        let (script, types) = session.inspect_edit(at..at, insert).unwrap();
        let edit = counters::finish();
        let shared = edit.shared_with(&setup);
        println!(
            "{label}: shared={shared} roots={} built={} rows={}",
            edit.roots, edit.builds, edit.built_rows
        );
        let stats = session.stats();
        assert!(session.matches_source(&changed) && stats.reused_syntax);
        assert_eq!(
            (stats.solved, stats.reused, stats.shared_declarations),
            (1, 1024, 1024)
        );
        let (batch, expected) = Prelude::standard()
            .unwrap()
            .inspect_script(changed.into())
            .unwrap();
        assert_eq!(types, expected);
        let (mut a, mut b) = (Vec::new(), Vec::new());
        assert_eq!(
            script.run(&mut a, 1024).unwrap(),
            batch.run(&mut b, 1024).unwrap()
        );
        assert_eq!(a, b"1\n");
        assert_eq!(a, b);
        assert_eq!((setup.widest, edit.widest), (1025, 1026));
        assert_eq!(shared, setup.widest);
        assert!(edit.built_rows < 50);
    }
}
