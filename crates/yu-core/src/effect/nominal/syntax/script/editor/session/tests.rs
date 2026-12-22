use super::*;

fn compare(session: &mut Session, path: &Path, source: &str) -> Analysis {
    let got = session.analyze(path, source.into());
    let fresh = Prelude::standard()
        .unwrap()
        .analyze(path, source.into(), None);
    let view = |a: &Analysis| serde_json::to_value(a).unwrap();
    assert_eq!(view(&fresh), view(&got), "{source}");
    assert_eq!(fresh.disk_candidates, got.disk_candidates);
    for (id, (a, b)) in fresh.files.iter().zip(&got.files).enumerate() {
        assert_eq!(a.text, b.text);
        for token in &a.tokens {
            let key = token.range.start;
            assert_eq!(fresh.standard_hover(id, key), got.standard_hover(id, key));
        }
    }
    got
}

fn clean(a: &Analysis) -> bool {
    a.files.iter().all(|f| f.problems.is_empty())
}

#[test]
fn child_reuse_follows_current_sources_and_never_hides_an_ambiguous_file() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("app.yu");
    let child = dir.path().join("cost.yu");
    let nested = dir.path().join("cost/mod.yu");
    let source = "use mod cost::*\nsay: price 1";
    let mut session = Session::default();
    std::fs::write(&child, "pub price x = x+2\n").unwrap();
    assert!(clean(&compare(&mut session, &root, source)));
    assert_eq!(session.reused_files, 0);
    assert!(clean(&compare(
        &mut session,
        &root,
        "use mod cost::*\nsay: price 2"
    )));
    assert_eq!(session.reused_files, 1);
    std::fs::write(&child, "pub price x = x+3\n").unwrap();
    assert!(clean(&compare(&mut session, &root, source)));
    assert_eq!(session.reused_files, 0);
    std::fs::create_dir(nested.parent().unwrap()).unwrap();
    std::fs::copy(&child, &nested).unwrap();
    assert!(!clean(&compare(&mut session, &root, source)));
    std::fs::remove_file(&child).unwrap();
    assert!(clean(&compare(&mut session, &root, source)));
    assert_eq!(session.reused_files, 0);
    std::fs::remove_file(nested).unwrap();
    assert!(!clean(&compare(&mut session, &root, source)));
    assert!(clean(&compare(&mut session, &root, "say 4")));
    assert!(session.files.is_empty());
}

#[test]
fn symbol_indices_and_lexical_roots_belong_to_one_file_occurrence() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("app.yu");
    std::fs::write(dir.path().join("first.yu"), "pub f x = x+1").unwrap();
    std::fs::write(dir.path().join("last.yu"), "pub g x = x*2").unwrap();
    let mut session = Session::default();
    for entry in [
        "use mod first::*\nuse mod last::*\nsay: g (f 2)",
        "use mod first::*\nuse mod last::*\nmy x=4\nsay: f (g x)",
        "use mod last::*\nuse mod first::*\nsay: g (f 2)",
        "use mod last::*\nuse mod first::*\nsay: g (f 4)",
    ] {
        assert!(clean(&compare(&mut session, &root, entry)));
    }
    assert_eq!(session.reused_files, 2);
}
