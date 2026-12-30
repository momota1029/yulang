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
    for (entry, reused) in [
        ("use mod first::*\nuse mod last::*\nsay: g (f 2)", 0),
        ("use mod first::*\nuse mod last::*\nmy x=4\nsay: f (g x)", 2),
        ("use mod last::*\nuse mod first::*\nmy x=2\nsay: g (f x)", 0),
        ("use mod last::*\nuse mod first::*\nsay: g (f 4)", 2),
    ] {
        assert!(clean(&compare(&mut session, &root, entry)));
        assert_eq!(session.reused_files, reused);
    }
    // Replace a preceding file, forcing the last file's indices up
    // and back down without changing its text or ordinal.
    for extra in ["\npub another n = n+1", ""] {
        std::fs::write(dir.path().join("last.yu"), format!("pub g x = x*2{extra}")).unwrap();
        let text = "use mod last::*\nuse mod first::*\nsay: g (f 4)";
        assert!(clean(&compare(&mut session, &root, text)));
        assert_eq!(session.reused_files, 1);
    }
}

fn reused(session: &Session) -> usize {
    session.headers.as_ref().map_or(0, |h| h.pass.reused)
}

#[test]
fn restore_linked_call_sites_and_recheck_the_current_expression() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("app.yu");
    let child = dir.path().join("model.yu");
    std::fs::write(
        &child,
        "my scale(x: float) = x*2.0+1.0
pub shift(xs: list float) =
    my f a x = a+scale x
    xs.fold 0.0 f
pub apply f xs = f (shift xs)
pub metric xs =
    my y = apply scale xs
    {score:y, ok:y>0}
pub result xs = (metric xs).score
",
    )
    .unwrap();
    let mut session = Session::default();
    let run = |session: &mut Session, rhs: &str| {
        compare(session, &root, &format!("use mod model::*\nsay: {rhs}"))
    };
    assert!(clean(&run(&mut session, "result [1,2,3]")));
    assert_eq!(reused(&session), 0);
    let updated = run(&mut session, "(metric [5,6]).ok");
    assert!(clean(&updated));
    assert_eq!(reused(&session), 5);
    assert!(!updated.files[1].selections.is_empty());
    assert!(!clean(&run(&mut session, "result true")));
    assert!(clean(&run(&mut session, "shift [3,4]")));
    assert_eq!(reused(&session), 5);
    std::fs::write(&child, "pub result x=x+2\nmy bad(x: int): int = \"no\"").unwrap();
    assert!(!clean(&run(&mut session, "result 42")));
    std::fs::write(&child, "pub result x=x+2").unwrap();
    assert!(clean(&run(&mut session, "result 42")));
    assert_eq!(reused(&session), 0);
    assert!(clean(&run(&mut session, "result 6")));
    assert_eq!(reused(&session), 1);
}

#[test]
fn check_computed_slots_again_after_a_header_hit() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("app.yu");
    std::fs::write(
        dir.path().join("late.yu"),
        "pub echo x = x
pub least(xs: list float) = xs.fold xs[0] (\\a x -> if x < a: x else: a)
pub bump x = x+seed
my seed = {say \"seed\"; 1+2}
my pair = {say \"pair\"; (1,2)}
",
    )
    .unwrap();
    let mut session = Session::default();
    for n in [38, 39] {
        let source = format!("use mod late::*\nsay (least [4.0,3.0,7.0],echo (bump {n}))");
        let analysis = compare(&mut session, &root, &source);
        assert!(clean(&analysis));
        assert!(
            analysis
                .symbols
                .iter()
                .any(|s| s.name == "bump" && s.ty.is_some())
        );
        assert!(
            analysis
                .symbols
                .iter()
                .any(|s| s.name == "least" && s.ty.as_deref() == Some("list float -> float"))
        );
    }
    // echo and least have published schemes at the cut. The read of
    // seed in bump still waits for the initializer on both revisions.
    assert_eq!(reused(&session), 2);
    assert_eq!(
        session.headers.as_ref().unwrap().pass.reused_declarations,
        3
    );
}

#[test]
fn the_same_rule_applies_to_bundled_declarations() {
    let root = Path::new("cost.yu");
    let mut session = Session::default();
    for n in [3, 5] {
        let source = format!("use std::stats::*\nsay: mean [2,{n},4]");
        assert!(clean(&compare(&mut session, root, &source)));
    }
    assert!(reused(&session) > 0);
}

#[test]
fn qualified_programs_follow_the_current_value_path() {
    let root = Path::new("series.yu");
    let mut session = Session::default();
    for call in [
        "std::stats::series::rolling_mean 2 xs",
        "std::stats::mean xs",
        "std::stats::mean xs",
        "std::stats::series::rolling_mean 2 xs",
    ] {
        let src = format!("pub report(xs:list float)={call}\nsay: report [1.0,3.0,5.0]");
        let a = compare(&mut session, root, &src);
        assert!(clean(&a));
        assert!(
            a.symbols
                .iter()
                .any(|s| s.name == "report" && s.ty.is_some())
        );
    }
}

#[test]
fn linked_method_sets_share_their_declaration_pass() {
    let root = Path::new("measures.yu");
    let mut session = Session::default();
    for n in [3, 5] {
        let source = format!("use std::stats::methods::*\nsay: [2,{n},4].mean");
        assert!(clean(&compare(&mut session, root, &source)));
    }
    assert!(reused(&session) > 0);
}

#[test]
fn an_edited_initializer_does_not_change_the_header_until_it_is_a_literal() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("test.yu");
    std::fs::write(
        dir.path().join("sample.yu"),
        "pub count xs = xs.length\npub echo x = x",
    )
    .unwrap();
    let mut session = Session::default();
    for (rhs, expected) in [
        ("[1,2]", false),
        ("[3,4,5]", true),
        ("42", false),
        ("42", true),
        ("43", false),
        ("43", true),
        ("true", false),
        ("true", true),
        ("[1]", false),
        ("[4,5]", true),
    ] {
        let run = format!("use mod sample::*\nmy x = {rhs}\nsay: echo x");
        assert!(clean(&compare(&mut session, &root, &run)));
        assert_eq!(reused(&session) > 0, expected, "{rhs}");
    }
}

#[test]
fn a_failed_dependency_edit_cannot_publish_or_pin_an_extra_revision() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("main.yu");
    let child = dir.path().join("helper.yu");
    let source = "use mod helper::*\nsay: times 21";
    let mut session = Session::default();
    std::fs::write(&child, "pub times n = n*2").unwrap();
    assert!(clean(&compare(&mut session, &root, source)));
    let first = Rc::downgrade(&session.files[0]);
    std::fs::write(
        &child,
        "pub times n = n*2\nmy unused(x: int): int = \"oops\"",
    )
    .unwrap();
    assert!(!clean(&compare(&mut session, &root, source)));
    assert!(first.upgrade().is_some());
    std::fs::write(&child, "pub times n = n*2").unwrap();
    assert!(clean(&compare(&mut session, &root, source)));
    assert_eq!(reused(&session), 1);
    std::fs::write(&child, "pub times n = n*3").unwrap();
    assert!(clean(&compare(&mut session, &root, source)));
    assert_eq!(reused(&session), 0);
    assert!(first.upgrade().is_none());
    let last = Rc::downgrade(&session.files[0]);
    drop(session);
    assert!(last.upgrade().is_none());
}

#[test]
fn do_not_reuse_a_different_import_or_lexical_context() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("main.yu");
    std::fs::write(
        dir.path().join("tools.yu"),
        "pub double n = n+n\npub same x = x",
    )
    .unwrap();
    let mut session = Session::default();
    for (source, hit) in [
        ("use mod tools::*\nsay: double 1", false),
        ("use mod tools::*\nsay: double 2", true),
        ("use mod tools::double\nsay: double 3", false),
        ("use mod tools::double\nsay: double 4", true),
        (
            "use mod tools::double\nmy wrap n = double n\nsay: wrap 5",
            false,
        ),
        (
            "use mod tools::double\nmy wrap n = double (n+1)\nsay: wrap 5",
            false,
        ),
    ] {
        let analysis = compare(&mut session, &root, source);
        assert!(clean(&analysis), "{source}");
        assert_eq!(reused(&session) > 0, hit, "{source}");
    }
}

#[test]
fn polymorphic_declarations_cannot_retain_an_emitted_entry_number() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("main.yu");
    std::fs::write(
        dir.path().join("poly.yu"),
        "pub pass(x: 'a): 'a = x\npub twice n = n+n",
    )
    .unwrap();
    let mut session = Session::default();
    for arg in ["3", "true", "\"word\""] {
        let source = format!("use mod poly::*\nsay: pass {arg}");
        assert!(clean(&compare(&mut session, &root, &source)));
    }
    assert!(reused(&session) > 0);
}

#[test]
fn entry_functions_keep_their_sites_only_while_the_whole_declaration_stays_put() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.yu");
    std::fs::write(dir.path().join("tools.yu"), "pub double n = n+n").unwrap();
    let mut session = Session::default();
    let prefix = "use mod tools::*\nmy wrap n = double (n+1)\n";
    for (text, hit) in [
        (format!("{prefix}say: wrap 4"), false),
        (format!("{prefix}say: wrap 111"), true),
        (format!("{prefix}say: (wrap 5)+1"), true),
        (format!("{prefix}say: wrap 4").replace("+1", "+2"), false),
        (format!("\n{prefix}say: wrap 5").replace("+1", "+2"), false),
        (format!("\n{prefix}say: wrap 9").replace("+1", "+2"), true),
    ] {
        let a = compare(&mut session, &path, &text);
        assert!(clean(&a), "{text}");
        assert_eq!(reused(&session) > 0, hit, "{text}");
    }
    let bad = format!("\n{prefix}say: 0").replace("n+1", "n+unknown");
    assert!(!clean(&compare(&mut session, &path, &bad)));
    let recover = format!("\n{prefix}say: wrap 7").replace("+1", "+2");
    assert!(clean(&compare(&mut session, &path, &recover)));
    assert!(reused(&session) > 0);
}

#[test]
fn nested_entry_definitions_are_rebuilt_with_the_current_parent() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.yu");
    std::fs::write(dir.path().join("tools.yu"), "pub double n = n+n").unwrap();
    let mut session = Session::default();
    for arg in [2, 5] {
        let text = format!(
            "use mod tools::*\nmy wrap n =\n  my inner x = double x\n  inner n\nsay: wrap {arg}"
        );
        assert!(clean(&compare(&mut session, &path, &text)));
        assert_eq!(reused(&session), 0);
    }
}

#[test]
fn changed_forward_constants_invalidate_functions_that_read_them() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.yu");
    std::fs::write(dir.path().join("tools.yu"), "pub plus n = n+1").unwrap();
    let mut session = Session::default();
    for (constant, arg, ok, hit) in [
        ("1", "3", true, false),
        ("1", "4", true, true),
        ("false", "4", false, false),
        ("1", "5", true, true),
        ("2", "6", true, false),
        ("2", "7", true, true),
        ("1+1", "8", true, false),
    ] {
        let text = format!(
            "use mod tools::*\nmy wrap n = plus (n+seed)\nmy seed = {constant}\nsay: wrap {arg}"
        );
        assert_eq!(clean(&compare(&mut session, &path, &text)), ok, "{text}");
        if ok {
            assert_eq!(reused(&session) > 0, hit, "{text}");
        }
    }
}

#[test]
fn a_changed_conversion_reaches_every_module_that_sees_it() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("app.yu");
    let write = |name: &str, text: &str| std::fs::write(dir.path().join(name), text).unwrap();
    let ids = "our struct user_id { value: int }\nour mk n = user_id { value: n }\n";
    let public = format!("{ids}our cast (x: user_id): int = x.value\n");
    write("ids.yu", &public);
    write("inner.yu", "our get(): int = mk 3\nour plain n = n + 1\n");
    let open = "use mod ids::*\nmod inner;\nsay: inner::plain 1\n";
    let named = open.replace("ids::*", "ids::{user_id, mk}");
    let mut session = Session::default();
    for _ in 0..2 {
        assert!(clean(&compare(&mut session, &root, open)));
        // The body of the inner file is unchanged, but it loses the rule.
        assert!(!clean(&compare(&mut session, &root, &named)));
        let own = format!("{named}cast (x: user_id): int = x.value\n");
        assert!(clean(&compare(&mut session, &root, &own)));
        write("ids.yu", ids);
        assert!(clean(&compare(&mut session, &root, &own)));
        assert!(!clean(&compare(&mut session, &root, open)));
        write("ids.yu", &public.replace("our cast", "cast"));
        assert!(!clean(&compare(&mut session, &root, open)));
        write("ids.yu", &public);
    }
}

#[test]
fn edited_functions_reuse_only_independent_programs() {
    let path = Path::new("edit.yu");
    let mut session = Session::default();
    for (body, ok, hit) in [
        ("x+1", true, false),
        ("x+2", true, true),
        ("x == 2", true, true),
        ("x+unknown", false, false),
        ("mean [x,2]", true, true),
    ] {
        let text = format!("use std::stats::*\nmy bump x = {body}\nsay: bump 5");
        let a = compare(&mut session, path, &text);
        assert_eq!(clean(&a), ok, "{text}");
        if ok {
            let pass = &session.headers.as_ref().unwrap().pass;
            assert_eq!(pass.reused_programs > 0, hit, "{text}");
            assert_eq!(pass.reused, 0);
        }
    }
}

#[test]
fn edits_rediscover_entry_cycles_and_recheck_their_callers() {
    let path = Path::new("recursive.yu");
    let mut session = Session::default();
    for (tail, hit) in [
        ("n", false),
        ("first (n-1)", true),
        ("second (n-1)", true),
        ("n+10", true),
    ] {
        let text = format!(
            "use std::stats::*\nmy first n = second n\nmy second n = if n == 0: 0 else: {tail}\nsay: first 2"
        );
        assert!(clean(&compare(&mut session, path, &text)));
        let pass = &session.headers.as_ref().unwrap().pass;
        assert_eq!(pass.reused_programs > 0, hit, "{text}");
        let changed_tail = text.replace("first 2", "first 3");
        assert!(clean(&compare(&mut session, path, &changed_tail)));
        assert!(reused(&session) > 0);
    }
}

#[test]
fn child_modules_can_depend_on_an_edited_parent() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("entry.yu");
    std::fs::write(dir.path().join("tools.yu"), "pub read x = bump x\n").unwrap();
    let mut session = Session::default();
    for body in ["x+1", "x == 1"] {
        let text = format!("use std::stats::*\nmy bump x = {body}\nuse mod tools::*\nsay: read 2");
        let a = compare(&mut session, &path, &text);
        assert!(clean(&a), "{text}");
        let pass = &session.headers.as_ref().unwrap().pass;
        assert_eq!(pass.reused_programs, 0);
        assert_eq!(pass.reused, 0);
    }
}

#[test]
fn bundled_reuse_drops_entry_sites_and_stops_at_local_reference_keys() {
    let path = Path::new("editing.yu");
    let mut session = Session::default();
    for (body, hit) in [
        ("x+1", false),
        ("x+22", true),
        ("{my $n = x; &n = $n+1; $n}", true),
        ("x+2", false),
    ] {
        let text = format!("use std::bioc::missing::*\nmy bump x = {body}\nsay: bump 4");
        assert!(clean(&compare(&mut session, path, &text)), "{text}");
        let pass = &session.headers.as_ref().unwrap().pass;
        assert_eq!(pass.reused_programs > 0, hit, "{text}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn saving_after_a_body_edit_publishes_the_new_program() {
    use crate::effect::nominal::syntax::script::cache::Request;

    // Run with a private image store without changing the environment
    // of other tests. Read the saved image directly to rule out a miss.
    const CHILD: &str = "YU_TEST_EDITED_FUNCTION";
    if std::env::var_os(CHILD).is_none() {
        let dir = tempfile::tempdir().unwrap();
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .arg("saving_after_a_body_edit_publishes_the_new_program")
            .env(CHILD, "1")
            .env("YUAMI_CACHE", "on")
            // Let the store create its own private root. A tempdir
            // itself can be group-writable under the caller's umask.
            .env("XDG_CACHE_HOME", dir.path().join("cache"))
            .status()
            .unwrap();
        assert!(status.success());
        return;
    }

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("saved.yu");
    let mut session = Session::default();
    for (body, expected) in [("n+1", "6\n"), ("n == 5", "true\n")] {
        let text: Arc<str> = format!("use std::stats::*\nmy bump n = {body}\nsay: bump 5\n").into();
        std::fs::write(&path, &*text).unwrap();
        assert!(clean(&session.analyze(&path, text.clone())));
        if body == "n == 5" {
            assert!(session.headers.as_ref().unwrap().pass.reused_programs > 0);
        }
        assert!(session.save_current(&path, &text));
        let program = Request::new(&path, &text).unwrap().load(None).unwrap();
        assert_eq!(program.run(4096).unwrap(), expected.as_bytes());
    }
}
