#![cfg(feature = "syntax")]
use std::sync::Arc;
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Incremental, Types},
};

fn compare(session: &mut Incremental, s: &str) -> (Types, String) {
    let src: Arc<str> = s.into();
    let (script, types) = session
        .inspect_script(src.clone())
        .unwrap_or_else(|e| panic!("{s}\n{e:?}"));
    let (batch, expected) = Prelude::standard().unwrap().inspect_script(src).unwrap();
    assert_eq!(types, expected, "{s}");
    let mut a = Vec::new();
    let mut b = Vec::new();
    assert_eq!(
        script.run(&mut a, 256).unwrap(),
        batch.run(&mut b, 256).unwrap()
    );
    assert_eq!(a, b);
    (types, String::from_utf8(a).unwrap())
}

#[test]
fn closed_tag_edits_recheck_unused_calls_and_restore_the_public_type() {
    let mut session = Incremental::default();
    let source = "pub keep(xs:list (:a | :b int)) = xs\nmy dead () = keep [:b 2]\n7";
    let (expected, _) = compare(&mut session, source);
    for replacement in [":{}", "(:a | :a int)", "(:a | :b str)"] {
        let bad = source.replace("(:a | :b int)", replacement);
        let batch = Prelude::standard()
            .unwrap()
            .inspect_script(bad.clone().into())
            .err()
            .expect(&bad);
        let err = session
            .inspect_script(bad.clone().into())
            .err()
            .expect(&bad);
        assert_eq!(err, batch, "{bad}");
        assert_eq!(compare(&mut session, source).0, expected);
    }
    let edited = source.replace("(:a | :b int)", "(:{b int, a})");
    assert_eq!(compare(&mut session, &edited).0, expected);
}

// §3b.5. These sources contain only bare names, applications and
// integers. The index of names is built during projection for exactly
// this subset, and must not hide the patterns that need a check.
#[test]
fn literal_names_are_refutable_in_fresh_and_edited_sources() {
    use yu_core::effect::nominal::syntax::{Cause, script::EditError};
    let source = "my a = 1\nmy b = 2\nour f x = x\nour g y = 3\nsay: f a";
    let mut session = Incremental::default();
    assert_eq!(compare(&mut session, source).1, "1\n");
    for (old, new, name) in [
        ("my b", "my true", "true"),
        ("my b", "our false", "false"),
        ("our g y", "our g true", "true"),
        ("our g y", "our g nil", "nil"),
        ("our f x", "my false = 3\nour f x", "false"),
        ("our f x", "our h true = 3\nour f x", "true"),
        ("our f x", "our h nil = 3\nour f x", "nil"),
    ] {
        let bad = source.replacen(old, new, 1);
        let batch = Prelude::standard()
            .unwrap()
            .inspect_script(bad.clone().into())
            .err()
            .expect(&bad);
        assert_eq!(batch.cause, Cause::RefutableParameter, "{bad}");
        assert_eq!(&bad[batch.range.clone()], name, "{bad}");
        let fresh = Incremental::default().inspect_script(bad.clone().into());
        assert_eq!(fresh.err().expect(&bad), batch, "{bad}");
        let revised = session.inspect_script(bad.clone().into());
        assert_eq!(revised.err().expect(&bad), batch, "{bad}");
        let at = source.find(old).unwrap();
        match session.inspect_edit(at..at + old.len(), new) {
            Err(EditError::Compile(e)) => assert_eq!(e, batch, "{bad}"),
            Err(e) => panic!("{bad}\n{e:?}"),
            Ok(_) => panic!("accepted: {bad}"),
        }
        assert_eq!(compare(&mut session, source).1, "1\n");
    }
    // The head of a binding names a value or a function here.
    for (new, output) in [("my nil", "1\n"), ("my true z", "1\n")] {
        let good = source.replacen("my b", new, 1);
        assert_eq!(compare(&mut session, &good).1, output, "{good}");
        assert_eq!(compare(&mut Incremental::default(), &good).1, output);
    }
}

#[test]
fn an_edit_cannot_reuse_a_scheme_with_an_overflowing_float_literal() {
    use yu_core::effect::nominal::syntax::Cause;

    let mut session = Incremental::default();
    let source = "our dormant() = 1e308\n7";
    let overflow = source.replace("1e308", "1e309");
    compare(&mut session, source);
    let err = session
        .inspect_script(overflow.clone().into())
        .err()
        .unwrap();
    let batch = Prelude::standard()
        .unwrap()
        .inspect_script(overflow.clone().into())
        .err()
        .unwrap();
    assert_eq!(err, batch);
    assert_eq!(err.cause, Cause::FloatRange);
    assert_eq!(&overflow[err.range], "1e309");
    compare(&mut session, source);
}

#[test]
fn closed_tag_edits_recheck_the_signature_and_the_payload() {
    use yu_core::effect::nominal::syntax::Cause;

    let mut session = Incremental::default();
    let good = "our f(x: :{ready, some int}) = case x: :ready -> 0, :some n -> n\nsay: f (:some 3)";
    assert_eq!(compare(&mut session, good).1, "3\n");
    let changed = good.replace(":{ready, some int}", ":some int | :ready");
    assert_eq!(compare(&mut session, &changed).1, "3\n");
    for (src, cause) in [
        (
            changed.replace("| :ready", "| :some"),
            Cause::Duplicate("some".into()),
        ),
        (
            changed.replace("some 3", "some \"s\""),
            Cause::InconsistentTypes,
        ),
    ] {
        let local = session.inspect_script(src.clone().into()).err().unwrap();
        let cold = Prelude::standard()
            .unwrap()
            .inspect_script(src.into())
            .err()
            .unwrap();
        assert_eq!(local, cold);
        assert_eq!(local.cause, cause);
        assert_eq!(compare(&mut session, &changed).1, "3\n");
    }
}

#[test]
fn editing_a_subjectless_case_matches_a_cold_check() {
    let mut session = Incremental::default();
    let source = "our choose = case: 0 -> 7, _ -> 8\nsay (choose 0)";
    assert_eq!(compare(&mut session, source).1, "7\n");
    assert_eq!(
        compare(&mut session, &source.replace("-> 7", "-> 9")).1,
        "9\n"
    );
    assert_eq!(
        compare(&mut session, &source.replace("case:", "\\x -> case x:")).1,
        "7\n"
    );
    assert_eq!(compare(&mut session, source).1, "7\n");
}

#[test]
fn identical_interfaces_share_storage_across_names_and_edits() {
    let mut session = Incremental::default();
    let (initial, _) = session
        .inspect_script("our a x = x\nour b y = y".into())
        .unwrap();
    let first = initial.schemes();
    assert_eq!(first.len(), 2);
    assert!(Arc::ptr_eq(&first[0].1, &first[1].1));
    let (edited, _) = session
        .inspect_script("our a x = true\nour b y = y".into())
        .unwrap();
    let second = edited.schemes();
    assert!(!Arc::ptr_eq(&first[0].1, &second[0].1));
    assert!(Arc::ptr_eq(&first[1].1, &second[1].1));
}

#[test]
fn source_edits() {
    let mut session = Incremental::default();
    for (value, counts) in [
        ("1", (3, 0)),
        ("2", (1, 2)),
        ("false", (2, 1)),
        ("false", (0, 3)),
    ] {
        let s = format!(
            "our leaf x = {value}\nour forward x = leaf x\nour other x = x\nsay (forward 0)"
        );
        let (_, out) = compare(&mut session, &s);
        assert_eq!(out, format!("{value}\n"));
        let stats = session.stats();
        assert_eq!((stats.solved, stats.reused), counts);
        if value == "2" {
            assert!(stats.shared_schemes > 0 && stats.shared_nodes > 0);
        }
    }
}

#[test]
fn insertion_before_the_group_preserves_results() {
    let mut session = Incremental::default();
    let src = "our id x = x\nour use_id x = id x\nsay (use_id 7)";
    compare(&mut session, src);
    let shifted = format!("\n\n{src}");
    assert_eq!(compare(&mut session, &shifted).1, "7\n");
    assert_eq!(session.stats().reused, 2);
    let inserted = format!("our extra y = false\n{src}");
    assert_eq!(compare(&mut session, &inserted).1, "7\n");
    assert_eq!(session.stats().reused, 0);
    // Some names also participate in the prelude's control syntax.
    // A fallback must observe the edit too, independent of reuse counts.
    let other = "our base x = x\nour next x = base x\nsay (next 7)";
    compare(&mut session, other);
    assert_eq!(compare(&mut session, &format!("\n\n{other}")).1, "7\n");
}

#[test]
fn cycles() {
    let mut session = Incremental::default();
    for (s, counts) in [
        "our a x = b x\nour b x = a x\nour c x = x",
        "our a x = b x\nour b x = a x\nour c x = 7",
        "our a x = b x\nour b x = x\nour c x = 7",
    ]
    .into_iter()
    .zip([(2, 0), (1, 1), (2, 1)])
    {
        compare(&mut session, s);
        let stats = session.stats();
        assert_eq!((stats.solved, stats.reused), counts);
    }
}

#[test]
fn invalid_revision_does_not_replace_the_last_good_one() {
    let mut session = Incremental::default();
    let good = "our id x = x\nour use_id x = id x\nsay (use_id 5)";
    compare(&mut session, good);
    for bad in [
        good.replace("id x = x", "id x = true")
            .replace("use_id 5", "use_id 5 + 1"),
        good.replace("id x = x", "id x = unknown_name"),
        good.replace("id x = x", "id x = ("),
        format!("\n\n\n{}", good.replace("use_id 5", "use_id 5 + true")),
    ] {
        let actual = session
            .inspect_script(bad.clone().into())
            .err()
            .unwrap_or_else(|| panic!("{bad}"));
        let batch = Prelude::standard()
            .unwrap()
            .inspect_script(bad.clone().into())
            .err()
            .unwrap();
        assert_eq!(format!("{actual:?}"), format!("{batch:?}"));
    }
    compare(&mut session, &good.replace("5", "6"));
    assert_eq!(session.stats().reused, 2);
}

#[test]
fn changing_a_declaration_rechecks_dictionary_selection() {
    let mut session = Incremental::default();
    let src = r#"role Pick 'p 'k:
    type value
    our p.pick: 'k -> value
struct obj { n:int }
impl Pick obj int:
    type value = int
    our p.pick k = p.n
our run x = (obj {n:x,}).pick 2
say (run 3)"#;
    assert_eq!(compare(&mut session, src).1, "3\n");
    assert_eq!(session.stats().reused_dictionaries, 0);
    assert_eq!(
        compare(&mut session, &src.replace("run 3", "run 4")).1,
        "4\n"
    );
    assert!(session.stats().reused_dictionaries > 0);
    let duplicate = src.replace(
        "our run x",
        "impl Pick obj int:\n    type value = int\n    our p.pick k = 5\nour run x",
    );
    let err = session
        .inspect_script(duplicate.clone().into())
        .err()
        .unwrap();
    let fresh = Prelude::standard()
        .unwrap()
        .inspect_script(duplicate.into())
        .err()
        .unwrap();
    assert_eq!(format!("{err:?}"), format!("{fresh:?}"));
    assert_eq!(session.stats().reused_dictionaries, 0);
    let changed = src
        .replace("value = int", "value = bool")
        .replace("= p.n", "= false");
    assert_eq!(compare(&mut session, &changed).1, "false\n");
    assert_eq!(session.stats().reused_dictionaries, 0);
}

#[test]
fn changing_effects_reaches_callers() {
    let mut session = Incremental::default();
    let src = "our leaf x = x\nour pipe x = leaf x\nsay (pipe 1)";
    let (pure, _) = compare(&mut session, src);
    let (effectful, out) = compare(
        &mut session,
        &src.replace("leaf x = x", "leaf x = { say 9; x }"),
    );
    assert_ne!(pure, effectful);
    assert_eq!(out, "9\n1\n");
    assert_eq!(session.stats().reused, 0);
}

#[test]
fn weak_bindings_require_a_new_graph() {
    let mut session = Incremental::default();
    let src = "my id x = x\nmy p = id id\nour f x = p x\nsay (f 1)";
    compare(&mut session, src);
    compare(&mut session, &src.replace("f 1", "f true"));
    assert_eq!(session.stats().cached, 0);
}

// One warm-up, then three alternating pairs at a fixed fan-out. Include
// parsing, public type projection and code generation, exclude VM time.
#[test]
#[ignore = "paired edit measurement"]
fn paired_edits() {
    use std::{fmt::Write, time::Instant};
    let mut src = String::from("our leaf x = 1\n");
    for i in 0..1023 {
        writeln!(src, "our f{i} x = leaf x").unwrap();
    }
    src.push_str("say (f1022 0)");
    let sources: [Arc<str>; 2] = [src.clone().into(), src.replacen(" = 1", " = 2", 1).into()];
    let lib = Prelude::standard().unwrap();
    let mut session = Incremental::default();
    for i in 0..4 {
        let src = &sources[i % 2];
        let batch = || {
            let start = Instant::now();
            let image = lib.inspect_script(src.clone()).unwrap();
            (start.elapsed(), image)
        };
        let mut edit = || {
            let start = Instant::now();
            let image = session.inspect_script(src.clone()).unwrap();
            (start.elapsed(), image)
        };
        let ((b, (bimage, bt)), (e, (eimage, et))) = if i % 2 == 0 {
            (batch(), edit())
        } else {
            let edited = edit();
            (batch(), edited)
        };
        assert_eq!(bt, et);
        assert_eq!(bt.len(), 1024);
        let (mut x, mut y) = (Vec::new(), Vec::new());
        assert_eq!(
            bimage.run(&mut x, 256).unwrap(),
            eimage.run(&mut y, 256).unwrap()
        );
        assert_eq!(x, y);
        assert_eq!(y, format!("{}\n", i % 2 + 1).as_bytes());
        if i > 0 {
            assert_eq!(session.stats().reused, 1023);
        }
        println!(
            "pair {i} batch_us={} edit_us={} {:?}",
            b.as_micros(),
            e.as_micros(),
            session.stats()
        );
    }
}

#[test]
fn document_changes_reuse_dictionaries_but_render_fresh_text() {
    let mut session = Incremental::default();
    let src = include_str!("../../../notes/verification/2026-12-16-type-sharing/quotation.yu");
    let (_, before) = compare(&mut session, src);
    assert_eq!(session.stats().reused_dictionaries, 0);
    let (_, after) = compare(&mut session, &src.replace("前", "冒頭"));
    assert_eq!(after, before.replace("前", "冒頭"));
    assert!(
        session.stats().reused_dictionaries > 0,
        "{:?}",
        session.stats()
    );
}

#[test]
fn body_edit_can_change_dependencies_without_changing_the_header() {
    let mut session = Incremental::default();
    let src = "our choose x = one x\nour one x = 1\nour two x = false\nour dependent x = choose x\nsay (dependent 0)";
    compare(&mut session, src);
    let switched = src.replacen("one x", "two x", 1);
    let (_, out) = compare(&mut session, &switched);
    assert_eq!(out, "false\n");
    assert_eq!(session.stats().reused, 2);
    let (_, out) = compare(&mut session, &switched.replace("false", "true"));
    assert_eq!(out, "true\n");
    assert_eq!(session.stats().reused, 3);
}

mod manuscript_edits {
    use super::*;
    use std::path::Path;
    use yu_core::effect::nominal::syntax::script::ManuscriptSession;

    const SOURCE: &str = include_str!("../../../examples/yumark_math.yu");

    fn compare(session: &mut ManuscriptSession, source: &str, reused: bool) -> String {
        let path = Path::new("paper.yu");
        let (mut a, mut b) = (Vec::new(), Vec::new());
        let (script, hit) = session
            .compile(source.into(), |s| a.push(s.to_owned()))
            .unwrap();
        assert_eq!(hit, reused, "{}", source.rsplit_once("\n...\n").unwrap().1);
        let batch = Prelude::standard()
            .unwrap()
            .compile_with_math_literals(source.into(), path, "html", "site", |s| {
                b.push(s.to_owned())
            })
            .unwrap();
        assert_eq!(a, b);
        let (mut x, mut y) = (Vec::new(), Vec::new());
        assert_eq!(
            script.run(&mut x, 256).unwrap(),
            batch.run(&mut y, 256).unwrap()
        );
        assert_eq!(x, y);
        String::from_utf8(x).unwrap()
    }

    fn session() -> ManuscriptSession {
        ManuscriptSession::new(Path::new("paper.yu"), "html", "site")
    }

    #[test]
    fn update_moves_sites_and_reexecutes_actions_on_each_render() {
        let mut editor = session();
        let header = include_str!("fixtures/yumark_sites.yu").replace(
            "escape s\nimpl RenderBlock",
            "f.site + escape s\nimpl RenderBlock",
        );
        let base = format!(
            r#"{header}
my word () = {{ say "tick"; "!" }}
my book = manuscript::get()
say ((html {{site:"",}}).render book)
say ((html {{site:"",}}).render book)
...
"#
        );
        let revision = |s: &str| format!("{base}{s}");
        for (i, body) in [
            r#"前\word()$x$。"#,
            r#"序文\word()$y+1$です。"#,
            r#"序文\word()$y+1$です。"#,
            r#"前\word()$x$。"#,
        ]
        .into_iter()
        .enumerate()
        {
            let output = compare(&mut editor, &revision(body), i != 0);
            assert_eq!(output.matches("tick").count(), 2);
            assert_eq!(output.matches("text:").count(), 4);
        }
        let invalid = revision("文中の\\missing()。");
        let e = editor
            .compile(invalid.clone().into(), |_| {})
            .err()
            .unwrap();
        assert_eq!(&invalid[e.range], "missing");
        compare(&mut editor, &revision(r#"後\word()$x$。"#), true);
        // A new overlapping dictionary in the prefix must be diagnosed
        // even when every leaf is unchanged. Retain the last good image.
        let duplicate = revision(r#"後\word()$x$。"#).replace(
            "impl RenderBlock html str:",
            "impl RenderInline html str:\n    type effects = []\n    our f.render_inline s = s\nimpl RenderBlock html str:",
        );
        let err = editor
            .compile(duplicate.clone().into(), |_| {})
            .err()
            .unwrap();
        let cold = Prelude::standard()
            .unwrap()
            .compile_with_math_literals(
                duplicate.into(),
                Path::new("paper.yu"),
                "html",
                "site",
                |_| {},
            )
            .err()
            .unwrap();
        assert_eq!(format!("{err:?}"), format!("{cold:?}"));
        compare(&mut editor, &revision(r#"後\word()$x$。"#), true);
        // A changed dictionary body and a changed application must not hit.
        let changed = revision(r#"後\word()$x$。"#).replace("tick", "tock");
        assert_eq!(
            compare(&mut editor, &changed, false)
                .matches("tock")
                .count(),
            2
        );
        compare(
            &mut editor,
            &changed.replace(r"\word()", r#"\escape("a")"#),
            false,
        );
    }

    #[test]
    fn a_document_argument_rebinds_its_sites_but_keeps_the_enclosing_call() {
        let mut editor = session();
        let header =
            include_str!("fixtures/yumark_sites.yu").replace("= escape s", "= f.site + escape s");
        let prefix = format!(
            r#"{header}
my wrap tag d = {{ say tag; d (html {{site:"",}}) }}
my other tag d = {{ say tag; d (html {{site:"",}}) }}
say ((html {{site:"",}}).render (manuscript::get()))
...
"#
        );
        for (cmd, tag, body, hit) in [
            ("wrap", "a", "前 $x$。\n\n$$x+1$$\n\n後", false),
            ("wrap", "a", "日本語 $x/y$。\n\n$$x+12$$\n\n次", true),
            ("wrap", "b", "日本語 $x/y$。\n\n$$x+12$$\n\n次", false),
            ("other", "b", "日本語 $x/y$。\n\n$$x+12$$\n\n次", false),
            ("other", "b", "前と後", false),
            ("other", "b", "改訂", true),
            ("other", "b", r#"改訂\escape("x")"#, false),
            ("other", "b", r#"改訂\escape("y")"#, false),
        ] {
            let src = format!(r#"{prefix}\{cmd}("{tag}"){{{body}}}"#);
            let result = compare(&mut editor, &src, hit);
            assert!(result.starts_with(&format!("{tag}\n")));
            assert!(result.contains("text:"));
        }
    }

    #[test]
    fn nested_and_sibling_arguments_rebind_their_own_source_positions() {
        let mut editor = session();
        let header =
            include_str!("fixtures/yumark_sites.yu").replace("= escape s", "= f.site + escape s");
        let base = format!(
            r#"{header}
my frame tag d = {{ say tag; d(html {{site:"",}}) }}
my pair a b = a(html {{site:"",}}) + b(html {{site:"",}})
say ((html {{site:"",}}).render (manuscript::get()))

...

"#
        );
        let nested = r#"\frame("out"){A\frame("in")[内側]B}"#;
        let pair = r"\pair[題]{本文}";
        let changed = nested.replace("内側", "🌊編集");
        let other = nested.replace("\"in\"", "\"alt\"");
        for (prefix, call, reuse) in [
            ("序", nested, false),
            ("改訂版の序", nested, true),
            ("序", &changed, true),
            ("序", &other, false),
            ("序", pair, false),
            ("改訂版の序", pair, true),
            ("改訂版の序", r"\pair[改題🌊]{本文}", true),
            ("改訂版の序", r"\pair[改題🌊]{改訂後}", true),
            ("序", r#"\pair[題]{文\escape("x")}"#, false),
        ] {
            let output = compare(&mut editor, &format!("{base}{prefix}\n\n{call}"), reuse);
            assert!(output.contains("text:"));
        }
    }

    #[test]
    fn identical_siblings_keep_distinct_slots_in_source_order() {
        let mut editor = session();
        let header =
            include_str!("fixtures/yumark_sites.yu").replace("= escape s", "= f.site + escape s");
        // The writer can render the arguments in a different order, or twice.
        let base = format!(
            r#"{header}
my show d = d(html {{site:"",}})
my trio a b c = show b + show c + show a + show b
say ((html {{site:"",}}).render (manuscript::get()))

...

"#
        );
        for (call, reuse) in [
            (r"\trio[同][同]{同}", false),
            (r"\trio[同][同]{三つ目}", true),
            (r"\trio[一][二🌊]{三つ目}", true),
            (r"\trio[一][二🌊][三つ目]", false),
            (r"\trio[一][二🌊][三つ目]", true),
            (r"\trio[一 $x$][二][三]", false),
            (r"\trio[先頭 $x+1$][二][三]", true),
            (r"\trio[一][二 $x+1$][三]", false),
            (r#"\trio[一][二\escape("x")][三]"#, false),
            (r#"\trio[一][二\escape("y")][三]"#, false),
        ] {
            compare(&mut editor, &format!("{base}{call}"), reuse);
        }
    }

    #[test]
    fn formula_values_change_but_structure_and_embedded_code_invalidate() {
        let mut editor = session();
        let (prefix, _) = SOURCE.split_once("\n...\n").unwrap();
        let source = |body: &str| format!("{prefix}\n...\n{body}");
        for (body, hit) in [
            ("A $x$.\n\n$$x+1$$", false),
            ("B $x/y$.\n\n$$sqrt(x)$$", true),
            ("C $x$.\n\n$$cases(x & x>0, 0 & \"other\")$$", true),
            ("$x$\n\n$$x+1$$", false),
            // Extra plain paragraphs are inputs between the same two
            // computations. Adding another formula still changes the code.
            ("$x$\n\n$$x+1$$\n\n別の段落", true),
            ("前\n\n$x$\n\n間\n\n$$x+1$$", true),
            ("$x$\n\n$$x+1$$", true),
            ("$x$\n\n$$x+1$$\n\n$$y$$", false),
            (
                r"\my id x = x;
$id(x)$",
                false,
            ),
            (
                r"\my id x = x;
$id(y)$",
                false,
            ),
        ] {
            compare(&mut editor, &source(body), hit);
        }
    }
}

#[test]
fn editing_call_style_keeps_the_same_inferred_interface_and_output() {
    let mut session = Incremental::default();
    for (division, call) in [
        ("builtin::int_div s.n i", "weighted s 2"),
        ("builtin::int_div s.n: i", "weighted s: 2"),
        ("builtin::int_div(s.n, i)", "weighted(s, 2)"),
        ("builtin::int_div(s.n)(i)", "weighted s 2"),
    ] {
        let src = format!(
            "struct scale {{n:int}}
my weighted(s: scale, i: int) = {division}
our below(s: scale, limit) = {{ my w = {call}; w < limit }}
my factor = scale {{n:9,}}
say: below factor 5
say: below factor 4"
        );
        let (types, output) = compare(&mut session, &src);
        assert_eq!(output, "true\nfalse\n");
        assert_eq!(
            types,
            [("below".into(), Some("scale -> float -> bool".into()))]
        );
    }
}

#[test]
fn shifting_a_recursive_wrapper_preserves_its_computed_capture() {
    let mut session = Incremental::default();
    let source = r"our go(n: int, f: () -> int): int = if n == 0: f() else:
    my saved = { say: n; n + 1 }
    go(n - 1, \() -> f() * 10 + saved)
say: go(3, \() -> 7)";
    assert_eq!(compare(&mut session, source).1, "3\n2\n1\n7432\n");
    let shifted = format!("// Shift the same definition without editing its body.\n{source}");
    assert_eq!(compare(&mut session, &shifted).1, "3\n2\n1\n7432\n");
}

#[test]
fn changing_only_a_later_write_recomputes_the_empty_cells_layout() {
    let mut session = Incremental::default();
    for (row, expected) in [
        ("(i,i+1)", "[(0, 1), (1, 2)]\n"),
        ("[[i],[]]", "[[[0], []], [[1], []]]\n"),
        ("i", "[0, 1]\n"),
        ("(i,i+1)", "[(0, 1), (1, 2)]\n"),
    ] {
        let src = format!("my $xs = []\n&xs = (0..<2).fold $xs (\\a i -> a+[{row}])\nsay $xs");
        let (_, printed) = compare(&mut session, &src);
        assert_eq!(printed, expected);
    }
}

#[test]
fn edits_rebuild_result_dictionaries_and_constructor_heads() {
    let mut session = Incremental::default();
    let src = r#"role Zero 'a:
    our zero: () -> 'a
impl Zero int:
    our zero () = 0
impl Zero str:
    our zero () = "s"
my f () = Zero::zero ()
our read (): int = f ()
say: read ()"#;
    assert_eq!(compare(&mut session, src).1, "0\n");
    let text = src.replace("read (): int", "read (): str");
    assert_eq!(compare(&mut session, &text).1, "s\n");
    let shifted = format!("my before = 7\n{text}");
    assert_eq!(compare(&mut session, &shifted).1, "s\n");
    assert_eq!(
        compare(&mut session, &shifted.replace("\"s\"", "\"after\"")).1,
        "after\n"
    );
    assert!(
        session
            .inspect_script(src.replace("read (): int", "read (): bool").into())
            .is_err()
    );
    let keep = "our keep (x:'f 'a): 'f 'a = x\nsay: keep [1]";
    assert_eq!(compare(&mut session, keep).1, "[1]\n");
    assert_eq!(
        compare(&mut session, &keep.replace("[1]", "(just true)")).1,
        "just true\n"
    );
    assert!(
        session
            .inspect_script(keep.replace("'f 'a", "'f 'a 'b").into())
            .is_err()
    );
}

#[test]
fn changing_a_later_demand_changes_storage_without_editing_the_producer() {
    let source = r#"struct user_id {raw:int}
cast(x:int): user_id = user_id {raw:x+10}
cast(x:user_id): int = x.raw
pub xs=[1]
my alias=xs
pub ys:list user_id=alias
my n:int=ys[0]
say n"#;
    let mut session = Incremental::default();
    let (initial, out) = compare(&mut session, source);
    assert_eq!(out, "11\n");
    let as_int = source.replace("ys:list user_id", "ys:list int");
    let (integer, out) = compare(&mut session, &as_int);
    assert_eq!(out, "1\n");
    assert_ne!(initial[0], integer[0]);
    let bad = source.replace("ys:list user_id", "ys:list bool");
    let batch = Prelude::standard()
        .unwrap()
        .inspect_script(bad.clone().into())
        .err()
        .unwrap();
    assert_eq!(session.inspect_script(bad.into()).err().unwrap(), batch);
    assert_eq!(compare(&mut session, source), (initial, "11\n".into()));
}

#[test]
fn changing_a_shared_use_rechecks_which_inputs_need_a_conversion() {
    let concat = r#"struct user_id {raw:int}
cast(x:int): user_id = user_id {raw:x+10}
cast(x:user_id): int = x.raw
pub a=[1]
my b=[2]
my both=a+b
my fixed:list user_id=b
my n:int=a[0]
say n"#;
    let mut session = Incremental::default();
    let (shared, out) = compare(&mut session, concat);
    assert_eq!(out, "11\n");
    // Reading two inputs in a tuple keeps their element types independent.
    let pair = concat.replace("a+b", "(a,b)");
    let (independent, out) = compare(&mut session, &pair);
    assert_eq!(out, "1\n");
    assert_ne!(shared, independent);
    assert_eq!(compare(&mut session, concat), (shared, "11\n".into()));
}

#[test]
fn changing_a_role_default_rechecks_the_dictionary_that_inherits_it() {
    let source = r#"role Eq 'a:
    our a.eq: 'a -> bool
    our a.ne b = not (a.eq b)
impl Eq int:
    our x.eq y = x == y
say: (1).ne 2"#;
    let mut session = Incremental::default();
    assert_eq!(compare(&mut session, source).1, "true\n");
    let edited = source.replace("not (a.eq b)", "a.eq b");
    assert_eq!(compare(&mut session, &edited).1, "false\n");
    let bad = edited.replace("x == y", "x + y");
    let batch = Prelude::standard()
        .unwrap()
        .inspect_script(bad.clone().into())
        .err()
        .unwrap();
    assert_eq!(session.inspect_script(bad.into()).err().unwrap(), batch);
    assert_eq!(compare(&mut session, source).1, "true\n");
}
