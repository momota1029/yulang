use super::super::super::super::yumark::{self, Document, Leaf};
use super::*;

pub(super) fn compare(s: &mut Incremental, source: &str) -> String {
    let lib = Prelude::standard().unwrap();
    let (script, types) = s
        .inspect_script(source.into())
        .unwrap_or_else(|e| panic!("{source}: {e:?}"));
    let (batch, expected) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(types, expected);
    let surface = lib.surface(source.into()).unwrap();
    let actual = &s.previous.surface.as_ref().unwrap().1;
    assert_eq!(actual.root.green(), surface.root.green());
    assert_eq!(actual.root.text().to_string(), source);
    assert_eq!(
        serde_json::to_vec(script.code.image()).unwrap(),
        serde_json::to_vec(batch.code.image()).unwrap()
    );
    let (mut a, mut b) = (Vec::new(), Vec::new());
    assert_eq!(
        script.run(&mut a, 256).unwrap(),
        batch.run(&mut b, 256).unwrap()
    );
    assert_eq!(a, b);
    String::from_utf8(a).unwrap()
}

#[test]
fn literals_share_lexical_targets_but_body_edits_resolve_again() {
    let mut s = Incremental::default();
    let src = "our relay x = leaf x\nour leaf x = 1\nour peer x = 8\nsay (relay 0)";
    for (i, value) in ["1", "2", "203", "20", "0"].into_iter().enumerate() {
        assert_eq!(
            compare(&mut s, &src.replace("= 1", &format!("= {value}"))),
            format!("{value}\n")
        );
        let st = s.stats();
        assert_eq!(st.reused_syntax, i > 0, "{st:?}");
        if i > 0 {
            assert_eq!((st.reused_names, st.reused_edges), (3, 1));
        }
    }
    let switched = src.replace("= 1", "= 0").replace("= leaf x", "= peer x");
    assert_eq!(compare(&mut s, &switched), "8\n");
    assert!(!s.stats().reused_syntax);
    assert_eq!((s.stats().reused_names, s.stats().reused_edges), (3, 0));
    assert_eq!(compare(&mut s, &switched.replace("peer", "other")), "8\n");
    assert_eq!(s.stats().reused_names, 0);
}

#[test]
fn strings_rebase_positions_and_invalid_edits_never_publish() {
    let mut s = Incremental::default();
    let src = "my word = \"あ\"\nsay word\nsay 3";
    compare(&mut s, src);
    for text in ["い", "いろ", "hello world", "😀"] {
        assert_eq!(
            compare(&mut s, &src.replace("あ", text)),
            format!("{text}\n3\n")
        );
        assert!(s.stats().reused_syntax, "{text}");
    }
    let lib = Prelude::standard().unwrap();
    for bad in [
        src.replace("あ\"", "x"),
        src.replace("あ", "%{missing}"),
        src.replace("say 3", "say ?"),
    ] {
        let a = s.inspect_script(bad.clone().into()).err().unwrap();
        let b = lib.inspect_script(bad.into()).err().unwrap();
        assert_eq!(format!("{a:?}"), format!("{b:?}"));
        assert!(!s.stats().reused_syntax);
    }
    assert_eq!(compare(&mut s, src), "あ\n3\n");
    assert!(s.stats().reused_syntax);
    assert_eq!(compare(&mut s, &src.replace("あ", "x\\ny")), "x\ny\n3\n");
    assert!(!s.stats().reused_syntax);
}

#[test]
fn changed_quote_uses_the_new_text_in_the_original_join_order() {
    let mut s = Incremental::default();
    let src = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../notes/verification/2026-12-16-type-sharing/quotation.yu"
    ));
    let src = src.replace("前\\eq;後", &format!("前{}後", "\\eq;文".repeat(18)));
    let before = compare(&mut s, &src);
    let after = compare(&mut s, &src.replace("前", "冒頭"));
    assert!(s.stats().reused_syntax);
    assert_eq!(after, before.replace("前", "冒頭"));
    assert!(s.stats().reused_dictionaries > 0);
    assert_eq!(s.stats().reused_quotes, 1, "{:?}", s.stats());
}

pub(super) fn quote(n: usize) -> String {
    format!(
        "our doc = '[{}中央{}]",
        "字\\a;".repeat(n),
        "\\a;後".repeat(n)
    )
}

#[test]
fn many_children_share_untouched_groups_and_keep_new_offsets() {
    let lib = Prelude::standard().unwrap();
    let src = quote(600);
    let edited = src.replace("中央", "真ん中");
    let old = lib.surface(src.clone().into()).unwrap();
    let new = old.edit(&src, &edited).unwrap();
    let batch = lib.surface(edited.clone().into()).unwrap();
    assert_eq!(new.root.green(), batch.root.green());
    let doc = |s: &Surface| s.root.descendants().find(|n| n.kind() == K::YmDoc).unwrap();
    let first = doc(&old).first_child().unwrap();
    let again = doc(&new).first_child().unwrap();
    assert!(std::ptr::eq(first.green().as_ref(), again.green().as_ref()));
    assert!(
        doc(&new)
            .descendants()
            .filter(|n| n.kind() == K::YmDoc)
            .all(|n| n.green().children().len() <= 32)
    );
    let Document::Inline(leaves) = yumark::quotation(&doc(&new).parent().unwrap()).unwrap() else {
        panic!()
    };
    assert_eq!(leaves.len(), 2401);
    for leaf in leaves {
        match leaf {
            Leaf::Text { value, span } => assert_eq!(value, &edited[span]),
            Leaf::Embedded(n) => assert_eq!(
                &edited[std::ops::Range::<usize>::from(n.text_range())],
                "\\a;"
            ),
        }
    }
    for changed in [
        src.replace("中央", "**強**"),
        src.replace("中央", "\\b;"),
        src.replace("中央", "上\n下"),
    ] {
        assert!(old.edit(&src, &changed).is_none());
    }
}

#[test]
#[ignore = "paired surface and name reuse measurement"]
fn paired_front() {
    use std::{fmt::Write, time::Instant};
    let mut src = String::from("our leaf x = 1\n");
    for i in 0..1023 {
        writeln!(src, "our f{i} x = leaf x").unwrap();
    }
    src.push_str("say (f1022 0)");
    let inputs: [Arc<str>; 2] = [src.clone().into(), src.replacen(" = 1", " = 2", 1).into()];
    let mut base = Incremental::default();
    let mut edit = Incremental::default();
    for i in 0..4 {
        let src = &inputs[i % 2];
        let run = |session: &mut Incremental, reuse| {
            let start = Instant::now();
            let pair = session.inspect_with(src.clone(), true, reuse).unwrap();
            (start.elapsed().as_micros(), pair)
        };
        let ((a, (x, xt)), (b, (y, yt))) = if i % 2 == 0 {
            (run(&mut base, false), run(&mut edit, true))
        } else {
            let second = run(&mut edit, true);
            (run(&mut base, false), second)
        };
        assert_eq!(xt, yt);
        assert_eq!(xt.len(), 1024);
        assert_eq!(
            serde_json::to_vec(x.code.image()).unwrap(),
            serde_json::to_vec(y.code.image()).unwrap()
        );
        let (mut u, mut v) = (Vec::new(), Vec::new());
        assert_eq!(x.run(&mut u, 256).unwrap(), y.run(&mut v, 256).unwrap());
        assert_eq!(u, v);
        assert_eq!(v, format!("{}\n", i % 2 + 1).as_bytes());
        if i > 0 {
            assert_eq!(base.stats().reused, 1023);
            let st = edit.stats();
            assert_eq!(
                (st.reused, st.reused_names, st.reused_edges),
                (1023, 1024, 1023)
            );
            assert!(st.reused_syntax && !base.stats().reused_syntax);
        }
        println!(
            "pair {i} full_front_us={a} edited_us={b} {:?}",
            edit.stats()
        );
    }
}

#[test]
#[ignore = "paired projection of a large quote, excluding inference and rendering"]
fn paired_quote() {
    use std::time::Instant;
    let lib = Prelude::standard().unwrap();
    let src = quote(8192);
    let texts: [Arc<str>; 2] = [src.clone().into(), src.replace("中央", "真ん中").into()];
    let mut last = lib.surface(texts[1].clone()).unwrap();
    for i in 0..4 {
        let text = &texts[i % 2];
        let time = |f: &dyn Fn() -> Surface| {
            let start = Instant::now();
            let result = f();
            (start.elapsed().as_nanos(), result)
        };
        let full = || lib.surface(text.clone()).unwrap();
        let edit = || last.edit(&texts[1 - i % 2], text).unwrap();
        let ((a, x), (b, y)) = if i % 2 == 0 {
            (time(&full), time(&edit))
        } else {
            let second = time(&edit);
            (time(&full), second)
        };
        assert_eq!(x.root.green(), y.root.green());
        println!("pair {i} full_ns={a} edit_ns={b} bytes={}", text.len());
        last = y;
    }
}

#[test]
fn reference_edits_preserve_the_identifier_and_lexical_boundaries() {
    let lib = Prelude::standard().unwrap();
    for src in [
        r"our doc = '[前\name;後]",
        r"our doc = '{\name}",
        r"our doc = '[\name(1);]",
    ] {
        let before = lib.surface(src.into()).unwrap();
        let at = src.find("name").unwrap();
        assert!(before.splice(at..at + 4, r"\other").is_none());
        assert!(before.splice(at..at, r"\").is_none());
        for name in [
            "new_name", "_", "℘", "a\u{301}", "項目3", "net", "file", "clock",
        ] {
            let text = src.replace("name", name);
            let updated = before.edit(src, &text).unwrap();
            let batch = lib.surface(text.into()).unwrap();
            assert_eq!(updated.root.green(), batch.root.green(), "{name}");
            assert_eq!(
                (updated.files, updated.net, updated.time),
                (batch.files, batch.net, batch.time)
            );
        }
        for invalid in [
            "", "assert", "loop", "9", "f()", "a;b", "a b", "x\n", "x}", "\u{301}",
        ] {
            assert!(
                before.edit(src, &src.replace("name", invalid)).is_none(),
                "{invalid:?}"
            );
        }
    }
}

#[test]
#[ignore = "paired large document syntax and location only"]
fn paired_reference_path() {
    use std::time::Instant;
    let lib = Prelude::standard().unwrap();
    let src = quote(8192);
    let start = src.find(r"中央\a;").unwrap() + "中央".len();
    let texts: [Arc<str>; 2] = [src.replace(r"中央\a;", r"中央\数式;").into(), src.into()];
    let names = [r"\数式;", r"\a;"];
    let mut last = lib.surface(texts[1].clone()).unwrap();
    for pair in 0..4 {
        let i = pair % 2;
        let full = || {
            let now = Instant::now();
            let fresh = lib.surface(texts[i].clone()).unwrap();
            (now.elapsed().as_nanos(), fresh)
        };
        let edit = || {
            let now = Instant::now();
            let u = last
                .splice(start..start + names[1 - i].len(), names[i])
                .unwrap();
            let Change::Reference(name) = u.change else {
                panic!()
            };
            let doc = name
                .ancestors()
                .find(|n| n.kind() == K::InlineDocumentExpression)
                .unwrap();
            let index = yumark::piece_index(&doc, &name).unwrap();
            (now.elapsed().as_nanos(), u.surface, index)
        };
        let ((a, x), (b, y, index)) = if i == 0 {
            (full(), edit())
        } else {
            let second = edit();
            (full(), second)
        };
        assert_eq!(x.root.green(), y.root.green());
        let doc = x
            .root
            .descendants()
            .find(|n| n.kind() == K::InlineDocumentExpression)
            .unwrap();
        let mut indices = Vec::new();
        yumark::indexed_run(&doc, |k| indices.push(k)).unwrap();
        assert_eq!(indices[8192], index);
        println!(
            "path {pair} full_ns={a} path_ns={b} bytes={}",
            texts[i].len()
        );
        last = y;
    }
}

#[test]
fn removing_text_can_attach_the_next_group_to_the_previous_block() {
    let lib = Prelude::standard().unwrap();
    for head in [r"\wrap{本文}", r"[題]:wrap{本文}"] {
        let src = format!("our doc = '{{{head}\n前[次]:view}}");
        let old = lib.surface(src.clone().into()).unwrap();
        let at = src.find('前').unwrap();
        let end = at + '前'.len_utf8();
        let changed = src.replace('前', " ");
        let reparsed = lib.surface(changed.clone().into()).unwrap();
        let refs = |s: &Surface| {
            s.root
                .descendants()
                .filter(|n| n.kind() == K::YmInlineRef)
                .count()
        };
        assert_eq!((refs(&old), refs(&reparsed)), (2, 1));
        assert!(old.edit(&src, &changed).is_none(), "{head}");
        assert!(old.splice(at..end, " ").is_none(), "{head}");
        let ordinary = src.replace('前', "字");
        let updated = old.edit(&src, &ordinary).unwrap();
        let batch = lib.surface(ordinary.into()).unwrap();
        assert_eq!(updated.root.green(), batch.root.green());
    }
}

#[test]
fn fresh_function_rekeys_the_whole_component_and_its_callers() {
    let base = "our leaf x = 1\nour relay x = leaf x\nsay (relay 0)";
    for at in [
        0,
        base.find("our relay").unwrap(),
        base.find("say").unwrap(),
        base.len(),
    ] {
        let mut s = Incremental::default();
        assert_eq!(compare(&mut s, base), "1\n");
        let mut next = base.to_owned();
        next.insert_str(
            at,
            if at == base.len() {
                "\nour extra y = relay y"
            } else {
                "our extra y = relay y\n"
            },
        );
        assert_eq!(compare(&mut s, &next), "1\n");
        let st = s.stats();
        assert_eq!((st.solved, st.reused), (1, 2), "{st:?}");
        assert_eq!((st.reused_edges, st.reused_objects), (0, 0));
        // Both the member ordinals and the dependency keys now refer to next.
        assert_eq!(compare(&mut s, &next.replace("= 1", "= 20000")), "20000\n");
        assert_eq!((s.stats().solved, s.stats().reused), (1, 2));
        assert_eq!(compare(&mut s, &next.replace("= 1", "= false")), "false\n");
        assert_eq!((s.stats().solved, s.stats().reused), (3, 0));
    }
}

#[test]
fn one_insertion_can_separate_mutually_recursive_members() {
    let mut s = Incremental::default();
    let base = "our a x = b x\nour b x = a x\nour c x = x";
    compare(&mut s, base);
    compare(&mut s, &base.replace("our b", "our extra y = 1\nour b"));
    assert_eq!((s.stats().solved, s.stats().reused), (1, 2));
}

#[test]
fn appended_function_after_a_repl_boundary_reuses_earlier_functions() {
    let mut s = Incremental::default();
    let first = "our a x = 3\n";
    compare(&mut s, first);
    let second = format!("{first}()\nour b x = a x\n");
    compare(&mut s, &second);
    assert_eq!((s.stats().solved, s.stats().reused), (1, 1));
    let third = format!("{second}()\nour c x = b x\n");
    compare(&mut s, &third);
    assert_eq!((s.stats().solved, s.stats().reused), (1, 2));
    assert_eq!(compare(&mut s, &format!("{third}()\nsay (c 0)\n")), "3\n");
}

#[test]
fn insertion_cannot_capture_a_prelude_name_or_change_existing_code() {
    let mut s = Incremental::default();
    let base = "our leaf x = 7\nour emit x = say x\nemit (leaf 0)";
    assert_eq!(compare(&mut s, base), "7\n");
    assert_eq!(compare(&mut s, &format!("{base}\nmy say x = x")), "");
    assert_eq!(s.stats().reused, 0);

    for (before, after) in [
        ("our a x = x", "our b y = y\nour a x = false"),
        ("our a x = x", "our a x = x\nour b y = y\nour c z = z"),
        ("our a x = x + 1", "our a x = x + 1\nour b y = y"),
    ] {
        compare(&mut s, before);
        compare(&mut s, after);
        assert_eq!(s.stats().reused, 0, "{after}");
    }
}
