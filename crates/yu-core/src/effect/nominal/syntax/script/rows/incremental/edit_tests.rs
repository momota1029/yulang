use super::super::super::bindings::Declaration;
use super::*;
mod declarations;
mod edges;
mod sharing;

const DOC: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../notes/verification/2026-12-16-type-sharing/quotation.yu"
));

fn assert_output(s: &Script, t: &Script) -> String {
    assert_eq!(
        serde_json::to_vec(s.code.image()).unwrap(),
        serde_json::to_vec(t.code.image()).unwrap()
    );
    let (mut x, mut y) = (Vec::new(), Vec::new());
    assert_eq!(s.run(&mut x, 512).unwrap(), t.run(&mut y, 512).unwrap());
    assert_eq!(x, y);
    String::from_utf8(x).unwrap()
}

fn change(s: &mut Incremental, src: &mut String, from: &str, to: &str) -> String {
    let start = src.rfind(from).unwrap();
    let r = start..start + from.len();
    src.replace_range(r.clone(), to);
    let (script, types) = s.inspect_edit(r, to).unwrap();
    let lib = Prelude::standard().unwrap();
    let (batch, expected) = lib.inspect_script(src.as_str().into()).unwrap();
    assert_eq!(types, expected);
    let cached = &s.previous.surface.as_ref().unwrap().1.root;
    assert_eq!(
        cached.green(),
        lib.surface(src.as_str().into()).unwrap().root.green()
    );
    assert_eq!(cached.text().to_string(), *src);
    assert_output(&script, &batch)
}

#[test]
fn ranges_are_relative_to_the_last_success_even_after_diagnostics() {
    let mut s = Incremental::default();
    assert_eq!(s.inspect_edit(0..0, "").err(), Some(EditError::NoSnapshot));
    let mut src = String::from("my name = \"本文\"\nsay name\nsay 2");
    s.inspect_script(src.as_str().into()).unwrap();
    assert_eq!(change(&mut s, &mut src, "本文", "文字列"), "文字列\n2\n");
    assert!(s.stats().reused_syntax);
    let start = src.find("文字列").unwrap();
    for range in [
        start + 1..start + 2,
        start + 1..start + 1,
        start..start - 1,
        0..src.len() + 1,
    ] {
        assert_eq!(
            s.inspect_edit(range, "!").err(),
            Some(EditError::InvalidRange)
        );
    }
    for bad in ["\"", "%{unknown}"] {
        let mut fail = src.clone();
        fail.insert_str(start, bad);
        let expected = Prelude::standard()
            .unwrap()
            .inspect_script(fail.into())
            .err()
            .unwrap();
        assert_eq!(
            s.inspect_edit(start..start, bad).err(),
            Some(EditError::Compile(expected))
        );
    }
    assert_eq!(change(&mut s, &mut src, "字", ""), "文列\n2\n");
    assert!(s.stats().reused_syntax);
    assert_eq!(change(&mut s, &mut src, "", "3"), "文列\n23\n");
    assert!(s.stats().reused_syntax);
    assert_eq!(change(&mut s, &mut src, "23", "(2 + 1)"), "文列\n3\n");
    assert!(!s.stats().reused_syntax);
}

#[test]
fn paragraph_changes_and_new_embeddings_recheck_the_document() {
    let mut s = Incremental::default();
    let mut src = DOC.replace(r"前\eq;後", r"前\eq;");
    s.inspect_script(src.as_str().into()).unwrap();
    assert!(change(&mut s, &mut src, "前", "始め").contains("<p>"));
    assert_eq!(s.stats().reused_quotes, 1);
    assert_eq!(change(&mut s, &mut src, "始め", " "), "<p>eq</p>\n");
    assert_eq!(s.stats().reused_quotes, 0);
    assert!(change(&mut s, &mut src, r" \eq;", r"本文\eq;").contains("<span>本文</span>"));
    assert_eq!(s.stats().reused_quotes, 0);
    let out = change(&mut s, &mut src, "本文", r"本文\eq;");
    assert_eq!(out.matches("<span>eq</span>").count(), 2);
    assert_eq!(s.stats().reused_quotes, 0);
}

#[test]
fn reuse_keeps_new_text_and_every_rendering_effect() {
    let mut src = DOC.replace(
        "type effects = []\n    our f.join_inline l r = \"(\" + l + \"|\" + r + \")\"",
        "type effects = [out]\n    our f.join_inline l r = { say l; \"(\" + l + \"|\" + r + \")\" }");
    src.push_str("\nsay (doc (html {tag:0,}))");
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    let out = change(&mut s, &mut src, "前", "先頭");
    assert_eq!(s.stats().reused_quotes, 1);
    assert_eq!(out.matches("<span>先頭</span>").count(), 4);
    assert_eq!(out.lines().count(), 6);
    assert!(s.previous.surface.as_ref().unwrap().0.is_none());
    let next = src.replace("先頭", "題");
    let (script, ty) = s.inspect_script(next.as_str().into()).unwrap();
    let (batch, expected) = Prelude::standard()
        .unwrap()
        .inspect_script(next.into())
        .unwrap();
    assert_eq!(ty, expected);
    assert_eq!(assert_output(&script, &batch), out.replace("先頭", "題"));
    assert_eq!(s.stats().reused_quotes, 1);
}

#[test]
#[ignore = "paired retrieval of quoted type inputs and range splice"]
fn paired_range() {
    use std::time::Instant;
    // The old API starts with a preallocated full string and includes
    // the previous incremental parser and dictionary reuse.
    let input = DOC.replace(
        r"前\eq;後",
        &format!("{}中央{}", r"字\eq;".repeat(64), r"\eq;後".repeat(64)),
    );
    let start = input.find("中央").unwrap();
    let other = input.replace("中央", "真ん中");
    let sources: [Arc<str>; 2] = [input.into(), other.into()];
    let mut full = Incremental::default();
    let mut edit = Incremental::default();
    full.inspect_script(sources[1].clone()).unwrap();
    edit.inspect_script(sources[1].clone()).unwrap();
    let changes = ["中央", "真ん中"];
    for pair in 0..4 {
        let i = pair % 2;
        let mut baseline = || {
            full.previous.quotes.clear();
            let now = Instant::now();
            let output = full.inspect_script(sources[i].clone()).unwrap();
            (now.elapsed().as_nanos(), output)
        };
        let mut candidate = || {
            let now = Instant::now();
            let output = edit
                .inspect_edit(start..start + changes[1 - i].len(), changes[i])
                .unwrap();
            (now.elapsed().as_nanos(), output)
        };
        let ((a, (x, xt)), (b, (y, yt))) = if i == 0 {
            (baseline(), candidate())
        } else {
            let c = candidate();
            (baseline(), c)
        };
        assert_eq!(xt, yt);
        assert!(full.stats().reused_syntax && edit.stats().reused_syntax);
        assert_eq!(edit.stats().reused_quotes, 1);
        assert!(assert_output(&x, &y).contains(changes[i]));
        println!("doc {pair} old_ns={a} range_ns={b}");
    }
    let input = super::front_tests::quote(8192);
    let start = input.find("中央").unwrap();
    let texts = [input.clone(), input.replace("中央", "真ん中")];
    let lib = Prelude::standard().unwrap();
    let mut last = lib.surface(texts[1].as_str().into()).unwrap();
    for pair in 0..4 {
        let i = pair % 2;
        let before = || last.compare(&texts[1 - i], &texts[i]).unwrap();
        let after = || {
            last.splice(start..start + changes[1 - i].len(), changes[i])
                .unwrap()
        };
        let time = |f: &dyn Fn() -> Update| {
            let now = Instant::now();
            let result = f();
            (now.elapsed().as_nanos(), result.surface)
        };
        let ((a, x), (b, y)) = if i == 0 {
            (time(&before), time(&after))
        } else {
            let second = time(&after);
            (time(&before), second)
        };
        assert_eq!(x.root.green(), y.root.green());
        println!("syntax {pair} old_ns={a} range_ns={b}");
        last = y;
    }
}
mod leaves;
mod render;

#[test]
fn failed_insertions_keep_the_last_source_and_diagnostic_coordinates() {
    let mut s = Incremental::default();
    let mut src = String::from("our leaf x = 1\nour relay x = leaf x\nsay (relay 7)");
    s.inspect_script(src.as_str().into()).unwrap();
    for bad in [
        "our extra y = missing\n",
        "our leaf y = false\n",
        "our extra y = (\n",
    ] {
        let at = src.find("our relay").unwrap();
        let mut broken = src.clone();
        broken.insert_str(at, bad);
        let expected = Prelude::standard()
            .unwrap()
            .inspect_script(broken.into())
            .err()
            .unwrap();
        assert_eq!(
            s.inspect_edit(at..at, bad).err(),
            Some(EditError::Compile(expected))
        );
        assert!(s.matches_source(&src));
    }
    assert_eq!(change(&mut s, &mut src, "", "\nour extra y = false"), "1\n");
    assert_eq!((s.stats().solved, s.stats().reused), (1, 2));
}

#[test]
#[ignore = "paired edit experiment on a 1024-function script"]
fn paired_insertion() {
    use std::{fmt::Write, time::Instant};
    let mut base = String::from("our leaf x = 1\n");
    for i in 0..1023 {
        writeln!(base, "our f{i} x = leaf x").unwrap();
    }
    base.push_str("say (f1022 0)");
    let lib = Prelude::standard().unwrap();
    for (label, at, insert) in [
        ("first", 0, "our extra y = false\n"),
        ("last", base.len(), "\nour extra y = false"),
    ] {
        let mut next = base.clone();
        next.insert_str(at, insert);
        let (batch, expected) = lib.inspect_script(next.as_str().into()).unwrap();
        for round in 0..=3 {
            for position in 0..2 {
                let reuse = (round + position) % 2 == 0;
                let mut s = Incremental::default();
                s.inspect_script(base.as_str().into()).unwrap();
                assert_eq!(s.stats().cached, 1024);
                if !reuse {
                    // Force both header checks to miss. Keep the source,
                    // SCC entries, pool and all other caches in place.
                    s.previous.environment.pop().unwrap();
                }
                let start = Instant::now();
                let (script, types) = s.inspect_edit(at..at, insert).unwrap();
                let nanos = start.elapsed().as_nanos();
                let st = s.stats();
                assert_eq!(
                    (st.solved, st.reused),
                    if reuse { (1, 1024) } else { (1025, 0) }
                );
                assert_eq!((st.reused_edges, st.reused_objects), (0, 0));
                assert!(s.matches_source(&next));
                assert_eq!(types, expected);
                assert_eq!(assert_output(&script, &batch), "1\n");
                println!("{label} {round} {position} reuse={reuse} {nanos}");
            }
        }
    }
}

#[test]
fn inline_and_block_quotes_keep_their_own_rendering_after_edits() {
    let mut s = Incremental::default();
    let mut src = DOC.to_owned();
    s.inspect_script(src.as_str().into()).unwrap();
    let (block, inline) = (r"'{前\eq;後}", r"'[前\eq;後]");
    assert!(!change(&mut s, &mut src, block, inline).contains("<p>"));
    assert_eq!(s.stats().reused_quotes, 0);
    assert!(change(&mut s, &mut src, inline, block).contains("<p>"));
    assert_eq!(s.stats().reused_quotes, 0);
    assert!(change(&mut s, &mut src, "前", "手前").contains("<p>"));
    assert_eq!(s.stats().reused_quotes, 1);
}
