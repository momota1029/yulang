use super::*;

pub(super) fn source() -> String {
    DOC.replace(
        "my eq =",
        r#"impl RenderInline html int:
    type effects = [out]
    our f.render_inline i = { say i; "number" }
my count = 42
my flag = true
my eq ="#,
    )
    .replace(r"前\eq;後", r"前\eq;中\eq;後")
}

fn counts(s: &Incremental) -> (usize, usize) {
    (s.stats().reused_requests, s.stats().changed_requests)
}

#[test]
fn scalar_edits_select_new_dictionaries_and_restore_original() {
    let mut src = source();
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    let out = change(&mut s, &mut src, r"\eq;", r"\count;");
    assert!(out.starts_with("42\n"));
    assert!(s.stats().reused_syntax);
    assert_eq!(s.stats().indexed_quotes, 1);
    assert_eq!(counts(&s), (2, 1));
    let out = change(&mut s, &mut src, r"\eq;", r"\count;");
    assert!(out.starts_with("42\n42\n"));
    assert_eq!(counts(&s), (2, 1));
    for _ in 0..2 {
        change(&mut s, &mut src, r"\count;", r"\eq;");
        assert_eq!(counts(&s), (2, 1));
    }
    let out = change(&mut s, &mut src, "\"eq\"", "7");
    assert!(out.starts_with("7\n7\n"));
    assert_eq!(counts(&s), (1, 2));
    let out = change(&mut s, &mut src, "7", "\"eq\"");
    assert_eq!(out.lines().count(), 1);
    assert_eq!(counts(&s), (1, 2));
}

#[test]
fn missing_renderer_does_not_publish_patched_snapshot() {
    let mut src = source();
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    let start = src.rfind(r"\eq;").unwrap();
    for name in [r"\flag;", r"\unknown;"] {
        let r = start..start + 4;
        let mut bad = src.clone();
        bad.replace_range(r.clone(), name);
        let expected = Prelude::standard()
            .unwrap()
            .inspect_script(bad.into())
            .err()
            .unwrap();
        assert_eq!(
            s.inspect_edit(r, name).err(),
            Some(EditError::Compile(expected))
        );
    }
    change(&mut s, &mut src, r"\eq;", r"\count;");
    assert_eq!(counts(&s), (2, 1));
}

#[test]
fn changed_impl_or_computed_embedding_rechecks_the_quote() {
    let mut src = source().replace("my eq =", "my make () = { say 23; \"value\" }\nmy eq =");
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    change(&mut s, &mut src, r"\eq;", r"\count;");
    assert_eq!(counts(&s), (2, 1));
    let out = change(&mut s, &mut src, "say i;", "say 77;");
    assert!(out.starts_with("77\n"));
    assert_eq!(counts(&s), (0, 0));
    let out = change(&mut s, &mut src, r"\count;", r"\make();");
    assert!(out.starts_with("23\n"));
    assert_eq!(counts(&s), (0, 0));
}

#[test]
#[ignore = "paired inspection with and without saved quote requirements"]
fn paired_leaves() {
    use std::time::Instant;
    let input = source().replace(
        r"前\eq;中\eq;後",
        &format!(
            r"{}中央\eq;中央{}",
            r"字\eq;".repeat(64),
            r"\eq;後".repeat(64)
        ),
    );
    let start = input.find("中央").unwrap() + "中央".len();
    let mut full = Incremental::default();
    let mut edit = Incremental::default();
    for s in [&mut full, &mut edit] {
        s.inspect_script(input.as_str().into()).unwrap();
    }
    let changes = [r"\count;", r"\eq;"];
    for pair in 0..4 {
        let i = pair % 2;
        let time = |s: &mut Incremental| {
            let now = Instant::now();
            let output = s
                .inspect_edit(start..start + changes[1 - i].len(), changes[i])
                .unwrap();
            (now.elapsed().as_nanos(), output)
        };
        full.previous.quotes.clear();
        let ((a, (x, xt)), (b, (y, yt))) = if i == 0 {
            (time(&mut full), time(&mut edit))
        } else {
            let c = time(&mut edit);
            (time(&mut full), c)
        };
        assert_eq!(xt, yt);
        assert_eq!(counts(&full), (0, 0));
        assert_eq!(counts(&edit), (129, 1));
        assert_eq!(assert_output(&x, &y).starts_with("42\n"), i == 0);
        println!("doc {pair} solve_ns={a} patch_ns={b}");
    }
}

#[test]
fn edited_dictionary_changes_concrete_public_row() {
    let mut src = source().replace(
        "say (doc (html {tag:0,}))",
        "our draw () = doc (html {tag:0,})\nsay (draw())",
    );
    let mut s = Incremental::default();
    let (_, old) = s.inspect_script(src.as_str().into()).unwrap();
    let start = src.rfind(r"\eq;").unwrap();
    let range = start..start + 4;
    src.replace_range(range.clone(), r"\count;");
    let (x, new) = s.inspect_edit(range, r"\count;").unwrap();
    let (y, expected) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(new, expected);
    let row = |types: &Types| {
        types
            .iter()
            .find(|(name, _)| name == "draw")
            .unwrap()
            .1
            .clone()
            .unwrap()
    };
    assert!(!row(&old).contains("[out]"), "{old:?}");
    assert!(row(&new).contains("[out]"), "{new:?}");
    assert_eq!(counts(&s), (2, 1));
    assert!(assert_output(&x, &y).starts_with("42\n"));
}

#[test]
fn unicode_names_move_offsets_without_changing_storage_rank() {
    let mut src = source().replace("my count", "my 数 = 7\nmy count").replace(
        r"前\eq;中\eq;後",
        &format!(r"\eq;前{}末\eq;", r"字\eq;".repeat(34)),
    );
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    // Edit on both sides of the first text slot. Shift a later offset twice.
    let first = src.find(r"\eq;").unwrap() + 1;
    s.inspect_edit(first..first + 2, "数").unwrap();
    src.replace_range(first..first + 2, "数");
    assert_eq!(s.stats().indexed_quotes, 1);
    let out = change(&mut s, &mut src, r"\eq;", r"\count;");
    assert!(out.starts_with("7\n42\n"));
    assert_eq!(counts(&s), (36, 1));
    assert_eq!(s.stats().indexed_quotes, 1);
    change(&mut s, &mut src, "前", "先頭の本文");
    let out = change(&mut s, &mut src, r"\数;", r"\count;");
    assert!(out.starts_with("42\n42\n"));
    assert_eq!(counts(&s), (37, 0));
    assert_eq!(s.stats().indexed_quotes, 1);
    let out = change(&mut s, &mut src, r"\count;", r"\eq;");
    assert!(out.starts_with("42\n<p>"));
    assert_eq!(s.stats().indexed_quotes, 1);
}

#[test]
fn sharing_survives_whole_source_edits() {
    let src = source();
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    let src = src.replace(r"中\eq;", r"中\count;");
    let (script, types) = s.inspect_script(src.as_str().into()).unwrap();
    assert_eq!(s.stats().indexed_quotes, 1);
    let (batch, expected) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types, expected);
    assert!(assert_output(&script, &batch).starts_with("42\n"));
}

#[test]
fn renaming_a_called_function_rebuilds_reference_edges() {
    let src = DOC.split("my eq =").next().unwrap().to_string()
        + r#"our foo x = x
our bar x = "bar"
our relay x = foo x
our doc x = '[前\foo(x);後]
say (doc "initial" (html {tag:0,}))"#;
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    let mut src = src.replace("前", "はじめ");
    s.inspect_script(src.as_str().into()).unwrap();
    assert!(s.stats().reused_edges > 0, "{:?}", s.stats());
    let out = change(&mut s, &mut src, "foo", "bar");
    assert!(s.stats().reused_syntax);
    assert_eq!(s.stats().reused_edges, 0);
    assert!(out.contains("<span>bar</span>"));
}

pub(super) fn render_input() -> (String, usize) {
    let input = source().replace(
        r"前\eq;中\eq;後",
        &format!(
            r"{}中央\eq;中央{}",
            r"字\eq;".repeat(64),
            r"\eq;後".repeat(64)
        ),
    );
    let start = input.find("中央").unwrap() + "中央".len();
    (input, start)
}

#[test]
#[ignore = "parse and scan versus direct reference replacement"]
fn paired_reference() {
    use std::time::Instant;
    let (input, start) = render_input();
    let changes = [r"\count;", r"\eq;"];
    let other = input.replacen(r"中央\eq;", r"中央\count;", 1);
    let sources: [Arc<str>; 2] = [other.into(), input.into()];
    let mut full = Incremental::default();
    let mut edit = Incremental::default();
    for s in [&mut full, &mut edit] {
        s.inspect_script(sources[1].clone()).unwrap();
    }
    for pair in 0..4 {
        let i = pair % 2;
        let mut scan = || {
            let now = Instant::now();
            let result = full
                .compile(Some(sources[i].clone()), None, true, true)
                .unwrap();
            (now.elapsed().as_nanos(), result)
        };
        let mut direct = || {
            let now = Instant::now();
            let output = edit
                .inspect_edit(start..start + changes[1 - i].len(), changes[i])
                .unwrap();
            (now.elapsed().as_nanos(), output)
        };
        let ((a, (x, xt)), (b, (y, yt))) = if i == 0 {
            (scan(), direct())
        } else {
            let c = direct();
            (scan(), c)
        };
        assert_eq!(xt, yt);
        assert_eq!(counts(&full), (129, 1));
        assert_eq!(counts(&edit), (129, 1));
        assert_eq!(
            (full.stats().indexed_quotes, edit.stats().indexed_quotes),
            (0, 1)
        );
        assert_eq!(assert_output(&x, &y).starts_with("42\n"), i == 0);
        println!("doc {pair} scan_ns={a} indexed_ns={b}");
    }
}
