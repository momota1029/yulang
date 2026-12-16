use super::*;

fn counts(s: &Incremental) -> (usize, usize, usize) {
    let st = s.stats();
    (
        st.reused_render_leaves,
        st.reused_render_joins,
        st.reused_render_cells,
    )
}

#[test]
fn editing_a_leaf_keeps_the_opposite_branch() {
    let mut s = Incremental::default();
    let mut src = DOC.to_string();
    s.inspect_script(src.as_str().into()).unwrap();
    assert_eq!(counts(&s), (0, 0, 0));
    let out = change(&mut s, &mut src, "前", "見出し");
    assert!(out.contains("見出し"));
    assert_eq!(counts(&s), (2, 1, 8));
    change(&mut s, &mut src, "後", "末尾");
    assert_eq!(counts(&s), (2, 0, 4));
    change(&mut s, &mut src, "\"eq\"", "\"new\"");
    assert_eq!(counts(&s), (2, 0, 4));
    change(&mut s, &mut src, "\"|\"", "\"!\"");
    assert_eq!(counts(&s), (0, 0, 0));
}

#[test]
fn an_effectful_renderer_relocates_the_unaffected_right_subtree() {
    let mut src = DOC
        .replace(
            "my eq =",
            r#"impl RenderInline html int:
    type effects = [out]
    our f.render_inline i = { say i; "number" }
my count = 42
my eq ="#,
        )
        .replace(r"前\eq;後", r"\eq;前\eq;後");
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    let start = src.find(r"\eq;").unwrap();
    let r = start..start + 4;
    src.replace_range(r.clone(), r"\count;");
    let (script, types) = s.inspect_edit(r, r"\count;").unwrap();
    let (batch, expected) = Prelude::standard()
        .unwrap()
        .inspect_script(src.as_str().into())
        .unwrap();
    assert_eq!(types, expected);
    assert!(assert_output(&script, &batch).starts_with("42\n"));
    assert_eq!(counts(&s), (3, 1, 10));
    let out = change(&mut s, &mut src, "42", "71");
    assert!(out.starts_with("71\n"));
    assert_eq!(counts(&s), (3, 1, 10));
}

#[test]
fn join_effects_execute_in_order_on_every_render() {
    let mut src = DOC.replace(
        "type effects = []\n    our f.join_inline l r = \"(\" + l + \"|\" + r + \")\"",
        "type effects = [out]\n    our f.join_inline l r = { say l; \"(\" + l + \"|\" + r + \")\" }");
    src.push_str("\nsay (doc (html {tag:0,}))");
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    let out = change(&mut s, &mut src, "前", "題");
    assert_eq!(counts(&s), (4, 0, 8));
    let lines = out.lines().collect::<Vec<_>>();
    assert_eq!(&lines[..2], &["<span>eq</span>", "<span>題</span>"]);
    assert_eq!(&lines[..3], &lines[3..]);
}

#[test]
fn captured_strings_are_not_closed_even_with_an_empty_row() {
    let mut src = DOC
        .replace(
            "impl RenderInline html str:",
            "my prefix = \"A\"\nimpl RenderInline html str:",
        )
        .replace("\"<span>\" + s", "prefix + s");
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    let out = change(&mut s, &mut src, "\"A\"", "\"B\"");
    assert!(out.contains("Beq"));
    assert_eq!(counts(&s), (0, 0, 0));
}

#[test]
fn failed_document_keeps_last_good_render_code() {
    let mut s = Incremental::default();
    let mut src = DOC.to_string();
    s.inspect_script(src.as_str().into()).unwrap();
    let bad = src.replace("前", "失敗") + "\nsay missing";
    let expected = Prelude::standard()
        .unwrap()
        .inspect_script(bad.clone().into())
        .err()
        .unwrap();
    assert_eq!(s.inspect_script(bad.into()).err(), Some(expected));
    assert!(s.matches_source(&src));
    let out = change(&mut s, &mut src, "前", "新");
    assert!(out.contains("新"));
    assert_eq!(counts(&s), (2, 1, 8));
}

#[test]
#[ignore = "paired range edits with and without saved rendering IR"]
fn paired_render() {
    use std::time::Instant;
    let (input, start) = super::leaves::render_input();
    let changes = [r"\count;", r"\eq;"];
    let mut fresh = Incremental::default();
    let mut edit = Incremental::default();
    for s in [&mut fresh, &mut edit] {
        s.inspect_script(input.as_str().into()).unwrap();
    }
    for pair in 0..4 {
        let i = pair % 2;
        let time = |s: &mut Incremental| {
            let now = Instant::now();
            let output = s
                .inspect_edit(start..start + changes[1 - i].len(), changes[i])
                .unwrap();
            (now.elapsed().as_nanos(), output)
        };
        fresh.previous.render = Default::default();
        let ((a, (x, xt)), (b, (y, yt))) = if i == 0 {
            (time(&mut fresh), time(&mut edit))
        } else {
            let direct = time(&mut edit);
            (time(&mut fresh), direct)
        };
        assert_eq!(xt, yt);
        assert_eq!(assert_output(&x, &y).starts_with("42\n"), i == 0);
        assert_eq!(counts(&fresh), (0, 0, 0));
        assert_eq!(counts(&edit), (258, 250, 1516));
        for s in [&fresh, &edit] {
            assert_eq!(s.stats().indexed_quotes, 1);
            assert_eq!(s.stats().changed_requests, 1);
        }
        println!(
            "doc {pair} fresh_ns={a} replay_ns={b} reused_bodies={}",
            edit.stats().reused_bodies
        );
    }
}
