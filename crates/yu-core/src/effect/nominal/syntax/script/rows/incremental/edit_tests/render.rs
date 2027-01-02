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
    measure(false, false)
}

#[test]
#[ignore = "paired traversal and image generation"]
fn paired_path() {
    measure(true, false)
}

#[test]
#[ignore = "previous expansion and validation versus shared instructions"]
fn paired_shared() {
    measure(false, true)
}

fn measure(classic: bool, expand: bool) {
    use std::time::Instant;
    let (input, start) = super::leaves::render_input();
    let changes = [r"\count;", r"\eq;"];
    let mut fresh = Incremental::default();
    let mut edit = Incremental::default();
    fresh.previous.render.classic = classic;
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
        if expand {
            fresh.previous.render.expand = true;
        } else if classic {
            fresh.previous.render.classic = true;
        } else {
            fresh.previous.render = Default::default();
        }
        let ((a, (x, xt)), (b, (y, yt))) = if i == 0 {
            (time(&mut fresh), time(&mut edit))
        } else {
            let direct = time(&mut edit);
            (time(&mut fresh), direct)
        };
        assert_eq!(xt, yt);
        assert_eq!(assert_output(&x, &y).starts_with("42\n"), i == 0);
        if expand {
            assert_eq!(counts(&fresh), counts(&edit));
            assert!(fresh.stats().direct_image);
            assert_eq!(fresh.stats().render_siblings, 8);
            assert_eq!(fresh.stats().shared_render_cells, 0);
            assert_eq!(edit.stats().shared_render_cells, 1516);
            assert_eq!(edit.stats().shifted_render_cells > 0, i == 0);
        } else if classic {
            assert_eq!(counts(&fresh), counts(&edit));
            assert!(!fresh.stats().direct_image);
            assert_eq!(fresh.stats().render_siblings, 0);
        } else {
            assert_eq!(counts(&fresh), (0, 0, 0));
        }
        assert_eq!(counts(&edit), (258, 250, 1516));
        assert_eq!(edit.stats().render_siblings, 8);
        assert!(edit.stats().direct_image, "{:?}", edit.stats());
        for s in [&fresh, &edit] {
            assert_eq!(s.stats().indexed_quotes, 1);
            assert_eq!(s.stats().changed_requests, 1);
        }
        println!(
            "doc {pair} fresh_ns={a} replay_ns={b} reused_bodies={} shifted={} generated={}",
            edit.stats().reused_bodies,
            edit.stats().shifted_render_cells,
            edit.stats().generated_bodies
        );
    }
}
#[test]
fn packed_text_and_reference_paths_keep_their_leaf_ranks() {
    let mut src = DOC
        .replace(
            r"前\eq;後",
            &format!(r"{}境界\eq;末尾", r"字\eq;".repeat(16)),
        )
        .replace("my eq =", "my other = \"other\"\nmy eq =");
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    // The last '字' is piece 30. Its following reference is 31.
    for (from, to) in [("字", "三十"), ("境界", "右"), ("末尾", "最後")] {
        assert!(change(&mut s, &mut src, from, to).contains(to));
        assert!(s.stats().render_siblings > 0);
        assert_eq!(s.stats().generated_bodies, 1);
        assert!(s.stats().direct_image);
    }
    let first = src.find("三十").unwrap() + "三十".len();
    let range = first..first + 4;
    src.replace_range(range.clone(), r"\other;");
    let (script, types) = s.inspect_edit(range, r"\other;").unwrap();
    let (batch, expected) = Prelude::standard()
        .unwrap()
        .inspect_script(src.as_str().into())
        .unwrap();
    assert_eq!(types, expected);
    assert!(assert_output(&script, &batch).contains("other"));
    assert!(s.stats().render_siblings > 0);
    assert_eq!(s.stats().generated_bodies, 1);
}

#[test]
fn multiline_text_and_active_siblings_use_normal_traversal() {
    let mut src = DOC.replace(r"前\eq;後", "一行目\n二行目\\eq;後");
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    assert!(change(&mut s, &mut src, "二行目", "変更").contains("一行目\n変更"));
    assert_eq!(s.stats().render_siblings, 0);

    let (mut src, _) = super::leaves::render_input();
    s.inspect_script(src.as_str().into()).unwrap();
    assert!(change(&mut s, &mut src, r"\eq;", r"\count;").starts_with("42\n"));
    assert!(s.stats().render_siblings > 0);
    assert!(change(&mut s, &mut src, "中央", "中").starts_with("42\n"));
    assert_eq!(s.stats().render_siblings, 0);
}

#[test]
fn linked_or_recursive_modules_fall_back_to_graph_solving() {
    let mut src = format!("our down x = if x == 0: 42 else: down (x-1)\n{DOC}\nsay (down 3)");
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    assert!(change(&mut s, &mut src, "後", "新").ends_with("42\n"));
    assert!(s.stats().render_siblings > 0);
    assert!(!s.stats().direct_image);
}
#[test]
fn older_scripts_survive_relocation_errors_and_editor_drop() {
    let mut src = super::leaves::source().replace(r"前\eq;中\eq;後", r"前\eq;中\eq;後\eq;終");
    let lib = Prelude::standard().unwrap();
    let mut session = Incremental::default();
    let mut scripts = vec![];
    let (first, _) = session.inspect_script(src.as_str().into()).unwrap();
    scripts.push((src.clone(), first));
    for (from, to) in [
        (r"\eq;", r"\count;"),
        (r"\count;", r"\eq;"),
        ("前", "先"),
        (r"\eq;", r"\count;"),
    ] {
        let start = src.find(from).unwrap();
        let r = start..start + from.len();
        src.replace_range(r.clone(), to);
        let (script, types) = session.inspect_edit(r, to).unwrap();
        assert!(
            session.stats().shared_render_cells > 0,
            "{from} {to} {:?}",
            session.stats()
        );
        if to == r"\count;" {
            assert!(session.stats().shifted_render_cells > 0);
        }
        assert_eq!(types, lib.inspect_script(src.as_str().into()).unwrap().1);
        scripts.push((src.clone(), script));
        let bad = src.rfind(r"\eq;").unwrap();
        assert!(session.inspect_edit(bad..bad + 4, r"\missing;").is_err());
        assert!(session.matches_source(&src));
    }
    drop(session);
    for (src, script) in scripts.into_iter().rev() {
        let (batch, _) = lib.inspect_script(src.into()).unwrap();
        // Execute before asking for a portable image.
        let mut a = Vec::new();
        let mut b = Vec::new();
        assert!(matches!(script.run(&mut a, 0), Err(RunError::Timeout)));
        assert!(a.is_empty());
        assert_eq!(
            script.run(&mut a, 1).unwrap(),
            batch.run(&mut b, 1).unwrap()
        );
        assert_eq!(a, b);
        assert_output(&script, &batch);
        let image = script.code.into_image();
        assert!(image.link().is_ok());
    }
}

#[test]
#[ignore = "single-reference edit and execution at two document sizes"]
fn edit_scaling() {
    use std::time::Instant;
    let lib = Prelude::standard().unwrap();
    for n in [64, 512] {
        let input = super::leaves::source().replace(
            r"前\eq;中\eq;後",
            &format!(
                r"{}中央\eq;中央{}",
                r"字\eq;".repeat(n),
                r"\eq;後".repeat(n)
            ),
        );
        let start = input.find("中央").unwrap() + "中央".len();
        let changes = [r"\count;", r"\eq;"];
        let expected = changes.map(|s| {
            lib.inspect_script(input.replacen(r"中央\eq;", &format!("中央{s}"), 1).into())
                .unwrap()
        });
        let mut sessions = [Incremental::default(), Incremental::default()];
        for s in &mut sessions {
            s.inspect_script(input.as_str().into()).unwrap();
        }
        for pass in 0..4 {
            for i in 0..2 {
                let mut check = vec![];
                for k in [pass % 2, 1 - pass % 2] {
                    let session = &mut sessions[k];
                    session.previous.render.individual = k == 0;
                    let now = Instant::now();
                    let (script, types) = session
                        .inspect_edit(start..start + changes[1 - i].len(), changes[i])
                        .unwrap();
                    let edit = now.elapsed();
                    let mut out = Vec::new();
                    let now = Instant::now();
                    let result = script.run(&mut out, 512).unwrap();
                    let run = now.elapsed();
                    let stats = session.stats();
                    assert!(stats.shared_render_cells > n);
                    if pass != 0 {
                        println!(
                            "scale {pass} {k} {} {i} {} {} {} {} {}",
                            4 * n + 3,
                            edit.as_nanos(),
                            run.as_nanos(),
                            stats.shared_render_cells,
                            stats.generated_bodies,
                            script.steps.read().len()
                        );
                    }
                    check.push((script, types, result, out));
                }
                let (batch, fields) = &expected[i];
                let mut stdout = Vec::new();
                let result = batch.run(&mut stdout, 512).unwrap();
                let bytes = serde_json::to_vec(batch.code.image()).unwrap();
                for (script, types, outcome, out) in check {
                    assert_eq!(&types, fields);
                    assert_eq!(result, outcome);
                    assert_eq!(out, stdout);
                    assert_eq!(serde_json::to_vec(script.code.image()).unwrap(), bytes);
                }
            }
        }
    }
}

#[test]
fn ranges_follow_the_edit_path_and_replay_every_effect() {
    use crate::recursive::branch::Step;
    let (mut input, start) = super::leaves::render_input();
    let mut s = Incremental::default();
    s.inspect_script(input.as_str().into()).unwrap();
    let lib = Prelude::standard().unwrap();
    for (old, new) in [(r"\eq;", r"\count;"), (r"\count;", r"\eq;")] {
        let range = start..start + old.len();
        input.replace_range(range.clone(), new);
        let (script, types) = s.inspect_edit(range, new).unwrap();
        let (batch, expected) = lib.inspect_script(input.as_str().into()).unwrap();
        assert_eq!(types, expected);
        let widths: Vec<_> = script
            .steps
            .read()
            .iter()
            .filter_map(|s| match s {
                Step::EvalRange { start, end } => Some(end - start),
                _ => None,
            })
            .collect();
        assert_eq!(widths.len(), s.stats().render_siblings);
        assert_eq!(widths.iter().sum::<usize>(), s.stats().shared_render_cells);
        for _ in 0..2 {
            let mut out = Vec::new();
            let mut expected = Vec::new();
            assert_eq!(
                script.run(&mut out, 1).unwrap(),
                batch.run(&mut expected, 1).unwrap()
            );
            assert_eq!(out, expected);
            assert_eq!(out.starts_with(b"42\n"), new == r"\count;");
        }
    }
}

#[test]
fn comment_edits_keep_the_whole_visible_leaf() {
    let mut src = DOC.replace("前", "前/* 仮 */半");
    let mut s = Incremental::default();
    s.inspect_script(src.as_str().into()).unwrap();
    for (from, to, visible) in [
        ("仮", r"/* 注 */ \missing;", "前半"),
        ("前", "左", "左半"),
        ("半", "端", "左端"),
    ] {
        let out = change(&mut s, &mut src, from, to);
        assert!(out.contains(&format!("<span>{visible}</span>")), "{out}");
    }
    let mut src = DOC.replace("前", "先 // メモ\n次");
    s.inspect_script(src.as_str().into()).unwrap();
    assert!(change(&mut s, &mut src, "先 ", "先").contains("先// メモ"));
    assert!(!change(&mut s, &mut src, "先", "先 ").contains("メモ"));
}
