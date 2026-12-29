use super::*;

fn checked(source: &str) -> (Incremental, String) {
    let mut s = Incremental::default();
    s.inspect_script(source.into()).unwrap();
    (s, source.to_owned())
}

// change compares source, green tree, types, VM image, result and output
// against an independent full compilation at every step.
fn local(s: &mut Incremental, src: &mut String, from: &str, to: &str, output: &str) {
    assert_eq!(change(s, src, from, to), output);
    let st = s.stats();
    assert!(st.reused_syntax, "{from:?} -> {to:?}: {st:?}");
    assert_eq!(st.reused_edges, 0, "{st:?}");
    assert!(s.matches_source(src));
}

#[test]
fn projected_spelling_counts_match_the_independent_tree_walk() {
    let lib = Prelude::standard().unwrap();
    let deep = format!("{}café{}", "(".repeat(32), ")".repeat(32));
    for (source, plain) in [
        ("our café café = café\nmy f xx = café xx\nsay (f 0)", true),
        ("my a x = x\n()\nmy a x = 2\nsay (a 3)\n", true),
        (&format!("our café x = 1\n{deep}"), true),
        ("our f x = x\nour g (y) = y", false),
        ("our f x = x\nour g y = y // tail\n", false),
        ("our f x = x\nour g y = y\r\n", false),
        ("our f x = x\nmy g y = \"文\"", false),
        ("our f x = x\nmy g y = clock", false),
        ("our f x = x\nmy g y = any", false),
        ("our f x = x\nmy g y = assert", false),
        ("our f x = x\nmy g y = 1_000", false),
    ] {
        let parsed = lib
            .script_syntax(source.into(), None, None, |_| {})
            .unwrap();
        let ordinary = Prelude::prepared_surface(parsed.clone()).unwrap();
        let (indexed, index) = Prelude::prepared_indexed(parsed, true).unwrap();
        assert_eq!(ordinary.root.green(), indexed.root.green(), "{source}");
        assert_eq!(indexed.sites.control_names, ordinary.sites.control_names);
        assert_eq!(indexed.time, ordinary.time);
        assert_eq!(indexed.testing, ordinary.testing);
        assert_eq!(index.is_some(), plain, "{source}");
        assert_eq!(index, local::Index::check(&ordinary, 0), "{source}");
    }
}

#[test]
fn a_full_reparse_replaces_all_counts_and_failures_preserve_them() {
    let (mut s, _) = checked("our old z = 9\nsay (old 2)");
    let mut src = "our café x = x\nour twice x = café (café x)\nsay (twice 7)".to_owned();
    assert_eq!(super::super::front_tests::compare(&mut s, &src), "7\n");
    assert!(!s.stats().reused_syntax);
    let verify = |s: &Incremental| {
        let surface = &s.previous.surface.as_ref().unwrap().1;
        let index = s.previous.flat.get().unwrap();
        assert!(index.is_some());
        assert_eq!(index, &local::Index::check(surface, 0));
    };
    verify(&s);
    assert_eq!(change(&mut s, &mut src, "7", "18"), "18\n");
    verify(&s);
    assert!(matches!(
        s.inspect_edit(0..0, "our old z = missing z\n"),
        Err(EditError::Compile(_))
    ));
    verify(&s);
    assert_eq!(change(&mut s, &mut src, "", "\nour old z = 1"), "18\n");
    assert_eq!(s.stats().reused_names, 2);
    verify(&s);
}

#[test]
fn replacing_whole_functions_resolves_new_targets_with_unchanged_headers() {
    let (mut s, mut src) =
        checked("our leaf x = 1\nour peer x = 8\nour relay x = leaf x\nsay (relay 7)");
    local(
        &mut s,
        &mut src,
        "our relay x = leaf x\n",
        "our relay x = peer x\n",
        "8\n",
    );
    // The last declaration has no line terminator. The call occurs before it.
    local(&mut s, &mut src, "", "\nour extra x = leaf x", "8\n");
    local(
        &mut s,
        &mut src,
        "our relay x = peer x\n",
        "our relay x = extra x\n",
        "1\n",
    );
    local(
        &mut s,
        &mut src,
        "our extra x = leaf x",
        "our extra x = peer x",
        "8\n",
    );
}

#[test]
fn complete_line_insertions_and_deletions_follow_the_latest_range_base() {
    let (mut s, mut src) = checked("our left x = 1\nour right x = left x\nsay 7\n");
    local(
        &mut s,
        &mut src,
        "our left x = 1\n",
        "our left x = 20000\n",
        "7\n",
    );
    local(
        &mut s,
        &mut src,
        "our right x = left x\n",
        "our right x = x\n",
        "7\n",
    );
    local(&mut s, &mut src, "", "our last_fn y = right y\n", "7\n");
    local(&mut s, &mut src, "our left x = 20000\n", "", "7\n");
    local(&mut s, &mut src, "our last_fn y = right y\n", "", "7\n");
    // Removing the only remaining declaration still leaves an expression.
    local(&mut s, &mut src, "our right x = x\n", "", "7\n");
    assert_eq!(src, "say 7\n");
}

#[test]
fn unsupported_old_or_new_declarations_take_the_full_parse_path() {
    let plain = "my extra x = x\n";
    for other in [
        "my extra x = x // 末尾\n",
        "my extra x =\n    x\n",
        "my any x = x\n",
        "my extra x = x\r\n",
    ] {
        let (mut s, mut src) = checked(&format!("{plain}our relay x = x\nsay (relay 7)"));
        for (from, to) in [(plain, other), (other, plain)] {
            assert_eq!(change(&mut s, &mut src, from, to), "7\n");
            assert!(!s.stats().reused_syntax, "{from:?} -> {to:?}");
        }
    }
}

#[test]
fn failed_line_replacements_keep_the_last_valid_offsets() {
    let (mut s, mut src) = checked("our extra x = x\nour leaf y = 1\nsay (leaf 0)");
    let line = "our extra x = x\n";
    let lib = Prelude::standard().unwrap();
    for bad in [
        "  our extra x = 7\n",
        "our leaf x = 12345\n", // Duplicate at the shifted, previously valid declaration.
        "our extra x = missing\n",
        "our extra x = (\n",
        "our extra x = 1e309\n",
    ] {
        let broken = src.replacen(line, bad, 1);
        let expected = lib.inspect_script(broken.into()).err().unwrap();
        assert_eq!(
            s.inspect_edit(0..line.len(), bad).err(),
            Some(EditError::Compile(expected))
        );
        assert!(s.matches_source(&src));
        if bad.starts_with(' ') {
            assert!(!s.stats().reused_syntax);
        }
    }
    local(&mut s, &mut src, line, "our extra x = 900\n", "1\n");
}

#[test]
fn whole_source_edits_keep_green_nodes_on_both_sides_of_shared_prefixes() {
    let source = "our left x = 1\nour leaf y = 2\nour relay x = leaf x\nsay (relay 0)";
    let (mut s, _) = checked(source);
    let inserted = "our lemon y = 3\n";
    let next = source.replace("our leaf", &format!("{inserted}our leaf"));
    let root = |s: &Incremental| {
        s.previous
            .surface
            .as_ref()
            .unwrap()
            .1
            .root
            .green()
            .into_owned()
    };
    let a = root(&s);
    for (text, parsed) in [
        (
            next.as_str(),
            "our left x = 1\nour lemon y = 3\nour leaf y = 2",
        ),
        (source, "our left x = 1\nour leaf y = 2"),
    ] {
        assert_eq!(super::super::front_tests::compare(&mut s, text), "2\n");
        assert_eq!(s.stats().parsed_bytes, parsed.len());
        assert!(s.stats().reused_syntax);
        let b = root(&s);
        let mut nodes = b.children().filter_map(rowan::NodeOrToken::into_node);
        for (pos, old) in a
            .children()
            .filter_map(rowan::NodeOrToken::into_node)
            .enumerate()
        {
            if pos == 1 && text == next {
                nodes.next().unwrap();
            }
            assert!(std::ptr::eq(old, nodes.next().unwrap()));
        }
        assert!(nodes.next().is_none());
    }
}

#[test]
fn typed_offsets_and_a_following_repl_submission_use_the_same_root() {
    let (mut s, mut src) = checked("our a x = 1\n");
    assert_eq!(change(&mut s, &mut src, "1", "123"), "");
    assert_eq!(s.stats().parsed_bytes, 0);
    local(&mut s, &mut src, "", "()\nour b x = a x\n", "");
    let next = format!("{src}()\nour c x = b x\n");
    super::super::front_tests::compare(&mut s, &next);
    assert!(s.stats().reused_syntax);
    assert_eq!(
        s.stats().parsed_bytes,
        "our b x = a x\n()\nour c x = b x\n".len()
    );
    assert_eq!((s.stats().solved, s.stats().reused), (1, 2));
}

#[test]
fn duplicates_outside_the_parsed_lines_report_the_shifted_original() {
    let (mut s, src) = checked("our a x = 1\nour b x = 2\nour c x = 3\nsay (c 7)");
    let duplicate = "our c y = false\n";
    let diag = Prelude::standard()
        .unwrap()
        .inspect_script(format!("{duplicate}{src}").into())
        .err()
        .unwrap();
    assert!(diag.range.start > duplicate.len() + "our a x = 1".len());
    assert_eq!(
        s.inspect_edit(0..0, duplicate).err(),
        Some(EditError::Compile(diag))
    );
    assert!(s.matches_source(&src));
}

#[test]
fn shadowing_and_removing_a_prelude_name_rechecks_old_uses() {
    let (mut s, mut src) = checked("our leaf x = 1\nour relay x = leaf x\nsay (relay 0)");
    let shadow = "\nmy say x = x";
    local(&mut s, &mut src, "", shadow, "");
    assert_eq!(s.stats().reused, 0);
    assert_eq!(change(&mut s, &mut src, "1", "12345"), "");
    assert_eq!(s.stats().parsed_bytes, 0);
    local(&mut s, &mut src, shadow, "", "12345\n");
}

#[test]
fn utf8_names_use_byte_offsets_and_reject_cuts_inside_a_scalar() {
    let (mut s, mut src) = checked("our café x = x\nsay (café 7)");
    let at = src.find('é').unwrap() + 1;
    assert_eq!(
        s.inspect_edit(at..at, "our new_fn x = x\n").err(),
        Some(EditError::InvalidRange)
    );
    assert!(s.matches_source(&src));
    local(&mut s, &mut src, "", "\nour café2 y = café y", "7\n");
    assert_eq!(
        s.stats().parsed_bytes,
        "say (café 7)\nour café2 y = café y".len()
    );
}

#[test]
#[ignore = "paired local and full parsing of a 1024-function script"]
fn paired_declaration_parse() {
    use crate::effect::nominal::syntax::branch::recursion::Library;
    use std::{fmt::Write, time::Instant};
    let mut base = String::from("our leaf x = 1\n");
    for i in 0..1023 {
        writeln!(base, "our f{i} x = leaf x").unwrap();
    }
    base.push_str("say (f1022 0)");
    let lib = Prelude::standard().unwrap();
    for (label, at, insert) in [
        ("first", 0, "our extra y = false\n"),
        (
            "middle",
            base.find("our f512 ").unwrap(),
            "our extra y = false\n",
        ),
        ("last", base.len(), "\nour extra y = false"),
    ] {
        let mut next = base.clone();
        next.insert_str(at, insert);
        let (batch, expected) = lib.inspect_script(next.as_str().into()).unwrap();
        let old = lib.surface(base.as_str().into()).unwrap();
        let target = lib.surface(next.as_str().into()).unwrap();
        for round in 0..=3 {
            for position in 0..2 {
                let local = (round + position) % 2 == 0;
                let (mut s, _) = checked(&base);
                if !local {
                    // Disable only the fragment path. Inference and code
                    // generation start with the same ordinary snapshot.
                    s.previous.flat = std::cell::OnceCell::from(None);
                }
                Declaration::take_opened_lists();
                Deferred::take_counts();
                Library::take_opened_bodies();
                let start = Instant::now();
                let (script, types) = s.inspect_edit(at..at, insert).unwrap();
                let elapsed = start.elapsed().as_nanos();
                let stats = s.stats();
                assert_eq!(stats.reused_syntax, local);
                if local {
                    assert_eq!(
                        (stats.read_declarations, stats.shared_declarations),
                        (1, 1024)
                    );
                    assert_eq!(stats.reused_names, 1024);
                    assert!(s.previous.objects.extended);
                    assert_eq!(stats.reused_components, 1024);
                    assert_eq!(Declaration::take_opened_lists(), (2, 0));
                    assert_eq!(Deferred::take_counts(), (1024, 2));
                    assert_eq!(Library::take_opened_bodies(), 2);
                    assert_eq!(
                        (stats.generated_objects, stats.reindexed_objects),
                        (1, 1024)
                    );
                }
                assert_eq!((stats.solved, stats.reused), (1, 1024));
                assert_eq!((stats.resolved_functions, stats.reindexed_edges), (1, 1023));
                assert!(s.matches_source(&next));
                assert_eq!(types, expected);
                assert_eq!(assert_output(&script, &batch), "1\n");
                // Independently measure surface construction, including
                // eligibility checks on an uncached original document.
                let empty = Snapshot::default();
                let start = Instant::now();
                let surface = if local {
                    empty.declaration(&old, at..at, insert).unwrap().surface
                } else {
                    lib.surface(next.as_str().into()).unwrap()
                };
                let front = start.elapsed().as_nanos();
                assert_eq!(surface.root.green(), target.root.green());
                // Repeat the identical request against the same original
                // document to isolate the cost of building its name index.
                let indexed = if local {
                    let start = Instant::now();
                    let cached = empty.declaration(&old, at..at, insert).unwrap();
                    let indexed = start.elapsed().as_nanos();
                    assert_eq!(cached.surface.root.green(), target.root.green());
                    indexed
                } else {
                    0
                };
                println!(
                    "{label} {round} {position} {local} {} {elapsed} {front} {indexed}",
                    stats.parsed_bytes
                );
            }
        }
    }
}
