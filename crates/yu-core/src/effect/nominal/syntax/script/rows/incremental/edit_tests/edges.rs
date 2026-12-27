use super::super::front_tests::compare;
use super::*;

fn initial(source: &str) -> Incremental {
    let mut s = Incremental::default();
    s.inspect_script(source.into()).unwrap();
    s
}

// Compare complete ordered rows, including duplicates and empty rows.
// A program can print the right value despite stale edges.
fn check(s: &Incremental, source: &str, resolved: usize, copied: usize) {
    let st = s.stats();
    assert_eq!(
        (st.resolved_functions, st.reindexed_edges),
        (resolved, copied),
        "{source}\n{st:?}"
    );
    let cold = initial(source);
    assert_eq!(s.previous.edges, cold.previous.edges, "{source}");
    assert_eq!(s.previous.order, cold.previous.order, "{source}");
    assert_eq!(
        s.previous.environment, cold.previous.environment,
        "{source}"
    );
    assert_eq!(s.previous.entries.len(), cold.previous.entries.len());
    let root = &s.previous.surface.as_ref().unwrap().1.root;
    let statements = root
        .children()
        .filter(|n| n.kind() == K::BindingStatement)
        .collect::<Vec<_>>();
    for (first, entry) in &s.previous.entries {
        // Equal input can also come from a fresh full parse. Retaining the
        // old statement in that case would keep both copies alive.
        for (index, green) in &entry.inputs.members {
            assert!(
                std::ptr::eq(&**green, statements[*index].green().as_ref()),
                "component still owns an old statement {index}: {source}"
            );
        }
        let expected = &cold.previous.entries[first];
        assert_eq!(entry.inputs.members, expected.inputs.members, "{source}");
        assert_eq!(entry.output.len(), expected.output.len());
        assert!(
            entry.inputs.dependencies.iter().map(|d| d.0).eq(expected
                .inputs
                .dependencies
                .iter()
                .map(|d| d.0)),
            "{source}"
        );
    }
    if let Some(index) = s.previous.flat.get() {
        let old = &s.previous.surface.as_ref().unwrap().1;
        assert_eq!(
            index,
            &super::super::local::Index::check(old, 0),
            "{source}"
        );
    }
}

#[test]
fn singleton_keys_preserve_order_multiplicity_and_scheme_identity() {
    let base = "our f x = x\nour g x = x\nour pair x = f (g (f x))\nour decoy x = 2\nsay (pair 7)";
    let next = base.replace("our g", "our extra y = y\nour g");
    for fault in 0..5 {
        let mut s = initial(base);
        let entries = &mut s.previous.entries;
        let decoy = entries[&3].output[0].clone();
        let deps = &mut entries.get_mut(&2).unwrap().inputs.dependencies;
        assert_eq!(deps.iter().map(|d| d.0).collect::<Vec<_>>(), [0, 1, 0]);
        match fault {
            0 => (),
            1 => deps.swap(0, 1),
            2 => {
                deps.pop();
            }
            3 => deps[0].1.0 = decoy,
            _ => deps.push((3, super::super::Interface(decoy))),
        }
        assert_eq!(compare(&mut s, &next), "7\n");
        assert_eq!(s.stats().solved, if fault == 0 { 1 } else { 2 });
        check(&s, &next, 1, 3);
    }
}

#[test]
fn recursive_singleton_skips_only_its_unresolved_self_edge() {
    let base = "our leaf x = x\nour cycle x = cycle (leaf x)\nsay (leaf 8)";
    let mut s = initial(base);
    for src in [
        format!("our head y = 1\n{base}"),
        format!("our head y = 1\n{base}\n()\nour tail y = y"),
    ] {
        let count = s.previous.entries.len();
        assert_eq!(compare(&mut s, &src), "8\n");
        assert_eq!((s.stats().solved, s.stats().reused), (1, count));
        check(&s, &src, 1, 2);
    }
}

#[test]
fn reindex_incoming_and_outgoing_repeated_reads_then_reuse_the_new_graph() {
    let base =
        "our twice x = leaf (leaf (leaf x))\nour leaf x = 7\nour relay x = twice x\nsay (relay 0)";
    for at in [0, base.find("our leaf").unwrap(), base.len()] {
        let mut s = initial(base);
        let mut next = base.to_owned();
        next.insert_str(
            at,
            if at == base.len() {
                "\nour extra y = relay (twice y)"
            } else {
                "our extra y = relay (twice y)\n"
            },
        );
        assert_eq!(compare(&mut s, &next), "7\n");
        assert!(s.previous.flat.get().is_some());
        check(&s, &next, 1, 4);
        assert_eq!(s.stats().reused_components, if at == 0 { 3 } else { 0 });
        let before = s.previous.order.clone().unwrap();
        let after = next.replace("7", "81");
        assert_eq!(compare(&mut s, &after), "81\n");
        check(&s, &after, 0, 0);
        assert_eq!(s.stats().reused_edges, 6);
        assert_eq!(s.stats().reused_components, 4);
        assert!(Rc::ptr_eq(&before, s.previous.order.as_ref().unwrap()));
        assert!(s.previous.flat.get().is_some());
    }
}

#[test]
fn retain_cycles_when_the_new_function_is_recursive_and_splits_a_pair() {
    let base = "our a x = b x\nour b x = a x\nour c x = x";
    let mut s = initial(base);
    let src = base.replace("our b", "our looped y = looped y\nour b");
    assert_eq!(compare(&mut s, &src), "");
    check(&s, &src, 1, 2);
    assert_eq!(s.stats().reused_components, 2);
    assert_eq!(s.stats().reused, 2);
    let second = format!("{src}\nour other y = c y");
    compare(&mut s, &second);
    let old = initial(&src).previous.edges.unwrap();
    check(&s, &second, 1, old.iter().map(|row| row.len()).sum());
}

#[test]
fn repeated_names_survive_replacements_failures_and_prelude_shadowing() {
    let mut src =
        "our leaf x = 1\nour relay x = leaf x\nour twice x = leaf (leaf x)\nsay (relay 0)"
            .to_owned();
    let mut s = initial(&src);
    assert_eq!(
        change(
            &mut s,
            &mut src,
            "our twice x = leaf (leaf x)\n",
            "our twice x = x\n"
        ),
        "1\n"
    );
    check(&s, &src, 3, 0);
    let invalid = "my tmp x = missing x\n";
    assert!(matches!(
        s.inspect_edit(0..0, invalid),
        Err(EditError::Compile(_))
    ));
    assert!(s.matches_source(&src));
    assert_eq!(change(&mut s, &mut src, "our twice x = x\n", ""), "1\n");
    check(&s, &src, 2, 0);
    assert_eq!(change(&mut s, &mut src, "", "\nmy say x = x"), "");
    check(&s, &src, 3, 0);
    assert_eq!(s.stats().reused, 0);
    assert_eq!(change(&mut s, &mut src, "\nmy say x = x", ""), "1\n");
    check(&s, &src, 2, 0);
    assert_eq!(
        change(&mut s, &mut src, "", "\nour twice y = relay y"),
        "1\n"
    );
    check(&s, &src, 1, 1);
    assert_eq!(
        change(&mut s, &mut src, "", "\n()\nour tmp z = twice z"),
        "1\n"
    );
    check(&s, &src, 1, 2);
}

#[test]
fn component_slots_move_only_after_success_and_keep_forward_targets() {
    let base = "our twice x = leaf (leaf x)\nour leaf x = 3\nsay (twice 0)";
    let mut s = initial(base);
    let slot = |s: &Incremental, i: usize| std::ptr::from_ref(s.previous.entries[&i].as_ref());
    let twice = slot(&s, 0);
    let leaf = slot(&s, 1);
    let middle = base.find("our leaf").unwrap();
    let bad = "our extra x = missing x\n";
    let mut broken = base.to_owned();
    broken.insert_str(middle, bad);
    let error = Prelude::standard()
        .unwrap()
        .inspect_script(broken.into())
        .err()
        .unwrap();
    assert_eq!(
        s.inspect_edit(middle..middle, bad).err(),
        Some(EditError::Compile(error))
    );
    assert!(s.matches_source(base));
    assert_eq!(slot(&s, 0), twice);
    assert_eq!(slot(&s, 1), leaf);

    let mut src = base.to_owned();
    src.insert_str(middle, "our extra x = leaf x\n");
    assert_eq!(compare(&mut s, &src), "3\n");
    check(&s, &src, 1, 2);
    assert_eq!(slot(&s, 0), twice);
    assert_eq!(slot(&s, 2), leaf);
    src.insert_str(0, "our start x = extra x\n");
    assert_eq!(compare(&mut s, &src), "3\n");
    check(&s, &src, 1, 3);
    assert_eq!(slot(&s, 1), twice);
    assert_eq!(slot(&s, 3), leaf);
    assert_eq!(change(&mut s, &mut src, "3", "42"), "42\n");
    assert_eq!(s.stats().reused, 3);
    assert_eq!(slot(&s, 1), twice);
}

#[test]
fn isolated_splices_reuse_owned_graphs_and_preserve_shared_graphs() {
    let mut src = "our twice x = leaf (leaf x)\nour leaf x = 3\nsay (twice 0)".to_owned();
    let mut s = initial(&src);
    let ptrs = |s: &Incremental| {
        (
            Rc::as_ptr(s.previous.edges.as_ref().unwrap()),
            Rc::as_ptr(s.previous.order.as_ref().unwrap()),
        )
    };
    let before = ptrs(&s);
    src.insert_str(src.find("our leaf").unwrap(), "our extra y = true\n");
    assert_eq!(compare(&mut s, &src), "3\n");
    assert_eq!(ptrs(&s), before);
    check(&s, &src, 1, 2);

    let prior = initial(&src);
    let edges = s.previous.edges.clone();
    let order = s.previous.order.clone();
    src.insert_str(0, "my first y = false\n");
    assert_eq!(compare(&mut s, &src), "3\n");
    assert_ne!(ptrs(&s).0, before.0);
    assert_ne!(ptrs(&s).1, before.1);
    assert_eq!(edges, prior.previous.edges);
    assert_eq!(order, prior.previous.order);
    check(&s, &src, 1, 2);
    assert_eq!(change(&mut s, &mut src, "3", "81"), "81\n");
    check(&s, &src, 0, 0);
}

#[test]
fn an_uncached_independent_row_leaves_only_its_own_bucket_empty() {
    let base = "our twice x = leaf (leaf x)\nour leaf x = 3";
    for (at, offset, added) in [
        (0, 0, "our extra y = true\n"),
        (1, base.find("our leaf").unwrap(), "our extra y = true\n"),
        (2, base.len(), "\nour extra y = true"),
    ] {
        let mut src = base.to_owned();
        src.insert_str(offset, added);
        let mut old = initial(base).previous;
        let expected = initial(&src).previous;
        let mut next = Snapshot::default();
        next.commit_isolated(
            &mut old,
            insertion::Insertion { at },
            expected.environment[at].clone(),
        );
        assert_eq!(next.edges, expected.edges);
        assert_eq!(next.order, expected.order);
        assert_eq!(next.entries.len(), 2);
        assert!(!next.entries.contains_key(&at));
        for (i, c) in &next.entries {
            let input = &expected.entries[i].inputs;
            assert_eq!(c.inputs.members, input.members);
            assert!(
                c.inputs
                    .dependencies
                    .iter()
                    .map(|d| d.0)
                    .eq(input.dependencies.iter().map(|d| d.0))
            );
        }
    }
}

#[test]
fn a_full_parse_still_requires_the_original_lexical_proof() {
    let src = "our leaf x = 7\r\nour relay x = leaf x\r\nsay (relay 0)";
    let mut s = initial(src);
    let next = format!("our extra y = relay y\r\n{src}");
    assert_eq!(compare(&mut s, &next), "7\n");
    assert!(!s.stats().reused_syntax);
    check(&s, &next, 1, 1);
    let shadow = format!("{next}\r\nmy say x = x");
    assert_eq!(compare(&mut s, &shadow), "");
    check(&s, &shadow, 4, 0);
}

#[test]
fn count_functions_across_expressions_private_shadows_and_repl_separators() {
    let base = "my a x = 7\nsay (a 0)\nmy a x = 2\nour relay x = a x\nsay (relay 0)";
    let mut s = initial(base);
    for anchor in ["\nmy a x = 2", "\nour relay"] {
        let next = base.replace(anchor, &format!("\nour extra y = a y{anchor}"));
        assert_eq!(compare(&mut s, &next), "7\n2\n");
        check(&s, &next, 1, 1);
        assert_eq!(compare(&mut s, base), "7\n2\n");
        check(&s, base, 3, 0);
    }
    let repl = format!("{base}\n()\nour extra y = relay y");
    assert_eq!(compare(&mut s, &repl), "7\n2\n");
    check(&s, &repl, 1, 1);
}

#[test]
fn never_inherit_a_plain_index_across_an_import_or_annotation() {
    let mut src = "our a x = 1\nsay (a 0)".to_owned();
    let mut s = initial(&src);
    assert_eq!(change(&mut s, &mut src, "", "\nour b x = a x"), "1\n");
    assert!(matches!(s.previous.flat.get(), Some(Some(_))));
    for new in [
        "our b (x: missing_type) = a x",
        "our b x =\n    my v: missing_type = 1\n    a v",
        "use unknown_module::*",
    ] {
        let broken = src.replace("our b x = a x", new);
        let expected = Prelude::standard()
            .unwrap()
            .inspect_script(broken.as_str().into())
            .err()
            .unwrap();
        assert_eq!(s.inspect_script(broken.into()).err(), Some(expected));
        assert!(s.matches_source(&src));
        assert!(!s.stats().reused_syntax);
    }
    assert_eq!(change(&mut s, &mut src, "", "\nour c x = b x"), "1\n");
    check(&s, &src, 1, 1);
}

#[test]
fn public_schemes_do_not_open_their_definitions() {
    use crate::effect::nominal::syntax::branch::recursion::Library;
    let base = "our leaf x = 7\nmy relay x = leaf x\nour twice x = relay (relay x)\nour idle x = x";
    for (suffix, opened, stdout) in [
        ("", 0, ""),
        ("\nsay (leaf 5)\nsay (leaf 8)", 1, "7\n7\n"),
        ("\nsay (twice 5)\nsay (leaf 3)", 3, "7\n7\n"),
    ] {
        let mut src = format!("{base}{suffix}");
        let mut s = initial(&src);
        for (at, line) in [
            (src.find("our twice").unwrap(), "our café z = 3\n"),
            (
                src.len() + "our café z = 3\n".len(),
                "\n()\nour fin z = false",
            ),
        ] {
            let old = s.previous.entries.len();
            src.insert_str(at, line);
            Deferred::take_counts();
            modules::Statements::take_opened();
            Library::take_opened_bodies();
            assert_eq!(compare(&mut s, &src), stdout);
            assert_eq!(Deferred::take_counts(), (old, opened));
            assert_eq!(Library::take_opened_bodies(), opened);
            // Only the inserted function, expressions (including a REPL
            // separator) and distinct lexical reads need current cursors.
            let expressions = src
                .lines()
                .filter(|line| line.starts_with("say ") || *line == "()")
                .count();
            assert_eq!(
                modules::Statements::take_opened(),
                1 + expressions + opened,
                "{src}"
            );
            assert_eq!((s.stats().solved, s.stats().reused), (1, old));
            check(&s, &src, 1, 3);
        }
    }
}

#[test]
fn only_live_statements_open_after_a_flat_insertion() {
    use std::fmt::Write;
    let mut src = String::from("our leaf x = 1\n");
    for i in 0..1023 {
        writeln!(src, "our f{i} x = leaf x").unwrap();
    }
    src.push_str("say (f1022 0)\n");
    let mut s = initial(&src);
    for (at, insert) in [
        (src.find("our f512 ").unwrap(), "our café y = false\n"),
        (0, "my another y = true\n"),
    ] {
        src.insert_str(at, insert);
        modules::Statements::take_opened();
        let (script, types) = s.inspect_edit(at..at, insert).unwrap();
        // New declaration, say, f1022 and leaf, regardless of insertion point.
        assert_eq!(modules::Statements::take_opened(), 4);
        let (batch, expected) = Prelude::standard()
            .unwrap()
            .inspect_script(src.as_str().into())
            .unwrap();
        assert_eq!(types, expected);
        let signatures = |script: &Script| {
            script
                .schemes()
                .iter()
                .map(|(name, scheme)| (name.clone(), scheme.to_string()))
                .collect::<Vec<_>>()
        };
        assert_eq!(signatures(&script), signatures(&batch));
        assert_eq!(assert_output(&script, &batch), "1\n");
        assert!(s.matches_source(&src));
        check(&s, &src, 1, 1023);
    }
}

#[test]
fn deferred_reads_keep_current_statement_positions_across_a_failed_splice() {
    let base = "say (f11 4)\nmy f1 x = 7\nsay (f1 8)\nour f11 x = f1 x\nour idle x = false";
    let mut s = initial(base);
    let at = base.find("our f11").unwrap();
    let bad = "our café z = missing z\n";
    let mut broken = base.to_owned();
    broken.insert_str(at, bad);
    let expected = Prelude::standard()
        .unwrap()
        .inspect_script(broken.into())
        .err()
        .unwrap();
    Deferred::take_counts();
    assert_eq!(
        s.inspect_edit(at..at, bad).err(),
        Some(EditError::Compile(expected))
    );
    assert!(s.matches_source(base));
    assert!(s.stats().reused_syntax);
    assert_eq!(s.stats().reused_names, 3);
    assert_eq!(s.stats().cached, 3);
    let snap = &s.previous;
    snap.names
        .borrow()
        .check_table(&snap.surface.as_ref().unwrap().1.root);

    let mut src = base.to_owned();
    src.insert_str(at, "our café z = z\n");
    Deferred::take_counts();
    assert_eq!(compare(&mut s, &src), "7\n7\n");
    assert_eq!(Deferred::take_counts(), (3, 2));
    check(&s, &src, 1, 1);
}

#[test]
fn dependent_or_recursive_insertions_keep_the_full_solver_group() {
    let base = "our leaf x = 7\nour client x = leaf x\nsay (client 0)";
    for line in [
        "our fresh y = client (leaf y)",
        "our fresh y = fresh (client y)",
    ] {
        let mut s = initial(base);
        let next = format!("{line}\n{base}");
        Deferred::take_counts();
        assert_eq!(compare(&mut s, &next), "7\n");
        assert_eq!(Deferred::take_counts(), (0, 0));
        check(&s, &next, 1, 1);
        assert_eq!(s.previous.edges.as_ref().unwrap()[0].len(), 2);
    }
}

#[test]
fn a_retained_header_uses_the_last_successful_visibility_and_order() {
    let mut src = "our a x = x\nsay (café 0)\nmy café x = a x\nour tail y = false".to_owned();
    let mut s = initial(&src);
    for (from, to, line, labels) in [
        (
            "my café",
            "our café",
            "my hid z = 2\n",
            vec!["a", "café", "tail"],
        ),
        (
            "our café",
            "my café",
            "our été z = 3\n",
            vec!["a", "été", "tail"],
        ),
    ] {
        assert_eq!(change(&mut s, &mut src, from, to), "0\n");
        let at = src.find("say").unwrap();
        let old = s.previous.entries.len();
        let bad = "our broken z = missing z\n";
        assert!(s.inspect_edit(at..at, bad).is_err());
        assert!(s.matches_source(&src));
        Deferred::take_counts();
        let (image, report) = s.inspect_edit(at..at, line).unwrap();
        assert_eq!(Deferred::take_counts().0, old);
        src.insert_str(at, line);
        let (full, expected) = Prelude::standard()
            .unwrap()
            .inspect_script(src.as_str().into())
            .unwrap();
        assert_eq!(report, expected);
        assert_eq!(
            image
                .schemes()
                .iter()
                .map(|(s, _)| s.as_str())
                .collect::<Vec<_>>(),
            labels
        );
        assert_eq!(assert_output(&image, &full), "0\n");
        let snap = &s.previous;
        snap.names
            .borrow()
            .check_table(&snap.surface.as_ref().unwrap().1.root);
    }
}
