use super::super::front_tests::compare;
use super::*;

fn counts(s: &Incremental, read: usize, shared: usize) {
    let st = s.stats();
    assert_eq!(
        (st.read_declarations, st.shared_declarations),
        (read, shared),
        "{st:?}"
    );
}

#[test]
fn shifted_parameters_repeated_reads_and_diagnostics_belong_to_the_new_file() {
    let mut s = Incremental::default();
    let base = "our café x = 7\nour relay été = café (café été)\nsay (relay 0)";
    assert_eq!(compare(&mut s, base), "7\n");
    counts(&s, 2, 0);
    let relay = s.previous.declarations.get(1).unwrap().clone();
    let mut src = format!("our crème y = y\n{base}");
    assert_eq!(compare(&mut s, &src), "7\n");
    counts(&s, 1, 2);
    assert!(Rc::ptr_eq(&relay, s.previous.declarations.get(2).unwrap()));
    assert_eq!(change(&mut s, &mut src, "7", "12345"), "12345\n");
    counts(&s, 1, 2);
    let line = "our café x = 12345\n";
    let start = src.find(line).unwrap();
    let failure = src.replace(line, "");
    let diag = Prelude::standard()
        .unwrap()
        .inspect_script(failure.into())
        .err()
        .unwrap();
    assert_eq!(
        s.inspect_edit(start..start + line.len(), "").err(),
        Some(EditError::Compile(diag))
    );
    assert!(s.matches_source(&src));
    assert!(Rc::ptr_eq(&relay, s.previous.declarations.get(2).unwrap()));
    assert_eq!(change(&mut s, &mut src, "our crème y = y\n", ""), "12345\n");
    counts(&s, 0, 2);
    assert!(Rc::ptr_eq(&relay, s.previous.declarations.get(1).unwrap()));
    assert_eq!(change(&mut s, &mut src, "", "\nmy say y = y"), "");
    counts(&s, 1, 2);
    assert_eq!(change(&mut s, &mut src, "\nmy say y = y", ""), "12345\n");
    counts(&s, 0, 2);
}

#[test]
fn a_shifted_function_needs_no_sites_until_it_is_used() {
    let mut s = Incremental::default();
    let src = "our café x = 7\nour relay été = café (café été)\nsay 1";
    assert_eq!(compare(&mut s, src), "1\n");
    Declaration::take_opened_lists();
    let mut shifted = format!("our extra y = false\n{src}");
    assert_eq!(compare(&mut s, &shifted), "1\n");
    counts(&s, 1, 2);
    assert_eq!(Declaration::take_opened_lists(), (0, 0));

    // Changing a declaration body must resolve the names again.
    assert_eq!(
        change(
            &mut s,
            &mut shifted,
            "our extra y = false\n",
            "our extra y = relay y\n"
        ),
        "1\n"
    );
    counts(&s, 1, 2);
    assert_eq!(Declaration::take_opened_lists(), (0, 1));
}

#[test]
fn shared_inputs_do_not_carry_recursion_between_revisions() {
    let mut s = Incremental::default();
    let mut src = "our a x = b x\nour b x = x\nsay 4".to_owned();
    assert_eq!(compare(&mut s, &src), "4\n");
    let a = s.previous.declarations.get(0).unwrap().clone();
    for (before, after) in [
        ("our b x = x\n", "our b x = a x\n"),
        ("our b x = a x\n", "our b x = x\n"),
    ] {
        assert_eq!(change(&mut s, &mut src, before, after), "4\n");
        counts(&s, 1, 1);
        assert!(Rc::ptr_eq(&a, s.previous.declarations.get(0).unwrap()));
        assert_eq!(s.stats().reused_components, 0);
    }
    assert_eq!(
        change(&mut s, &mut src, "", "\n()\nour looped z = looped (a z)"),
        "4\n"
    );
    counts(&s, 1, 2);
    assert_eq!(change(&mut s, &mut src, "", "\nour end y = y"), "4\n");
    counts(&s, 1, 3);
}

#[test]
fn many_reads_keep_the_walker_and_unverified_documents_never_reopen_inputs() {
    let mut s = Incremental::default();
    let mut src = "our f x = x\nour deep x = f (f (f (f (f x))))\nsay (deep 7)".to_owned();
    assert_eq!(compare(&mut s, &src), "7\n");
    assert!(s.previous.declarations.get(1).is_none());
    assert_eq!(change(&mut s, &mut src, "", "\nour extra y = y"), "7\n");
    counts(&s, 2, 1);
    assert_eq!(
        change(&mut s, &mut src, "our f x = x", "our f (x:int) = x"),
        "7\n"
    );
    counts(&s, 3, 0);
    assert_eq!(change(&mut s, &mut src, "7", "80"), "80\n");
    counts(&s, 3, 0);
}

#[test]
fn fresh_insertions_keep_private_shadows_and_undo_failed_moves() {
    fn check(s: &Incremental, reused: usize) {
        assert_eq!(s.stats().reused_names, reused, "{:?}", s.stats());
        let snap = &s.previous;
        snap.names
            .borrow()
            .check_table(&snap.surface.as_ref().unwrap().1.root);
    }
    let mut s = Incremental::default();
    let initial = "my f x = 1\nsay (f 0)\nmy f x = 2\nsay (f 0)";
    assert_eq!(compare(&mut s, initial), "1\n2\n");
    check(&s, 0);
    let shifted = format!("our café x = f x\n{initial}");
    assert_eq!(compare(&mut s, &shifted), "1\n2\n");
    check(&s, 1);
    let at = shifted.rfind("my f").unwrap();
    let broken = "our gap x = missing x\n";
    let mut candidate = shifted.clone();
    candidate.insert_str(at, broken);
    let expected = Prelude::standard()
        .unwrap()
        .inspect_script(candidate.into())
        .err()
        .unwrap();
    assert_eq!(
        s.inspect_edit(at..at, broken).err(),
        Some(EditError::Compile(expected))
    );
    assert!(s.matches_source(&shifted));
    check(&s, 2);
    let mut next = shifted.clone();
    next.insert_str(at, "our gap x = f x\n");
    assert_eq!(compare(&mut s, &next), "1\n2\n");
    check(&s, 2);
    assert_eq!(
        change(&mut s, &mut next, "", "\n()\nour last y = gap y"),
        "1\n2\n"
    );
    check(&s, 3);
    assert_eq!(change(&mut s, &mut next, "2", "23"), "1\n23\n");
    check(&s, 4);
    assert_eq!(
        change(
            &mut s,
            &mut next,
            "our gap x = f x\n",
            "our gap x = café x\n"
        ),
        "1\n23\n"
    );
    check(&s, 4);
}

#[test]
fn an_older_image_can_open_its_ordered_schemes_after_later_edits() {
    let mut s = Incremental::default();
    let base = "our café x = x\nmy hidden x = x\nour naïve y = café y\nsay (naïve 7)";
    let at = base.find("our naïve").unwrap();
    let add = "our été z = false\n";
    let mut expected = base.to_owned();
    expected.insert_str(at, add);
    let lib = Prelude::standard().unwrap();
    let (ordinary, report) = lib.inspect_script(expected.into()).unwrap();
    s.inspect_script(base.into()).unwrap();
    let (script, mut types) = s.inspect_edit(at..at, add).unwrap();
    assert_eq!(types, report);
    assert_eq!(s.stats().shared_declarations, 3);
    assert!(!script.schemes.ready());
    types.clear();
    assert!(s.inspect_edit(0..0, "our bad x = missing x\n").is_err());
    s.inspect_edit(0..0, "our before x = 3\n").unwrap();
    drop(s);
    assert_eq!(script.external_value_schemes().count(), 0);
    assert!(!script.schemes.ready());
    let names = |image: &Script| {
        image
            .schemes()
            .iter()
            .map(|(name, scheme)| (name.clone(), scheme.to_string()))
            .collect::<Vec<_>>()
    };
    assert_eq!(names(&script), names(&ordinary));
    assert_eq!(
        script
            .schemes()
            .iter()
            .map(|p| p.0.as_str())
            .collect::<Vec<_>>(),
        ["café", "été", "naïve"]
    );
    assert!(script.schemes.ready());
    assert!(std::ptr::eq(script.schemes(), script.schemes()));
    assert_eq!(assert_output(&script, &ordinary), "7\n");
}
