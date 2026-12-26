use super::*;

fn moved(s: &Incremental, n: usize) {
    let st = s.stats();
    assert_eq!(
        (
            st.generated_objects,
            st.reindexed_objects,
            st.reused_objects
        ),
        (1, n, 0),
        "{st:?}"
    );
}

#[test]
fn a_new_recursive_root_can_activate_a_shifted_callee_after_two_insertions() {
    let mut s = Incremental::default();
    let base = "our a x = b (b x)\nour b x = 7\nsay (a 0)";
    assert_eq!(compare(&mut s, base), "7\n");
    let split = base.replace("our b", "our mid y = 222\nour b");
    assert_eq!(compare(&mut s, &split), "7\n");
    moved(&s, 2);
    assert!(s.previous.objects.extended);

    // A failed edit must not shift the targets in the published snapshot.
    let bad = format!("our broken z = missing z\n{split}");
    let expected = Prelude::standard()
        .unwrap()
        .inspect_script(bad.as_str().into())
        .err()
        .unwrap();
    assert_eq!(s.inspect_script(bad.into()).err(), Some(expected));
    assert!(s.matches_source(&split));

    let active = format!("our looped z = looped (a z)\n{split}");
    assert_eq!(compare(&mut s, &active), "7\n");
    moved(&s, 3);
    assert!(s.previous.objects.extended);
    let changed = active.replace("= 7", "= 81");
    assert_eq!(compare(&mut s, &changed), "81\n");
    let st = s.stats();
    assert_eq!(
        (
            st.generated_objects,
            st.reused_objects,
            st.reindexed_objects
        ),
        (1, 3, 0)
    );
    let appended = format!("{changed}\n()\nour extra y = a y");
    assert_eq!(compare(&mut s, &appended), "81\n");
    moved(&s, 4);
    assert!(s.previous.objects.extended);
}

#[test]
fn only_filtered_unary_candidates_contribute_logical_symbols() {
    let mut s = Incremental::default();
    let base = "my dup x = 1\nmy dup x = 2\nmy value = 9\nour pair x y = y\nour f x = g x\nour g x = 8\nsay (f 1)";
    assert_eq!(compare(&mut s, base), "8\n");
    assert_eq!(s.stats().generated_objects, 2);
    let split = base.replace("our g", "our added y = y\nour g");
    assert_eq!(compare(&mut s, &split), "8\n");
    moved(&s, 2);
    assert!(!s.previous.objects.extended);
    let next = format!("{split}\nour another x y = x");
    assert_eq!(compare(&mut s, &next), "8\n");
    assert_eq!(
        (s.stats().reused_objects, s.stats().reindexed_objects),
        (3, 0)
    );
}

#[test]
fn shadowing_and_unverified_insertions_keep_the_full_check() {
    let base = "our leaf x = 7\nour emit x = say x\nemit (leaf 0)";
    for (source, added, expected) in [
        (base.to_owned(), "\nmy say y = y", ""),
        (base.replace('\n', "\r\n"), "\r\nour extra y = y", "7\n"),
        (base.to_owned(), "\nour extra y = y\nour more z = z", "7\n"),
    ] {
        let mut s = Incremental::default();
        assert_eq!(compare(&mut s, &source), "7\n");
        assert_eq!(compare(&mut s, &format!("{source}{added}")), expected);
        assert_eq!(
            (s.stats().reindexed_objects, s.stats().reused_objects),
            (0, 0)
        );
    }
}
