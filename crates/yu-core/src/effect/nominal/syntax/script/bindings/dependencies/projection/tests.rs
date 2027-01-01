use super::*;

fn all() -> Reads {
    Reads {
        inline_types: Some(Vec::new()),
        case_choices: Some(CaseChoices::default()),
        ..Reads::default()
    }
}

fn same(a: &Reads, b: &Reads) {
    assert_eq!(
        a.references
            .iter()
            .map(Reference::token)
            .collect::<Vec<_>>(),
        b.references
            .iter()
            .map(Reference::token)
            .collect::<Vec<_>>()
    );
    assert_eq!(a.recursive, b.recursive);
    assert_eq!(a.qualified, b.qualified);
    assert_eq!(a.inline_types, b.inline_types);
    assert_eq!(
        a.case_choices.as_ref().map(|c| &c.patterns),
        b.case_choices.as_ref().map(|c| &c.patterns)
    );
}

// Reuse the same body with several sets of parameters. An outer walk
// that sees no free occurrences may still have to retain them all.
fn compare(source: &str) -> Bodies {
    let tree = Prelude::standard().unwrap().surface(source.into()).unwrap();
    let body = tree
        .root
        .descendants()
        .find(|n| n.kind() == K::BindingBody)
        .unwrap();
    let body = single(&body).unwrap();
    let bodies = Bodies::default();
    let mut expected = all();
    expected.exact_words = true;
    expected.scan(None, &body, "outer", &|_| true);
    let mut actual = all();
    bodies.read(&mut actual, None, &body, "outer", &|_| true);
    same(&actual, &expected);
    for (node, slice) in bodies.nested.borrow().iter() {
        for key in ["", "x", "y", "outer", "f"] {
            let bound = |word: &str| word == key;
            let mut direct = all();
            direct.exact_words = true;
            direct.scan(None, node, "f", &bound);
            let mut projected = all();
            slice.replay(&mut projected, "f", &bound);
            same(&projected, &direct);
        }
    }
    bodies
}

#[test]
fn paths_recursion_arguments_and_nested_shadowing() {
    let bodies = compare(
        r#"my outer x =
    my f y =
        my g x = (x, y, f, outer, x, x::item)
        my z = g x
        (y, (\x -> (f, y, x, x::item)), x, z)
    (f, x)"#,
    );
    let slices = bodies.nested.borrow();
    assert_eq!(slices.len(), 3);
    let nested = slices
        .values()
        .find(|s| s.depth == 2 && s.range.len() >= 6)
        .unwrap();
    let mut read = all();
    nested.replay(&mut read, "f", &|w| w == "x");
    assert!(read.qualified && read.recursive);
    assert_eq!(
        read.references
            .iter()
            .map(Reference::text)
            .collect::<Vec<_>>(),
        ["y", "f", "outer", "x"]
    );
}

#[test]
fn local_parameters_expire_before_the_next_header_and_defaults_see_earlier_parameters() {
    let bodies = compare(
        r#"my outer z =
    my wrap y =
        my f x q = (x, q, y, free, f)
        my h() = (f, x)
        my g a {b = a+seed} = (a, b, f)
        (h, g, q)
    wrap z"#,
    );
    let slices = bodies.nested.borrow();
    assert_eq!(slices.len(), 4);
    let wrap = slices.values().find(|s| s.depth == 1).unwrap();
    let mut reads = all();
    wrap.replay(&mut reads, "wrap", &|word| word == "y");
    // f is free in its own RHS, then visible to h and g. Only the
    // second parameter of g has a default, so the entire header must
    // use the pattern visitor with a already in scope.
    assert_eq!(
        reads
            .references
            .iter()
            .map(Reference::text)
            .collect::<Vec<_>>(),
        ["free", "f", "x", "seed", "q"]
    );
}

#[test]
fn pending_names_records_and_annotations_survive_replay() {
    let bodies = compare(
        r#"my outer x =
    my f y =
        my x = (x + y as int)
        my z = {x: x, y: f,}
        case z:
            {x, y} -> (\a -> (x, y, a, f))
    f x"#,
    );
    assert!(bodies.nested.borrow().values().any(|s| !s.types.is_empty()));
    assert!(
        bodies
            .nested
            .borrow()
            .values()
            .all(|s| s.events.types.len() == 1)
    );
}

#[test]
fn defaults_keep_the_complete_enclosing_slice() {
    let bodies = compare(
        r#"my outer x =
    my f y =
        my g {a = x, b = a+y} = (a,b,y)
        g {}
    my h z = (x,z)
    h x"#,
    );
    let slices = bodies.nested.borrow();
    assert_eq!(slices.len(), 3);
    let (_, f) = slices
        .iter()
        .find(|(n, _)| n.text().to_string().contains("a = x"))
        .unwrap();
    let mut reads = all();
    f.replay(&mut reads, "f", &|word| word == "y");
    // x in a's default is free, a in b's default is bound, and
    // g is in scope for the call following its definition.
    assert_eq!(
        reads
            .references
            .iter()
            .map(Reference::text)
            .collect::<Vec<_>>(),
        ["x"]
    );
}

#[test]
fn blocks_preserve_every_occurrence_and_slice_boundary() {
    let tree = Prelude::standard()
        .unwrap()
        .surface("my f x = x".into())
        .unwrap();
    let mut events = Events::default();
    for i in 0..97 {
        events.entries.push((
            (i * 29) % 17,
            Event(
                Reference::Exact(tree.root.first_token().unwrap()),
                Mode::Word,
            ),
        ));
    }
    events.minima.resize(events.entries.len(), 0);
    events.build(0..events.entries.len());
    for i in 0..=events.entries.len() {
        for j in i..=events.entries.len() {
            for k in [0, 1, 8, 16] {
                let mut expected = events.entries[i..j].iter().filter(|(d, _)| *d <= k);
                events.select(i..j, k, |e| {
                    assert!(std::ptr::eq(e, &expected.next().unwrap().1))
                });
                assert!(expected.next().is_none());
            }
        }
    }
}

#[test]
fn delayed_shadowing_uses_depth_then_expiry() {
    let mut v = Visibility::default();
    for (d, end) in [(0, 120), (7, 40), (4, 80), (2, 110), (4, 61), (6, 48)] {
        v.add(d, end);
    }
    for (pc, min) in [(10, 8), (40, 7), (59, 5), (79, 5), (80, 3), (111, 1)] {
        assert_eq!(v.threshold(pc), min);
    }
}

// Compose the same parsed one-level context without depending on the
// parser's own nesting limit. Each individual body has no free reads.
#[test]
fn nested_closed_bodies_walk_only_the_outer_tree() {
    let parsed = Prelude::standard()
        .unwrap()
        .surface("my outer x = { my f x = 0; 0 }".into())
        .unwrap();
    let rhs = |n: &Node| {
        single(
            &n.descendants()
                .find(|n| n.kind() == K::BindingBody)
                .unwrap(),
        )
        .unwrap()
    };
    let context = Node::new_root(rhs(&parsed.root).green().into_owned());
    let hole = rhs(&context);
    let mut body = hole.green().into_owned();
    let mut leaf = Reads::default();
    leaf.scan(None, &hole, "f", &|_| false);
    let mut one = Reads::default();
    one.scan(None, &context, "f", &|_| false);
    let step = one.visited - leaf.visited;
    assert!(step > 0);
    for n in 1..=256 {
        body = hole.replace_with(body);
        if ![1, 8, 32, 64, 128, 256].contains(&n) {
            continue;
        }
        let tree = Node::new_root(body.clone());
        let bodies = Bodies::default();
        let mut old = 0;
        let mut new = 0;
        let mut current = tree;
        for i in 0..=n {
            let mut direct = Reads::default();
            direct.scan(None, &current, "f", &|key| key == "x");
            let mut projected = Reads::default();
            bodies.read(&mut projected, None, &current, "f", &|key| key == "x");
            same(&direct, &projected);
            assert!(direct.references.is_empty());
            old += direct.visited;
            new += projected.visited;
            if i < n {
                current = rhs(&current);
            }
        }
        assert_eq!(bodies.nested.borrow().len(), n);
        assert_eq!(old, step * n * (n + 1) / 2 + leaf.visited * (n + 1));
        assert_eq!(new, step * n + leaf.visited);
        eprintln!("nested reads {n} {old} {new}");
    }
}

#[test]
fn a_deep_default_and_inline_types_preserve_all_ancestor_slices() {
    let mut body = "{ my g {a = seed, b = a+x} = a+b; 0 }".to_string();
    for _ in 0..12 {
        body = format!("{{ my f x = {body}; (x as int) }}");
    }
    let bodies = compare(&format!("my outer x = {body}"));
    let slices = bodies.nested.borrow();
    assert_eq!(slices.len(), 13);
    let mut hits = 0;
    for (node, slice) in &*slices {
        // A local function reads the names, without asking for inline
        // types belonging to the outer module's name-checking phase.
        let mut actual = Reads::default();
        bodies.read(&mut actual, None, node, "f", &|s| s == "x");
        assert_eq!(actual.visited, 0);
        let mut direct = Reads::default();
        direct.scan(None, node, "f", &|s| s == "x");
        same(&direct, &actual);
        hits += usize::from(actual.references.iter().any(|t| t.text() == "seed"));
        if !slice.types.is_empty() {
            assert!(actual.inline_types.is_none());
        }
    }
    assert_eq!(hits, 12);
}
