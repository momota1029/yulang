use super::*;

const SUM: &str = r#"my add(a, xs) = case xs:
    [] -> a
    [x, ..rest] -> add(a+x, rest)
say: add(10, [1,2,3])"#;

fn flat(xs: &[i64]) -> V {
    V::list(
        xs.iter().copied().map(V::Small).collect(),
        value::Elements::Numbers(Base::Int),
    )
}

fn check(src: &str, init: &[V], run: impl FnOnce(&mut Cache, &Program, &[V], u32)) {
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let p = &program.0;
    let id = p
        .functions
        .iter()
        .position(|f| f.charged && f.arity == init.len())
        .unwrap() as u32;
    let constants: Vec<_> = p.constants.iter().cloned().map(V::pack).collect();
    let mut cache = Cache::default();
    for _ in 1..WARMUP {
        assert!(cache.list(p, &constants, id, init).is_none());
    }
    run(&mut cache, p, &constants, id);
}

#[test]
fn only_the_visible_suffix_enters_the_scratch_area() {
    let args = [V::Small(10), flat(&[1, 2, 3])];
    check(SUM, &args, |cache, p, c, id| {
        assert!(matches!(cache.list(p, c, id, &args), Some(V::Small(16))));
        let V::List(_, seq) = &args[1] else {
            unreachable!()
        };
        let mut add = |xs| cache.list(p, c, id, &[V::Small(-1), xs]);
        assert!(matches!(add(V::List(1, seq.clone())), Some(V::Small(4))));
        assert!(matches!(add(V::Empty), Some(V::Small(-1))));
        assert!(matches!(add(V::single(V::Small(2))), Some(V::Small(1))));
        assert!(matches!(add(flat(&[1;LIMIT])), Some(V::Small(n)) if n == LIMIT as i64 - 1));
        assert!(matches!(add(flat(&[1; LIMIT + 1])), Some(V::Small(n)) if n == LIMIT as i64));
        assert!(add(V::single(V::Bit(true))).is_none());
        assert!(matches!(add(args[1].clone()), Some(V::Small(5))));
        assert!(matches!(cache.list(p, c, id, &args), Some(V::Small(16))));
        assert!(
            cache
                .list(p, c, id, &[V::Small(i64::MAX - 2), args[1].clone()])
                .is_none()
        );
        assert!(cache.0[0].code.is_none());
    });
}

#[test]
fn a_short_circuit_does_not_evaluate_the_other_arm() {
    let src = r#"my fits(q, d, xs) = case xs:
    [] -> true
    [x, ..rest] -> if x == q or x+d == q: false else: fits(q,d+1,rest)
say: fits(7, 1, [4,5,6])"#;
    let args = [V::Small(7), V::Small(1), flat(&[4, 5, 6])];
    check(src, &args, |cache, p, c, id| {
        assert!(matches!(cache.list(p, c, id, &args), Some(V::Bit(false))));
        let mut fits = |q, d| cache.list(p, c, id, &[V::Small(q), V::Small(d), args[2].clone()]);
        assert!(matches!(fits(15, 1), Some(V::Bit(true))));
        assert!(matches!(fits(4, i64::MAX), Some(V::Bit(false))));
        assert!(fits(1, i64::MAX).is_none());
    });
}

#[test]
fn unsupported_arms_and_list_results_never_escape() {
    let effect = SUM.replace("[] -> a", "[] ->\n        say a\n        a");
    let result = SUM.replace("[] -> a", "[] -> xs");
    for src in [effect, result] {
        let args = [V::Small(10), flat(&[1, 2, 3])];
        check(&src, &args, |cache, p, c, id| {
            assert!(cache.list(p, c, id, &args).is_none());
            assert!(cache.0[0].code.is_none());
        });
    }
}

#[test]
fn a_warm_overflow_restarts_with_the_original_arguments() {
    let src = SUM.replace(
        "say: add(10, [1,2,3])",
        "my values = (0..<80).map: \\i -> 1\nfor i in 0..<256:\n    my _ = add(i,values)\nsay: add(9223372036854775750,values)",
    );
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    assert_eq!(program.run(16).unwrap(), b"9223372036854775830\n");
    assert_eq!(program.observe(16).unwrap().0, program.run(16).unwrap());
}

#[test]
fn refill_keeps_the_header_and_does_not_expose_a_negative_sentinel() {
    let src = r#"my scan(i, xs, q) = case xs:
    [] -> 0
    [x, ..rest] -> if x == q: i else: scan(i+1,rest,q)
say: scan(1,[4,5],5)"#;
    let seq = flat(&(1..=1024).collect::<Vec<_>>());
    let args = [V::Small(-1), seq.clone(), V::Small(1)];
    check(src, &args, |cache, p, c, id| {
        for q in [1, 8, 9, 40, 41, 168, 169, 424, 425, 1024, 1025] {
            let args = [V::Small(-1), seq.clone(), V::Small(q)];
            let expected = if q > 1024 { 0 } else { q - 2 };
            assert!(matches!(cache.list(p,c,id,&args),Some(V::Small(x)) if x == expected));
        }
        let mut items = vec![V::Small(1); 64];
        items.push(V::Bit(false));
        let mixed = V::list(items.into(), value::Elements::Plain);
        let mut test = |q| cache.list(p, c, id, &[V::Small(5), mixed.clone(), V::Small(q)]);
        assert!(matches!(test(1), Some(V::Small(5))));
        assert!(test(2).is_none());
        assert!(cache.0[0].code.is_none());
    });
}

#[test]
fn overflow_after_refill_disables_the_attempt() {
    let args = [V::Small(i64::MAX - 500), flat(&[1; 600])];
    check(SUM, &args, |cache, p, c, id| {
        assert!(cache.list(p, c, id, &args).is_none());
        assert!(cache.0[0].code.is_none());
    });
}
