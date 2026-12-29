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
    for _ in 1..warmup(&p.functions[id as usize]) {
        assert!(cache.list(p, &constants, id, 0, init).is_none());
    }
    run(&mut cache, p, &constants, id);
}

#[test]
fn only_the_visible_suffix_enters_the_scratch_area() {
    let args = [V::Small(10), flat(&[1, 2, 3])];
    check(SUM, &args, |cache, p, c, id| {
        assert!(matches!(cache.list(p, c, id, 0, &args), Some(V::Small(16))));
        let V::List(_, seq) = &args[1] else {
            unreachable!()
        };
        let mut add = |xs| cache.list(p, c, id, 0, &[V::Small(-1), xs]);
        assert!(matches!(add(V::List(1, seq.clone())), Some(V::Small(4))));
        assert!(matches!(add(V::Empty), Some(V::Small(-1))));
        assert!(matches!(add(V::single(V::Small(2))), Some(V::Small(1))));
        assert!(matches!(add(flat(&[1;LIMIT])), Some(V::Small(n)) if n == LIMIT as i64 - 1));
        assert!(matches!(add(flat(&[1; LIMIT + 1])), Some(V::Small(n)) if n == LIMIT as i64));
        assert!(add(V::single(V::Bit(true))).is_none());
        assert!(matches!(add(args[1].clone()), Some(V::Small(5))));
        assert!(matches!(cache.list(p, c, id, 0, &args), Some(V::Small(16))));
        assert!(
            cache
                .list(p, c, id, 0, &[V::Small(i64::MAX - 2), args[1].clone()])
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
        assert!(matches!(
            cache.list(p, c, id, 0, &args),
            Some(V::Bit(false))
        ));
        let mut fits = |q, d| cache.list(p, c, id, 0, &[V::Small(q), V::Small(d), args[2].clone()]);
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
            assert!(cache.list(p, c, id, 0, &args).is_none());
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
            assert!(matches!(cache.list(p,c,id,0,&args),Some(V::Small(x)) if x == expected));
        }
        let mut items = vec![V::Small(1); 64];
        items.push(V::Bit(false));
        let mixed = V::list(items.into(), value::Elements::Plain);
        let mut test = |q| cache.list(p, c, id, 0, &[V::Small(5), mixed.clone(), V::Small(q)]);
        assert!(matches!(test(1), Some(V::Small(5))));
        assert!(test(2).is_none());
        assert!(cache.0[0].code.is_none());
    });
}

#[test]
fn overflow_after_refill_disables_the_attempt() {
    let args = [V::Small(i64::MAX - 500), flat(&[1; 600])];
    check(SUM, &args, |cache, p, c, id| {
        assert!(cache.list(p, c, id, 0, &args).is_none());
        assert!(cache.0[0].code.is_none());
    });
}

const BRANCHES: &str = r#"my weight(a, xs) = case xs:
    [] -> a
    [x, ..rest] -> weight(a*3+x,rest)
my visit(n, xs, b) =
    if n == 0: weight(b,xs)+1
    else: visit(n-1,[n]+xs,b) + visit(n-1,xs,b+1)
say: visit(6,[17, -3],2)"#;

fn visit(n: i64, xs: &[i64], b: i64) -> i64 {
    if n == 0 {
        return xs.iter().fold(b, |a, x| 3 * a + x) + 1;
    }
    let mut next = vec![n];
    next.extend_from_slice(xs);
    visit(n - 1, &next, b) + visit(n - 1, xs, b + 1)
}

fn probe(src: &str, n: i64, remaining: usize, b: i64) -> Option<i64> {
    let args = [V::Small(n), flat(&[17, -3]), V::Small(b)];
    let mut answer = None;
    check(src, &args, |cache, p, c, id| {
        let result = cache.list(p, c, id, remaining, &args);
        assert_eq!(cache.0[0].code.is_some(), result.is_some());
        if let Some(V::Small(value)) = result {
            answer = Some(value);
            assert!(
                matches!(cache.list(p,c,id,remaining,&args),Some(V::Small(again)) if again==value)
            );
        }
    });
    answer
}

#[test]
fn each_child_sees_the_new_head_and_its_parents_suffix() {
    for n in [0, 1, 6, 10] {
        assert_eq!(
            probe(BRANCHES, n, n as usize, 2),
            Some(visit(n, &[17, -3], 2))
        );
    }
    assert_eq!(probe(BRANCHES, 6, 5, 2), None);
    assert_eq!(probe(BRANCHES, 257, 1000, 2), None);
    assert_eq!(probe(BRANCHES, 4, 4, i64::MAX), None);
}

#[test]
fn retained_pairs_and_effectful_scans_stay_outside_the_stack() {
    let shared = BRANCHES.replace(
        "else: visit(n-1,[n]+xs,b) + visit(n-1,xs,b+1)",
        "else:\n        my ys=[n]+xs\n        visit(n-1,ys,b) + visit(n-1,ys,b+1)",
    );
    let effect = BRANCHES.replace("[] -> a", "[] ->\n        say a\n        a");
    let grows = BRANCHES.replace(
        "else: visit(n-1,[n]+xs,b)",
        "else if n == 1: visit(0,[n]+xs,b)\n    else: visit(n-1,[n]+xs,b)",
    );
    for src in [shared, effect, grows] {
        assert_eq!(probe(&src, 6, 64, 2), None);
    }
}

#[test]
fn an_inlined_predicate_branches_on_both_outcomes() {
    let src = r#"my member(x, xs) = case xs:
    [] -> false
    [y, ..rest] -> if x == y: true else: member(x,rest)
my subsets(n, xs, i) =
    if n == 0: 1
    else if member(i,xs): subsets(n-1,xs,1-i)
    else: subsets(n-1,[i]+xs,1-i)+subsets(n-1,xs,1-i)
say: subsets(6,[17, -3],0)"#;
    assert_eq!(probe(src, 6, 6, 0), Some(16));
}

#[test]
fn a_warm_search_matches_the_observed_machine_including_depth() {
    let src = BRANCHES.replace("visit(6,[17, -3],2)", "visit(10,[17, -3],2)");
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    for depth in [1, 8, 9, 10, 11, 16] {
        assert_eq!(p.run(depth), p.observe(depth).map(|x| x.0), "{depth}");
    }
    assert_eq!(
        p.run(16).unwrap(),
        format!("{}\n", visit(10, &[17, -3], 2)).as_bytes()
    );
}

#[test]
fn fuel_exhaustion_retains_the_code_only_for_deeper_calls() {
    let args = [V::Small(17), flat(&[17, -3]), V::Small(2)];
    check(BRANCHES, &args, |cache, p, c, id| {
        assert!(cache.list(p, c, id, 20, &args).is_none());
        assert_eq!(cache.0[0].max_remaining, 20 - STEP);
        assert!(cache.0[0].code.is_some());
        let smaller = [V::Small(4), args[1].clone(), args[2].clone()];
        for same_or_shallower in (21 - STEP)..=21 {
            assert!(cache.list(p, c, id, same_or_shallower, &smaller).is_none());
        }
        assert!(
            matches!(cache.list(p,c,id,20-STEP,&smaller),Some(V::Small(x)) if x==visit(4,&[17,-3],2))
        );
        cache.restart(id + 1, 20, &smaller);
        assert!(cache.list(p, c, id, 20, &smaller).is_none());
        cache.restart(id, 20, &smaller);
        assert_eq!(cache.0[0].retries, RETRIES);
        assert!(cache.list(p, c, id, 20, &smaller).is_some());
        assert!(cache.list(p, c, id, 3, &smaller).is_none());
        cache.restart(id, 20, &smaller);
        assert!(cache.list(p, c, id, 20, &smaller).is_none());
        assert!(cache.0[0].code.is_none());
    });
}

#[test]
fn only_an_identical_empty_root_keeps_a_previously_learned_limit() {
    let args = [V::Small(17), flat(&[]), V::Small(2)];
    check(BRANCHES, &args, |cache, p, c, id| {
        cache.restart(id, 20, &args);
        assert!(cache.list(p, c, id, 20, &args).is_none());
        assert_eq!(cache.0[0].max_remaining, 20 - STEP);
        let same = [V::Small(17), V::Empty, V::Small(2)];
        cache.restart(id, 20, &same);
        assert_eq!(cache.0[0].max_remaining, 20 - STEP);
        assert_eq!(cache.0[0].retries, RETRIES);
        assert!(cache.list(p, c, id, 20, &args).is_none());
        assert_eq!(cache.0[0].retries, RETRIES);
        cache.0[0].max_remaining = 20 - 2 * STEP;
        cache.restart(id, 20, &args);
        assert_eq!(cache.0[0].max_remaining, 20 - 2 * STEP);
        cache.0[0].max_remaining -= 1;
        cache.restart(id, 20, &args);
        assert_eq!(cache.0[0].max_remaining, usize::MAX);
        assert!(cache.list(p, c, id, 20, &args).is_none());
        cache.restart(id, 21, &args);
        assert_eq!(cache.0[0].max_remaining, usize::MAX);
        assert!(cache.list(p, c, id, 21, &args).is_none());
        let small = [V::Small(3), V::Empty, V::Small(-1)];
        cache.restart(id, 21, &small);
        assert!(matches!(cache.list(p,c,id,21,&small),Some(V::Small(x)) if x==visit(3,&[],-1)));
        assert!(Root::new(id, 21, &[V::Empty, V::Empty]).is_none());
        assert!(Root::new(id, 21, &[flat(&[1])]).is_none());
        let V::List(_, xs) = flat(&[17]) else {
            unreachable!()
        };
        assert!(Root::new(id, 21, &[V::List(1, xs)]) == Root::new(id, 21, &[V::Empty]));
        assert!(Root::new(id, 21, &vec![V::Small(1); MAX_ARGS + 1]).is_none());
        assert!(
            Root::new(id, 21, &[V::Empty, V::Small(0)])
                != Root::new(id, 21, &[V::Small(0), V::Empty])
        );
    });
}

#[test]
fn only_short_helpers_wait_while_the_outer_search_is_cold() {
    let args = [V::Small(4), flat(&[17, -3]), V::Small(2)];
    check(BRANCHES, &args, |cache, p, c, id| {
        let V::List(_, seq) = flat(&[1; 8]) else {
            unreachable!()
        };
        let short = V::List(4, seq.clone());
        assert!(cache.defer(id, std::slice::from_ref(&short)));
        assert!(!cache.defer(id + 1, std::slice::from_ref(&short)));
        assert!(!cache.defer(id, &[V::List(1, seq)]));
        let V::List(_, long) = flat(&[1; 33]) else {
            unreachable!()
        };
        assert!(!cache.defer(id, &[V::List(4, long)]));
        assert!(cache.list(p, c, id, 20, &args).is_some());
        assert!(!cache.defer(id, &[short]));
    });
}
