use super::*;

fn check(source: &str, expected: &str, items: usize) {
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(source.into(), None)
        .unwrap();
    let mut report = Report::default();
    let bytes = execute::<false>(&program.0, 65536, &mut report, None).unwrap();
    assert_eq!(bytes, expected.as_bytes());
    assert_eq!(program.observe(65536).unwrap().0, bytes);
    assert_eq!(report.grouped_steps, items);
}

const CALL: &str = r#"my value n = if n < 2: n else: value(n-1) + value(n-2)
my xs = (0..<143).map: \i -> std::int::mod(i*i*23+i*7,13)
"#;

#[test]
fn direct_and_indexed_calls_preserve_both_operand_orders_and_offsets() {
    check(
        &format!(
            r#"{CALL}my total (ys:list int) =
    (5..<141).fold (-3): \s i -> s + value ys[i]
say: total xs
say: (5..<141).fold 33: \s i -> s + value xs[i]
say: xs.fold 27: \s n -> s - value n
say: xs.fold 27: \s n -> value n - s"#
        ),
        "3710\n3746\n-3713\n-25\n",
        2 * (136 + 143),
    );
}

#[test]
fn collisions_in_a_map_check_the_full_argument_and_keep_leaf_signs() {
    check(
        r#"my both n = if n < 2: n else: both(n-1) + both(n-2)
my ns = (0..<139).map: \i -> if i < 10: 5 else: -59
my xs = ns.map both
say (xs[0], xs[9], xs[10], xs[138])"#,
        "(5, 5, -59, -59)\n",
        139,
    );
}

#[test]
fn an_overflowing_fold_restarts_with_the_initial_seed() {
    check(
        &format!(r#"{CALL}say: xs.fold 9223372036854775800: \s n -> s + value n"#),
        "9223372036854779540\n",
        0,
    );
}

#[test]
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
fn closed_tail_arguments_preserve_constant_slots_and_repeated_inputs() {
    let sum = (0i64..1031).map(|i| 4 + 7 * i).sum::<i64>();
    check(
        r#"my more(n:int,a:int,b:int):int =
    if n == 0: a
    else: more(n-1,a+b,b)
my step n = more(n,4,7)
say: (0..<1031).fold 3: \s i -> s + step i"#,
        &format!("{}\n", 3 + sum),
        1031,
    );
}

#[test]
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
fn failed_inner_arithmetic_abandons_the_private_arguments() {
    check(
        r#"my twice(n:int,a:int):int =
    if n == 0: a
    else: twice(n-1,a+a)
my cost n = twice(n,3)
my xs = (0..<1031).map: \i -> if i < 1029: 1 else: 63
say: xs.fold 1: \s n -> s + cost n"#,
        &format!("{}\n", 1 + 6 * 1029 + (6i128 << 63)),
        0,
    );
}

#[test]
fn empty_slots_never_alias_a_real_argument() {
    let mut calls = 0;
    {
        let mut memo = Answers::new(|x: i64| {
            calls += 1;
            Some(x ^ 7)
        });
        for x in [0i64, 1, 64, -64, i64::MIN, i64::MAX, -1, 0] {
            assert_eq!(memo.get(x), Some(x ^ 7));
            assert_eq!(memo.get(x), Some(x ^ 7));
        }
    }
    assert_eq!(calls, 8);
}

#[test]
fn the_selected_interval_can_cross_the_ends_of_a_deque() {
    let mut xs = std::collections::VecDeque::with_capacity(16);
    for i in 0..16 {
        xs.push_back(V::Small(i));
    }
    for _ in 0..5 {
        let v = xs.pop_front().unwrap();
        xs.push_back(v);
    }
    let source = Source::Flat(&xs, 3);
    let mut got = Vec::new();
    visit(&source, 4, 6, |x| {
        got.push(x);
        Some(())
    })
    .unwrap();
    assert_eq!(got, [12, 13, 14, 15, 0, 1]);
    xs[10] = V::Unit;
    assert_eq!(visit(&Source::Flat(&xs, 3), 4, 6, |_| Some(())), None);
    assert_eq!(
        visit(&Source::Range(i64::MAX - 1), 0, 3, |_| Some(())),
        None
    );
    assert_eq!(
        visit(&Source::Range(i64::MAX - 1), 0, 2, |_| Some(())),
        Some(())
    );
}

#[test]
fn integer_back_edges_reset_all_parameters_between_fold_items() {
    let total: i64 = (1i64..=120)
        .map(|i| {
            let (mut a, mut b) = (84, i);
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a
        })
        .sum();
    check(
        r#"my reduce(a,b) = if b == 0: a else: reduce(b,std::int::mod a b)
my evaluate c = (1..120).fold 0 \s i -> s+reduce(c,i)
say: evaluate 84"#,
        &format!("{total}\n"),
        120,
    );
}

#[test]
fn back_edges_take_the_other_arm_and_read_the_original_capture() {
    let expected = (0..130i64).fold(5, |s, i| 7 + 4 * i - s);
    check(
        r#"my repeat(n,x,d) = if n > 0: repeat(n-1,x+d,d) else: x
my f d = (0..<130).fold 5 \s i -> repeat(i,7,d) - s
say: f 4"#,
        &format!("{expected}\n"),
        130,
    );
}

#[test]
fn tail_step_overflow_and_long_paths_fall_back_without_a_partial_accumulator() {
    check(
        r#"my jump(a,b) = if a == 0: b else: jump(a-1,b+1)
say: (0..<130).fold 0 \s i -> s+jump(i,9223372036854775806)"#,
        &format!("{}\n", 130i128 * 9223372036854775806 + 129 * 130 / 2),
        0,
    );
}

#[test]
fn constant_decisions_in_a_private_tree_keep_the_ordinary_depth_cost() {
    let source = r#"enum e = lit int | x | add(e,e) | mul(e,e)
my ev t v = case t:
    e::lit k -> k
    e::x -> v
    e::add(a,b) -> std::int::mod (ev a v + ev b v) 1009
    e::mul(a,b) -> std::int::mod (ev a v * ev b v) 1009
my t = e::mul(e::add(e::x,e::lit 3),e::x)
say: (0..<301).fold 5 \s x -> std::int::mod (s + ev t x) 3001"#;
    let expected = (0i64..301).fold(5, |s, i| (s + (i + 3) * i % 1009) % 3001);
    check(source, &format!("{expected}\n"), 301);
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(source.into(), None)
        .unwrap();
    for depth in 1..8 {
        assert_eq!(p.run(depth), p.observe(depth).map(|v| v.0));
    }
}

#[test]
fn rebind_a_fixed_tag_on_every_application_and_keep_multiplicity() {
    let source = r#"enum t = shift int | both(t,t)
my go x tree = case tree:
    t::shift k -> x-k
    t::both(a,b) -> go x a - go x b
my one tree = (1..110).fold 0 \s x -> s+go x tree
my a = t::shift 8
say: one a
say: one (t::both(a,t::shift 3))
say: one (t::both(a,a))"#;
    check(source, "5225\n-550\n0\n", 330);
}

#[test]
fn an_unbounded_shared_tree_returns_to_the_ordinary_interpreter() {
    let source = r#"enum t = leaf | both(t,t)
my go tree x = case tree:
    t::leaf -> x
    t::both(a,b) -> go a x + go b x
my branch a = t::both(a,a)
my t0 = branch t::leaf
my t1 = branch (branch (branch t0))
my t2 = branch (branch (branch t1))
my tree = branch t2
say: (0..<80).fold 0 \s x -> s+go tree x"#;
    check(source, "808960\n", 0);
}

#[test]
fn local_nonresuming_handlers_keep_the_two_exits_and_their_depth() {
    let source = r#"act stop:
    our failed: int -> never
my half x = if std::int::mod x 3 == 0: stop::failed x else: std::int::div x 2
my safe(x: [stop] _) = catch x:
    stop::failed v, _ -> 0-v
    v -> v
my f n = (0..<n).fold 0 \s i -> s+safe(half i)
say: f 999"#;
    let expected: i64 = (0..999).map(|x| if x % 3 == 0 { -x } else { x / 2 }).sum();
    check(source, &format!("{expected}\n"), 999);
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(source.into(), None)
        .unwrap();
    for depth in 0..9 {
        assert_eq!(p.run(depth), p.observe(depth).map(|r| r.0));
    }
}

#[test]
fn local_exits_still_evaluate_payloads_and_skip_unselected_operations() {
    let source = r#"act bad:
    our oops: int -> never
my half x = if x < 0: bad::oops (std::int::div 1 0) else: std::int::div x 2
my safe(x: [bad] _) = catch x:
    bad::oops v,_ -> 8
    v -> v
say: (0..<191).fold 0: \s i -> s+safe(half i)"#;
    let lib = Prelude::standard().unwrap();
    let run = |s: String| {
        let p = lib.compile_cps_program_at(s.into(), None).unwrap();
        let result = p.run(1024);
        assert_eq!(result, p.observe(1024).map(|r| r.0));
        result
    };
    assert_eq!(run(source.into()).unwrap(), b"9025\n");
    assert_eq!(
        run(source.replace("x < 0", "x > 165")).unwrap_err(),
        RuntimeError::Abort("division by zero".into())
    );
}

#[test]
fn requests_can_escape_a_different_inner_handler_and_can_resume_twice() {
    check(
        r#"act stop:
    our out: int -> never
act bad:
    our oops: int -> never
my g i = if i == 119: stop::out i else if i < 100: bad::oops i else: i
my trap(x: [bad] _) = catch x:
    bad::oops v,_ -> 0-v
    v -> v
my body n = (0..<n).fold 0: \s i -> s + trap(g i)
my outside(x: [stop] _) = catch x:
    stop::out v,_ -> 3*v
    v -> v
say: outside (body 300)"#,
        "357\n",
        0,
    );
    check(
        r#"act alarm:
    our problem: int -> int
my calc n = if n < 100: alarm::problem (n+2) else: n
my recover(x: [alarm] _) = catch x:
    alarm::problem v,k -> k (2*v) + k (v-1)
    n -> n
say: (0..<250).fold 0: \s i -> s + recover(calc i)"#,
        "41525\n",
        0,
    );
}

#[test]
fn fixed_length_recurrences_are_affine_in_the_range_item() {
    let src = r#"my walk n a b = if n == 0: b else: walk (n-1) (a+n) (b+a)
my one i = walk 64 i 5
say: (0..<256).fold 0: \s i -> s + one i
say: (5..<133).fold 17: \s i -> s - walk 4096 i 5"#;
    let step = |x, n| {
        let (mut a, mut b) = (x, 5i64);
        for j in (1..=n).rev() {
            (a, b) = (a + j, b + a);
        }
        b
    };
    let total: i64 = (0..256).map(|i| step(i, 64)).sum();
    let reverse = (5..133).fold(17, |s, i| s - step(i, 4096));
    check(src, &format!("{total}\n{reverse}\n"), 384);
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    for depth in 0..=8 {
        assert_eq!(
            program.run(depth),
            program.observe(depth).map(|(bytes, _)| bytes)
        );
    }
}

#[test]
fn an_inner_overflow_or_an_early_fold_overflow_cannot_be_cancelled() {
    // The last input would overflow the addition before the subtraction.
    // The returned sum of the counters stays small.
    check(
        r#"my walk n x y = if n == 0: y else: walk (n-1) (x+1-1) (y+1)
my one i = walk 48 i 0
say: (9223372036854775679..9223372036854775807).fold 0: \s i -> s + one i"#,
        "6192\n",
        0,
    );
    let source = r#"my walk n x = if n == 0: x else: walk (n-1) (x+1-1)
my one i = walk 48 i
say: ((-64)..64).fold 9223372036854775807: \s i -> s - one i"#;
    check(source, "9223372036854775807\n", 0);
}

#[test]
fn a_powered_permutation_checks_the_last_item_too() {
    check(
        r#"my walk n x y = if n == 0: y else: walk (n-1) y (x+1-1)
say: (0..<256).fold 0: \s i -> s + walk 4097 i 5"#,
        "32640\n",
        256,
    );
    check(
        r#"my walk n x y = if n == 0: y else: walk (n-1) y (x+1-1)
say: (9223372036854775679..9223372036854775807).fold 0: \s i -> s + walk 1024 i 5"#,
        "645\n",
        0,
    );
}
mod resumed;
