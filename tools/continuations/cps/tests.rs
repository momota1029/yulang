use super::*;
use Op::*;
use fixtures::*;
use yu_core::effect::bytecode::{Feed, Item, Program, Pulse, Runtime};

pub(super) fn same(x: &V, y: &Item<'_>) {
    match x {
        V::Leaf(w) => assert_eq!(y.as_word(), Some(w)),
        V::Pair(p) => {
            let (a, b) = y.as_pair().unwrap();
            same(&p.0, a);
            same(&p.1, b);
        }
        V::Variant(i, v) => {
            let (tag, word) = y.as_variant().unwrap();
            assert_eq!(*i, tag);
            same(v, word);
        }
        _ => panic!("expected an observable result"),
    }
}

fn numbers(x: &V, out: &mut Vec<Word>) {
    match x {
        V::Leaf(w) => out.push(w.clone()),
        V::Pair(p) => {
            numbers(&p.0, out);
            numbers(&p.1, out);
        }
        V::Variant(_, v) => numbers(v, out),
        _ => panic!("unexpected function or record"),
    }
}

fn check(term: Term, expected: &[i32]) {
    let program = Program::new(term);
    let vm = Runtime::new(&[]);
    let Pulse::Done(output) = vm.drive(vm.start(&program, vec![]), 100_000) else {
        panic!("oracle")
    };
    for select in [false, true] {
        let code = Code::lower(&program.entries()[0], select);
        for mode in Mode::ALL {
            let Ok(v) = code.run(mode, &mut Stats::default(), 100_000) else {
                panic!("candidate")
            };
            same(&v, &output);
            let mut words = Vec::new();
            numbers(&v, &mut words);
            assert_eq!(words, expected.iter().copied().map(int).collect::<Vec<_>>());
        }
    }
}

#[test]
fn one_compilation_two_different_callers() {
    check(escape(), &[1, 7, 2, 8]);
}

#[test]
fn answer_suspends_then_resumes_twice() {
    check(interrupted(0), &[3, 10, 4, 10]);
}

#[test]
fn different_protections_in_one_suffix() {
    check(protected(), &[1, 5, 7]);
}

#[test]
fn pure_definitions_need_no_join() {
    let t = pure();
    let code = Code::lower(&t, true);
    assert!(code.joins.is_empty());
    assert!(matches!(
        code.blocks.last().unwrap().entry,
        lower::Entry::Direct
    ));
    check(t, &[1]);
}

#[test]
fn evidence_skips_probes_but_retains_all_crossed_handlers() {
    let t = deep(256);
    let code = Code::lower(&t, true);
    for mode in Mode::ALL {
        let mut stats = Stats::default();
        assert!(code.run(mode, &mut stats, 10000).is_ok());
        assert_eq!(
            stats.probes,
            match mode {
                Mode::Scan => 257,
                Mode::Index => 1,
                _ => 0,
            }
        );
        assert_eq!(stats.restored, 256);
        assert_eq!(stats.jumps, usize::from(mode.jumps()));
        assert_eq!(
            stats.registrations,
            if mode == Mode::Index { 513 } else { 0 }
        );
    }
    check(t, &[9]);
}

#[test]
fn the_same_var_cell_is_strict_in_a_let_and_suspended_in_a_lambda() {
    // The first branch uses Var(0) in a strict context. The lambda
    // forces that same cell with a suspended argument in the other.
    let ops = vec![
        Var(0),
        num(3),
        LetE(1, 0),
        Lam(0),
        Lit(Word::Unit),
        Request(A, 4),
        App(3, 5),
        Lit(Word::Scalar(Value::Bit(false))),
        Branch(7, 2, 6),
        Var(1),
        num(8),
        App(9, 10),
        Handler(A, 8, 0, 11),
    ];
    let t = Term::new(ops).unwrap();
    assert!(matches!(
        Code::lower(&t, true).blocks[0].entry,
        lower::Entry::Force(0)
    ));
    check(t, &[8]);
}

#[test]
fn unused_function_argument_is_not_called() {
    check(
        Term::new(vec![
            num(11),
            Var(1),
            Lam(1),
            Lit(Word::Unit),
            Request(A, 3),
            App(2, 4),
            LetE(0, 5),
        ])
        .unwrap(),
        &[11],
    );
}

#[test]
fn only_live_variables_cross_the_request() {
    // let live = 11 in let dead = 99 in catch (get(),live)
    let ops = vec![
        num(11),
        num(99),
        Lit(Word::Unit),
        Request(A, 2),
        Var(1),
        Pair(3, 4),
        Var(0),
        num(1),
        App(4, 7),
        Handler(A, 5, 6, 8),
        LetE(1, 9),
        LetE(0, 10),
    ];
    let t = Term::new(ops).unwrap();
    let mut stats = Stats::default();
    assert!(
        Code::lower(&t, true)
            .run(Mode::JumpIndex, &mut stats, 200)
            .is_ok()
    );
    assert_eq!(stats.slots, 1);
    check(t, &[1, 11]);
}

#[test]
fn projection_and_return_arms_survive_shallow_capture() {
    check(
        Term::new(vec![
            Lit(Word::Unit),
            Request(A, 0),
            Var(0),
            Var(1),
            num(9),
            App(3, 4),
            EmptyRecord,
            Record(8, 1, 6),
            Field(8, 7),
            Variant(12, 8),
            Handler(A, 9, 0, 5),
        ])
        .unwrap(),
        &[9],
    );
    check(
        Term::new(vec![
            num(5),
            num(6),
            Pair(0, 1),
            Snd(2),
            num(42),
            Handler(A, 3, 4, 4),
        ])
        .unwrap(),
        &[42],
    );
}

#[test]
fn signed_boundary_and_unhandled_request_can_be_replied_to_twice() {
    let p = Program::new(
        Term::new(vec![
            num(3),
            Request(A, 0),
            num(8),
            Pair(1, 2),
            Op::Boundary(super::Boundary::Release(9, Permission::Only(vec![2])), 3),
            Op::Boundary(super::Boundary::Protect(9, Permission::Glob), 4),
            Var(0),
            num(99),
            Handler(A, 5, 6, 7),
        ])
        .unwrap(),
    );
    let vm = Runtime::new(&[]);
    let pulse = vm.drive(vm.start(&p, vec![]), 100);
    let Pulse::Request(q) = &pulse else { panic!() };
    assert_eq!(q.occurrence.weights().get(&9), Some(&(-1).into()));
    for select in [false, true] {
        let code = Code::lower(&p.entries()[0], select);
        for mode in Mode::ALL {
            let mut stats = Stats::default();
            let Err(Stop::Request(k, v, w, saved)) = code.run(mode, &mut stats, 100) else {
                panic!()
            };
            assert_eq!(k, q.occurrence.key);
            same(&v, &q.payload);
            assert_eq!(w, Weights::from([(9, -1)]));
            for x in [2, 7] {
                let next = vm.feed(&pulse, Feed::Answer(Item::word(int(x)))).unwrap();
                let Pulse::Done(result) = vm.drive(next, 100) else {
                    panic!()
                };
                let mut ctx = evidence::Context::new(&code, mode);
                let job = ctx.invoke(&saved, V::Leaf(int(x)), &mut stats);
                let Ok(actual) = code.drive(ctx, &mut stats, 100, job) else {
                    panic!()
                };
                same(&actual, &result);
            }
        }
    }
}

#[test]
fn pass_escaped_k_as_a_thunk_to_an_unknown_function() {
    // As in escape, but a closure takes k as its delayed parameter
    // and uses it twice, under different handlers.
    let t = escape();
    let mut ops = t.cells().to_vec();
    ops.pop();
    ops.push(Lam(20));
    ops.push(App(21, 2));
    ops.push(LetE(9, 22));
    check(Term::new(ops).unwrap(), &[1, 7, 2, 8]);
}

#[test]
fn repeated_forcing_is_not_memoized() {
    // A lambda demands its parameter twice. The handler must be
    // reinstalled explicitly for the second request.
    let ops = vec![
        Var(0),
        Pair(0, 0),
        Lam(1),
        Lit(Word::Unit),
        Request(A, 3),
        App(2, 4),
        Var(1),
        num(1),
        App(6, 7),
        num(2),
        App(6, 9),
        Handler(A, 8, 0, 10),
        Handler(A, 5, 0, 11),
    ];
    check(Term::new(ops).unwrap(), &[1, 2]);
}

#[test]
fn one_saved_value_accepts_distinct_outer_evidence_and_return_paths() {
    let term = escape();
    let code = Code::lower(&term, true);
    let mut stats = Stats::default();
    let outer = || evidence::Context::new(&code, Mode::JumpIndex);
    let Ok(V::Resume(k)) = code.drive(outer(), &mut stats, 500, Job::Eval(9, Env::default()))
    else {
        panic!()
    };
    for i in 0..128 {
        let mut ctx = outer();
        let site = if i % 2 == 0 { 14 } else { 19 };
        let lower::Entry::Install { slot, ret, arm, .. } = code.blocks[site].entry else {
            panic!()
        };
        ctx.push(Frame::Finish(Finish::Pair, V::Leaf(int(i))), &mut stats);
        ctx.push(
            Frame::Handler {
                installation: 0,
                slot,
                ret,
                arm,
                env: Env::default(),
            },
            &mut stats,
        );
        let job = ctx.invoke(&k, V::Leaf(int(i + 1)), &mut stats);
        let Ok(v) = code.drive(ctx, &mut stats, 500, job) else {
            panic!()
        };
        let mut result = vec![];
        numbers(&v, &mut result);
        assert_eq!(result, [int(i), int(i + 1), int(7 + i % 2)]);
    }
    // The previous 128 installations must not be reachable.
    let mut bare = outer();
    let job = bare.invoke(&k, V::Leaf(int(0)), &mut stats);
    assert!(matches!(
        code.drive(bare, &mut stats, 500, job),
        Err(Stop::Request(A, ..))
    ));
}

#[test]
fn the_same_shallow_capture_keeps_b_but_rebinds_a() {
    use lower::Action;
    use route::Route::*;
    for (key, expected, routes, jumps, probes) in [
        (A, [1, 7, 2, 8], [Local(2), Outer(2)], 1, 2),
        (B, [1, 9, 2, 9], [Local(2), Local(1)], 3, 0),
    ] {
        let t = reenter(key);
        let code = Code::lower(&t, true);
        let emitted = code
            .joins
            .iter()
            .filter_map(|j| match j.action {
                Action::Send { route, .. } => Some(route),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(emitted, routes);
        assert_eq!(code.directory.width, usize::from(key == A));
        for mode in [Mode::JumpScan, Mode::JumpIndex, Mode::Bulk, Mode::Slices] {
            let mut stats = Stats::default();
            assert!(code.run(mode, &mut stats, 500).is_ok());
            assert_eq!((stats.jumps, stats.probes), (jumps, probes));
            assert_eq!(
                stats.registrations,
                if key == A && mode == Mode::JumpIndex {
                    3
                } else {
                    0
                }
            );
        }
        check(t, &expected);
    }
}

#[test]
fn payload_can_suspend_before_choosing_the_receiver() {
    // The first request is inside the payload of the second.
    for (key, expected, jumps) in [(A, [7, 8], 1), (B, [9, 9], 3)] {
        let mut ops = reenter(key).cells().to_vec();
        ops[2] = Request(key, 1);
        ops[3] = LetE(0, 2);
        let term = Term::new(ops).unwrap();
        let mut stats = Stats::default();
        assert!(
            Code::lower(&term, true)
                .run(Mode::JumpIndex, &mut stats, 500)
                .is_ok()
        );
        assert_eq!(stats.jumps, jumps);
        check(term, &expected);
    }
}

#[test]
fn shared_send_and_protection_invalidate_static_destinations() {
    for term in [escape(), protected()] {
        let code = Code::lower(&term, true);
        let mut stats = Stats::default();
        assert!(code.run(Mode::JumpIndex, &mut stats, 500).is_ok());
        assert_eq!(stats.jumps, 0);
        assert_eq!(code.directory.width, 1);
    }
}

#[test]
fn register_only_dynamic_keys_even_when_reinstalling_skipped_handlers() {
    let t = interrupted(256);
    let code = Code::lower(&t, true);
    assert_eq!(code.directory.width, 1);
    for (mode, jumps, probes, registrations) in [
        (Mode::Scan, 0, 260, 0),
        (Mode::Index, 0, 2, 770),
        (Mode::JumpScan, 1, 258, 0),
        (Mode::Bulk, 1, 258, 0),
        (Mode::Slices, 1, 258, 0),
        (Mode::JumpIndex, 1, 1, 1),
    ] {
        let mut stats = Stats::default();
        assert!(code.run(mode, &mut stats, 10000).is_ok());
        assert_eq!(
            (stats.jumps, stats.probes, stats.registrations),
            (jumps, probes, registrations)
        );
        assert_eq!(stats.restored, 516);
    }
    check(t, &[3, 10, 4, 10]);
}

#[test]
fn recapture_shares_skipped_handlers_and_preserves_the_new_frame() {
    for consume in [false, true] {
        let t = recapture(256, consume);
        let code = Code::lower(&t, true);
        for mode in [Mode::Slices, Mode::Bulk] {
            let mut stats = Stats::default();
            assert!(code.run(mode, &mut stats, 10000).is_ok());
            assert_eq!(stats.restored, if consume { 1028 } else { 514 });
            if mode == Mode::Slices {
                assert_eq!((stats.copied, stats.recut), (0, 512));
                assert_eq!(stats.spans, if consume { 6 } else { 2 });
                assert_eq!(stats.reads, if consume { 516 } else { 2 });
            } else {
                assert_eq!(stats.copied, stats.restored);
                assert_eq!((stats.spans, stats.reads, stats.recut), (0, 0, 0));
            }
        }
        check(t, if consume { &[1, 7, 2, 8] } else { &[7, 8] });
    }
}

#[test]
fn unhandled_recapture_can_be_answered_under_every_caller_representation() {
    // Remove the first B handler and expose a pair under 16 borrowed
    // handlers. The second send has no local receiver. Both answers must
    // return through the same saved handlers and a private Finish(Pair).
    let source = recapture(16, true);
    let mut ops = source.cells().to_vec();
    let LetE(first, both) = ops.pop().unwrap() else {
        panic!()
    };
    let Pair(left, _) = ops[both] else { panic!() };
    let Handler(_, call, _, _) = ops[left] else {
        panic!()
    };
    ops.truncate(call + 1);
    ops.push(LetE(first, call));
    let program = Program::new(Term::new(ops).unwrap());
    let vm = Runtime::new(&[]);
    let pulse = vm.drive(vm.start(&program, vec![]), 1000);
    let Pulse::Request(request) = &pulse else {
        panic!()
    };
    assert_eq!(request.occurrence.key, B);
    let code = Code::lower(&program.entries()[0], true);
    let mut stats = Stats::default();
    let Err(Stop::Request(B, payload, weights, saved)) = code.run(Mode::Slices, &mut stats, 1000)
    else {
        panic!()
    };
    same(&payload, &request.payload);
    assert!(weights.is_empty());
    assert_eq!((saved.len(), stats.recut), (17, 16));
    for x in [10, 20] {
        let next = vm.feed(&pulse, Feed::Answer(Item::word(int(x)))).unwrap();
        let Pulse::Done(expected) = vm.drive(next, 1000) else {
            panic!()
        };
        for mode in Mode::ALL {
            let mut ctx = evidence::Context::new(&code, mode);
            let job = ctx.invoke(&saved, V::Leaf(int(x)), &mut stats);
            let Ok(value) = code.drive(ctx, &mut stats, 1000, job) else {
                panic!()
            };
            same(&value, &expected);
        }
    }
}

#[test]
fn a_direct_jump_into_a_saved_span_publishes_only_one_borrowed_frame() {
    let t = trim(256);
    let code = Code::lower(&t, true);
    let mut stats = Stats::default();
    assert!(code.run(Mode::Slices, &mut stats, 10000).is_ok());
    assert_eq!((stats.jumps, stats.probes), (2, 0));
    assert_eq!((stats.restored, stats.reads), (261, 260));
    assert_eq!((stats.recut, stats.compacted), (1, 1));
    check(t, &[1, 7]);
}

#[test]
fn adaptive_switches_representation_between_two_captures() {
    // The first return label can issue B. The second is Finish(Pair):
    // it has no request of its own and can use a flat copy.
    for (term, copied, reads, spans, recut) in [
        (recapture(256, true), 514, 2, 2, 512),
        (recapture(256, false), 0, 2, 2, 512),
        (recapture(1, false), 4, 0, 0, 0),
        (deep(256), 256, 0, 0, 0),
    ] {
        let code = Code::lower(&term, true);
        let mut stats = Stats::default();
        assert!(code.run(Mode::Adaptive, &mut stats, 10000).is_ok());
        assert_eq!(
            (stats.copied, stats.reads, stats.spans, stats.recut),
            (copied, reads, spans, recut)
        );
    }
}
