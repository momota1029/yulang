#[path = "replay.rs"]
pub(crate) mod replay;
use super::Op::*;
use super::*;
use crate::effect::call::Permission::{Glob, Hidden, Only};
use std::sync::Arc;

const A: Key = (0, 1);
const B: Key = (1, 1);

fn int(i: i32) -> Word {
    Word::Scalar(Value::Num(i.into()))
}

fn unit() -> Op {
    Lit(Word::Unit)
}

fn num(i: i32) -> Op {
    Lit(int(i))
}

fn bit(b: bool) -> Op {
    Lit(Word::Scalar(Value::Bit(b)))
}

fn program(cells: Vec<Op>) -> Program {
    Program::new(Term::new(cells).unwrap())
}

fn done<'p>(p: Pulse<'p>) -> Item<'p> {
    let Pulse::Done(v) = p else {
        panic!("expected normal completion")
    };
    v
}

fn execute(code: &Program) -> Item<'_> {
    let vm = Runtime::new(&[]);
    done(vm.drive(vm.start(code, vec![]), 400))
}

#[test]
fn only_addresses_are_bounds_checked_at_load_time() {
    assert!(matches!(Term::new(vec![]), Err(CodeError::Empty)));
    for c in [
        App(0, 1),
        LetE(2, 0),
        Branch(0, 0, 2),
        Pair(0, 1),
        Record(usize::MAX, 0, 2),
        Handler(A, 0, 1, 0),
        Request(A, usize::MAX),
        Lam(1),
    ] {
        assert!(matches!(
            Term::new(vec![unit(), c]),
            Err(CodeError::Forward { parent: 1, .. })
        ))
    }
    let code = program(vec![Var(usize::MAX), Variant(usize::MAX, 0)]);
    let vm = Runtime::new(&[]);
    assert!(matches!(vm.drive(vm.start(&code, vec![]), 8), Pulse::Error));
}

#[test]
fn constructors_project_in_source_order_and_let_demands_its_value() {
    let code = program(vec![
        num(5),
        EmptyRecord,
        Record(3, 0, 1),
        num(8),
        Record(3, 3, 2),
        Field(3, 4),
        Variant(77, 5),
        Pair(4, 6),
        Fst(7),
        Snd(7),
        Pair(8, 9),
    ]);
    let value = execute(&code);
    let (r, x) = value.as_pair().unwrap();
    assert_eq!(r.field(3).unwrap().as_word(), Some(&int(8)));
    let (i, v) = x.as_variant().unwrap();
    assert_eq!(i, 77);
    assert_eq!(v.as_word(), Some(&int(8)));
    let p = program(vec![unit(), Request(A, 0), num(2), LetE(1, 2)]);
    let vm = Runtime::new(&[]);
    assert!(matches!(
        vm.drive(vm.start(&p, vec![]), 16),
        Pulse::Request(_)
    ));
}

#[test]
fn application_defers_the_operand_and_keeps_captured_slots() {
    // let p = 11 in (fun _ => p) (request A ())
    let p = program(vec![
        num(11),
        Var(1),
        Lam(1),
        unit(),
        Request(A, 3),
        App(2, 4),
        LetE(0, 5),
    ]);
    assert_eq!(execute(&p).as_word(), Some(&int(11)));
    let p = program(vec![
        bit(false),
        unit(),
        Request(B, 1),
        num(7),
        Branch(0, 2, 3),
    ]);
    assert_eq!(execute(&p).as_word(), Some(&int(7)));
}

fn multi() -> Program {
    // A followed by B. The inner B handler resumes with 7.
    // A's arm resumes twice, with 3 and 4. A's value arm never reenters.
    program(vec![
        unit(),
        Request(A, 0),
        Request(B, 0),
        Pair(1, 2),
        Var(0),
        Var(1),
        num(7),
        App(5, 6),
        Handler(B, 3, 4, 7),
        num(99),
        num(3),
        num(4),
        App(5, 10),
        App(5, 11),
        Pair(12, 13),
        Handler(A, 8, 9, 14),
    ])
}

#[test]
fn multi_shot_handler_saves_only_the_inside_and_the_skipped_wall() {
    let p = multi();
    let v = execute(&p);
    let (l, r) = v.as_pair().unwrap();
    for (answer, n) in [(l, 3), (r, 4)] {
        let (x, y) = answer.as_pair().unwrap();
        assert_eq!(x.as_word(), Some(&int(n)));
        assert_eq!(y.as_word(), Some(&int(7)));
    }
}

#[test]
fn matching_handler_is_not_installed_around_the_resumption() {
    let p = program(vec![
        unit(),
        Request(A, 0),
        Pair(1, 1),
        Var(0),
        Var(1),
        num(4),
        App(4, 5),
        Handler(A, 2, 3, 6),
    ]);
    let vm = Runtime::new(&[]);
    let h = vm.drive(vm.start(&p, vec![]), 120);
    for n in [13, 14] {
        let feed = Feed::Answer(Item::word(int(n)));
        let v = done(vm.drive(vm.feed(&h, feed).unwrap(), 40));
        let (a, b) = v.as_pair().unwrap();
        assert_eq!(a.as_word(), Some(&int(4)));
        assert_eq!(b.as_word(), Some(&int(n)));
    }
}

fn weighted() -> Program {
    use super::Boundary::{Protect, Release};
    program(vec![
        unit(),
        Request(A, 0),
        Boundary(Release(3, Hidden), 1),
        Boundary(Protect(4, Hidden), 2),
        Boundary(Protect(3, Glob), 3),
        Boundary(Release(4, Only(vec![A.0])), 4),
        Var(0),
        num(1),
        Handler(A, 5, 6, 7),
        Boundary(Protect(3, Hidden), 8),
        num(2),
        Handler(A, 9, 6, 10),
        Boundary(Release(4, Hidden), 11),
        num(3),
        Handler(A, 12, 6, 13),
    ])
}

#[test]
fn negative_weights_are_preserved_until_every_coordinate_cancels() {
    let p = weighted();
    assert_eq!(execute(&p).as_word(), Some(&int(3)));
    let q = program(p.entries()[0].cells()[..9].to_vec());
    let vm = Runtime::new(&[]);
    let Pulse::Request(m) = vm.drive(vm.start(&q, vec![]), 60) else {
        panic!()
    };
    assert_eq!(m.occurrence.key, A);
    assert!(!m.occurrence.visible());
    assert_eq!(m.occurrence.weights()[&3], (-1).into());
    assert_eq!(m.occurrence.weights()[&4], 1.into());
}

#[test]
fn observe_both_first_class_payload_and_resumption() {
    let p = program(vec![Var(0), Lam(0), Request(A, 1)]);
    let vm = Runtime::new(&[]);
    let h = vm.drive(vm.start(&p, vec![]), 50);
    for how in [Feed::CallPayload, Feed::CallResume] {
        let x = vm.feed(&h, how(Job::word(int(8)))).unwrap();
        assert_eq!(done(vm.drive(x, 10)).as_word(), Some(&int(8)));
    }
    assert!(vm.feed(&h, Feed::CallResult(Job::word(int(5)))).is_none());
    let h = vm.drive(vm.feed(&h, Feed::Answer(Item::word(int(5)))).unwrap(), 30);
    let h = vm.drive(
        vm.feed(&h, Feed::CallResult(Job::word(int(5)))).unwrap(),
        30,
    );
    assert!(matches!(h, Pulse::Error));
    assert!(vm.feed(&h, Feed::Answer(Item::word(int(5)))).is_none());
}

#[test]
fn typed_abort_is_terminal_and_a_malformed_abort_is_an_error() {
    let p = program(vec![
        Var(0),
        Lit(Word::Scalar(Value::Text(Arc::from("stop")))),
        App(0, 1),
    ]);
    let q = program(vec![Var(0), num(1), App(0, 1)]);
    let vm = Runtime::new(&[]);
    let run = |code| vm.drive(vm.start(code, vec![Job::value(Item::abort())]), 25);
    let h = run(&p);
    assert!(matches!(&h,Pulse::Abort(s) if &**s=="stop"));
    assert!(vm.feed(&h, Feed::Answer(Item::word(int(1)))).is_none());
    assert!(matches!(run(&q), Pulse::Error));
}

#[test]
fn closures_globals_and_local_recursion_use_the_same_argument_slot() {
    let identity = program(vec![Var(0), Lam(0)]);
    let f = Term::new(vec![
        Var(0),
        Var(1),
        bit(false),
        App(1, 2),
        num(81),
        Branch(0, 3, 4),
        Lam(5),
    ])
    .unwrap();
    let local = program(vec![Var(0), bit(true), App(0, 1)]).group(f);
    let entry = program(vec![Var(0), bit(true), App(0, 1)]);
    // Global zero calls one with false, global one calls zero with false.
    let library = [
        program(vec![
            Var(0),
            Var(2),
            bit(false),
            App(1, 2),
            num(80),
            Branch(0, 3, 4),
        ]),
        program(vec![
            Var(0),
            Var(1),
            bit(false),
            App(1, 2),
            num(82),
            Branch(0, 3, 4),
        ]),
    ];
    assert_eq!(execute(&local).as_word(), Some(&int(81)));
    let vm = Runtime::new(&library);
    let h = vm.drive(vm.start(&entry, vec![]), 120);
    assert_eq!(done(h).as_word(), Some(&int(82)));
    let h = vm.drive(vm.start(&identity, vec![]), 10);
    let (s, read) = vm.exchange(
        &h,
        Feed::CallResult(vm.job(&entry, vec![Job::value(Item::external(int(1)))])),
    );
    assert!(!read);
    assert_eq!(done(vm.drive(s.unwrap(), 120)).as_word(), Some(&int(80)));
    for (i, expected) in [(-1, false), (0, true), (3, true)] {
        let h = Job::value(Item::external(int(i))).start();
        let h = vm.drive(h, 0);
        let (s, read) = vm.exchange(
            &h,
            Feed::CallResult(Job::word(Word::Scalar(Value::Bit(false)))),
        );
        assert_eq!(read, expected);
        let v = vm.drive(s.unwrap(), 100);
        if i == 0 {
            assert_eq!(done(v).as_word(), Some(&int(80)));
        } else {
            assert!(matches!(v, Pulse::Error));
        }
    }
}

#[test]
fn repeated_single_steps_observe_the_same_value_and_cost() {
    let p = program(vec![
        num(8),
        Request(A, 0),
        Var(0),
        Var(1),
        App(3, 2),
        Handler(A, 1, 2, 4),
    ]);
    let vm = Runtime::new(&[]);
    let (all, total) = vm.drive_counted(vm.start(&p, vec![]), 100);
    let mut s = vm.start(&p, vec![]);
    let mut cost = 0;
    for _ in 0..101 {
        let (h, reads) = vm.drive_counted(s, 0);
        assert!(reads <= 1);
        cost += reads;
        match h {
            Pulse::Step(t) => s = t,
            _ => {
                assert_eq!(cost, total);
                assert_eq!(done(h).as_word(), done(all).as_word());
                return;
            }
        }
    }
    panic!("never completed")
}

#[test]
fn suspended_nontermination_uses_no_unfolding_limit() {
    let p = program(vec![num(0)]).group(Term::new(vec![Var(0)]).unwrap());
    let vm = Runtime::new(&[]);
    let mut s = vm.start(&p, vec![]);
    for _ in 0..4 {
        let (Pulse::Step(t), count) = vm.drive_counted(s, 49_999) else {
            panic!()
        };
        assert!(count <= 50_000);
        s = t
    }
}

#[test]
fn release_a_deep_non_tail_stack_and_a_captured_immutable_environment() {
    let mut cells = vec![num(0)];
    for i in 0..35_000 {
        cells.push(Variant(i, i));
    }
    let p = program(cells);
    let v = execute_bounded(&p, 100_000);
    assert_eq!(v.as_variant().unwrap().0, 34_999);
    drop(v);
    // Every iteration passes an unevaluated argument closing over its caller.
    let rec = [program(vec![Var(1), Var(0), App(0, 1)])];
    let root = program(vec![Var(0), unit(), App(0, 1)]);
    let vm = Runtime::new(&rec);
    let (h, reads) = vm.drive_counted(vm.start(&root, vec![]), 120_000);
    assert!(matches!(h, Pulse::Step(_)));
    // Group, application, variable, global. This loop reaches the one-read bound.
    assert_eq!(reads, 120_001);
    drop(h)
}

fn execute_bounded(p: &Program, n: usize) -> Item<'_> {
    let vm = Runtime::new(&[]);
    done(vm.drive(vm.start(p, vec![]), n))
}
