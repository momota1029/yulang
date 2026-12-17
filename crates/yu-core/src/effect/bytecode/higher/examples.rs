//! Cases that require the later use of the value, not its opaque tag.
use super::{
    Source::{self, Delay, Result as Capture},
    report::Cases,
    *,
};
use Op::*;

const A: Key = (2, 3);
const B: Key = (7, 11);
const STOP: Turn = (80, None);
const STEP: Turn = (0, None);

fn int(i: i32) -> Word {
    Word::Scalar(Value::Num(i.into()))
}

fn unit() -> Op {
    Lit(Word::Unit)
}

fn program(ops: Vec<Op>) -> Program {
    Program::new(Term::new(ops).unwrap())
}

fn trial<'p>(
    program: &'p Program,
    sources: Vec<Source<'p>>,
    bindings: &[usize],
    turns: &[Turn],
) -> Trial<'p> {
    Trial {
        sources,
        program,
        bindings: bindings.to_vec(),
        turns: turns.to_vec(),
    }
}

impl Report {
    fn observations(&self) -> &[Observation] {
        self.body.as_deref().expect("all slots prepared")
    }

    fn terminal(&self) -> &str {
        let last = self.observations().last().expect("at least one turn");
        assert!(!last.continues);
        &last.output
    }

    fn expect_int(&self, n: i32) {
        assert_eq!(self.terminal(), format!(".done (.leaf (.int ({n})))"));
    }
}

pub(super) fn ordinary(cases: &mut Cases) {
    let cap = program(vec![Var(1), Lam(0)]);
    let apply = program(vec![Var(0), unit(), App(0, 1)]);
    let args = |n| vec![Source::Word(int(n)), Capture(&cap, vec![0], 8)];
    for (name, n) in [("Closure", 42), ("ClosureOther", 43)] {
        cases
            .record(name, &[], trial(&apply, args(n), &[0], &[STEP, STEP, STOP]))
            .expect_int(n);
    }
    cases.distinguish("Closure", "ClosureOther");

    // Claim a request payload instead of the returned value.
    let payload = program(vec![Var(1), Lam(0), Request(A, 1)]);
    let supplies = vec![Source::Word(int(14)), Source::Payload(&payload, vec![0], 8)];
    cases
        .record("Extract", &[], trial(&apply, supplies, &[0], &[STOP]))
        .expect_int(14);

    // Send a previously evaluated closure down all four exchange paths.
    let call = program(vec![Var(0), unit(), App(0, 1), Lam(2)]);
    let request = program(vec![Var(0), unit(), App(0, 1), Lam(2), Request(A, 3)]);
    let resume = program(vec![unit(), Request(A, 0), App(1, 0)]);
    for (name, p, input) in [
        ("Answer", &resume, Input::Answer(0)),
        ("Result", &call, Input::Result(0)),
        ("Payload", &request, Input::Payload(0)),
        ("Resume", &resume, Input::Resume(0)),
    ] {
        let ts = [(16, Some(input)), STEP, STOP];
        cases
            .record(name, &[], trial(p, args(31), &[], &ts))
            .expect_int(31);
    }

    // Answer B with the closure after starting a resumption of A.
    let delayed = program(vec![unit(), Request(B, 0)]);
    let mut data = args(23);
    data.push(Delay(&delayed, vec![]));
    let actions = [
        (15, Some(Input::Resume(0))),
        (15, Some(Input::Answer(1))),
        STOP,
    ];
    let log = cases.record("DuringResume", &[], trial(&resume, data, &[], &actions));
    assert!(log.observations()[1].output.starts_with(".request (7, 11)"));
    log.expect_int(23);

    // The closure keeps a still-unevaluated job. Reading the capture
    // is what issues the request, in the consumer's continuation.
    let data = vec![
        Source::Word(int(84)),
        Delay(&delayed, vec![]),
        Capture(&cap, vec![0], 9),
    ];
    let ts = [(25, Some(Input::Answer(2))), STOP];
    let log = cases.record("CapturedJob", &[], trial(&apply, data, &[0], &ts));
    assert!(log.observations()[0].output.starts_with(".request (7, 11)"));
    log.expect_int(84);

    // The returned closure carries both a recursive binding and an
    // earlier literal. It enters its own group once after it escapes.
    let bit = |b| Lit(Word::Scalar(Value::Bit(b)));
    let recursive = program(vec![Var(0)]).group(
        Term::new(vec![
            Var(0),
            Var(1),
            bit(false),
            App(1, 2),
            Var(2),
            Branch(0, 3, 4),
            Lam(5),
        ])
        .unwrap(),
    );
    let invoke = program(vec![Var(0), bit(true), App(0, 1)]);
    let data = vec![Source::Word(int(63)), Capture(&recursive, vec![0], 18)];
    cases
        .record("Recursive", &[], trial(&invoke, data, &[0], &[STOP]))
        .expect_int(63);

    // Ignored suspended code must not fire its request.
    let keep = program(vec![Lit(int(5)), Lam(0)]);
    let ts = [(8, Some(Input::Result(0))), STOP];
    cases
        .record(
            "Ignored",
            &[],
            trial(&keep, vec![Delay(&delayed, vec![])], &[], &ts),
        )
        .expect_int(5);

    // A launched closure sees its argument, the global slot, then 74.
    // A delayed job must use exactly its one supplied slot.
    let library = [program(vec![Var(0), unit(), App(0, 1)])];
    let global_cap = program(vec![Var(2), Lam(0)]);
    let identity = program(vec![Var(0)]);
    let data = vec![
        Source::Word(int(74)),
        Capture(&global_cap, vec![0], 8),
        Delay(&identity, vec![0]),
    ];
    let log = cases.record("Global", &library, trial(&identity, data, &[], &ts));
    assert!(log.observations()[0].exchange);
    log.expect_int(74);

    // A positive but unrepresentable library index is still billed as
    // a miss. Truncating to usize would run slot zero and fire B.
    let index = Word::Scalar(Value::Num(num_bigint::BigInt::from(1) << 200));
    let bad = program(vec![Var(1)]);
    let data = vec![Source::External(index), Delay(&delayed, vec![])];
    let log = cases.record("Oversized", &library, trial(&bad, data, &[1], &ts));
    assert!(log.observations()[0].exchange);
    assert_eq!(log.terminal(), ".error");
}

pub(super) fn continuations(cases: &mut Cases) {
    // Return k from the arm, with the ordinary left-pair cell alive.
    let capture = program(vec![
        unit(),
        Request(A, 0),
        Var(0),
        Pair(1, 2),
        Var(1),
        Handler(A, 3, 2, 4),
    ]);
    let args = |i| vec![Source::Word(int(i)), Capture(&capture, vec![0], 24)];
    let twice = program(vec![
        Var(0),
        Lit(int(3)),
        Lit(int(4)),
        App(0, 1),
        App(0, 2),
        Pair(3, 4),
    ]);
    for (name, n) in [("Multi", 55), ("MultiOther", 57)] {
        let log = cases.record(name, &[], trial(&twice, args(n), &[0], &[STEP, STOP]));
        assert_eq!(log.providers[0].0, ".done (.resume)");
        assert_eq!(
            log.terminal(),
            format!(
                ".done (.pair (.pair (.leaf (.int (3))) (.leaf (.int ({n})))) (.pair (.leaf (.int (4))) (.leaf (.int ({n})))))"
            )
        );
    }
    cases.distinguish("Multi", "MultiOther");

    let apply = program(vec![unit(), Request(A, 0), Lit(int(9)), App(1, 2)]);
    let ts = [(12, Some(Input::Answer(0))), STOP];
    let log = cases.record("AnswerK", &[], trial(&apply, args(77), &[], &ts));
    assert_eq!(
        log.terminal(),
        ".done (.pair (.leaf (.int (9))) (.leaf (.int (77))))"
    );

    // Closure -> k -> saved argument. Restoring the captured k must
    // not reinstate the delimiter which performed the capture.
    let compose = program(vec![Var(0), Var(1), App(1, 0), Lam(2)]);
    let mut data = args(32);
    data.push(Capture(&compose, vec![0], 9));
    let log = cases.record("Nested", &[], trial(&apply, data, &[], &ts));
    assert_eq!(
        log.terminal(),
        ".done (.pair (.leaf (.int (9))) (.leaf (.int (32))))"
    );

    // A previously captured continuation can be carried in an
    // aggregate. Its observation alone would lose the saved argument.
    let record = program(vec![Var(0), EmptyRecord, Record(7, 0, 1)]);
    let field = program(vec![Var(0), Field(7, 0), Lit(int(6)), App(1, 2)]);
    let mut data = args(48);
    data.push(Capture(&record, vec![0], 12));
    let log = cases.record("Record", &[], trial(&field, data, &[0], &[STOP]));
    assert_eq!(
        log.terminal(),
        ".done (.pair (.leaf (.int (6))) (.leaf (.int (48))))"
    );

    // Capture includes an inner permission wall. The second request B
    // is still protected after the interrupted computation is restored.
    let wall = super::Boundary::Protect(1, Permission::Only(vec![A.0]));
    let saved = program(vec![
        unit(),
        Request(A, 0),
        Request(B, 0),
        Pair(1, 2),
        Boundary(wall, 3),
        Var(0),
        Pair(4, 5),
        Var(1),
        Handler(A, 6, 5, 7),
    ]);
    let data = vec![Source::Word(int(10)), Capture(&saved, vec![0], 20)];
    let ts = [(45, Some(Input::Answer(1))), STEP, STOP];
    let once = program(vec![Var(0), Lit(int(8)), App(0, 1)]);
    let log = cases.record("Window", &[], trial(&once, data, &[0], &ts));
    assert_eq!(
        log.observations()[0].output,
        ".request (7, 11) [0,1,0,0,0] (.leaf (.unit))"
    );
    assert_eq!(
        log.terminal(),
        ".done (.pair (.pair (.leaf (.int (8))) (.leaf (.int (10)))) (.leaf (.int (10))))"
    );
    // B captures a three-cell window, strips the first wall and
    // resumes. The next call pops one cell before A captures it again.
    // Only the middle cell is still live. It closes over slot 11.
    let inner = program(vec![
        unit(),
        Request(B, 0),
        Request(A, 0),
        Pair(1, 2),
        Var(0),
        Pair(3, 4),
        Var(1),
        Lit(int(5)),
        App(6, 7),
        Handler(B, 5, 4, 8),
        Handler(A, 9, 4, 6),
    ]);
    let data = vec![Source::Word(int(11)), Capture(&inner, vec![0], 40)];
    let log = cases.record("TrimBoth", &[], trial(&once, data, &[0], &[STOP]));
    assert_eq!(
        log.terminal(),
        ".done (.pair (.pair (.leaf (.int (5))) (.leaf (.int (8)))) (.leaf (.int (11))))"
    );
}

pub(super) fn rejections(cases: &mut Cases) {
    let p = program(vec![Var(0), Lam(0)]);
    let data = || vec![Capture(&p, vec![], 12)];
    for (name, act) in [
        ("StepAnswer", Input::Answer(0)),
        ("StepResult", Input::Result(0)),
        ("StepPayload", Input::Payload(0)),
        ("StepResume", Input::Resume(0)),
    ] {
        let log = cases.record(name, &[], trial(&p, data(), &[], &[(0, Some(act)), STOP]));
        assert_eq!(log.observations().len(), 1);
        assert_eq!(log.terminal(), ".step");
    }

    let var = program(vec![Var(0)]);
    let signal = program(vec![Lit(Word::Scalar(Value::Text("stop".into())))]);
    let trap_data = vec![Source::Abort, Delay(&signal, vec![])];
    let ts = [(12, Some(Input::Result(0))), (12, Some(Input::Result(0)))];
    assert!(
        cases
            .record("Trap", &[], trial(&var, trap_data, &[1], &ts))
            .terminal()
            .starts_with(".abort (")
    );

    // Creating a job is allowed. Using it as a strict answer isn't.
    let future = vec![Delay(&p, vec![])];
    let ask = program(vec![unit(), Request(A, 0)]);
    let log = cases.record(
        "WrongKind",
        &[],
        trial(&ask, future, &[], &[(9, Some(Input::Answer(0)))]),
    );
    assert!(log.body.is_none());
    for (name, src) in [
        ("Short", Capture(&p, vec![], 0)),
        ("Asked", Capture(&ask, vec![], 10)),
        ("NoPayload", Source::Payload(&p, vec![], 10)),
        ("BadSlot", Delay(&p, vec![0])),
    ] {
        let log = cases.record(name, &[], trial(&var, vec![src], &[0], &[STOP]));
        assert!(log.body.is_none());
    }
    // The invalid slot is in an unreachable turn. The schedule is
    // rejected before submitting even its first input.
    let ts = [STOP, (0, Some(Input::Resume(1)))];
    assert!(
        cases
            .record("BadAction", &[], trial(&p, data(), &[], &ts))
            .body
            .is_none()
    );
    // Empty schedules have no observations, unlike rejected setup.
    let log = cases.record("Empty", &[], trial(&p, data(), &[], &[]));
    assert!(log.observations().is_empty());
}

pub(super) fn routing(cases: &mut Cases) {
    use super::Boundary::{Protect, Release};
    use Permission::{Glob, Hidden, Only};

    // Capture at B with two boundaries and a skipped A handler on the
    // saved path. Only when this k runs does A encounter those boundaries.
    let once = program(vec![Var(0), Lit(int(5)), App(0, 1)]);
    let denied = || Only(vec![B.0, A.1]); // A's operation id is not its parent.
    for (name, i, j, grant, expected) in [
        ("Debt", 0, 1, denied(), Some("-1,1,0,0,0")),
        ("DebtOther", 1, 0, denied(), Some("1,-1,0,0,0")),
        ("Cancel", 0, 0, denied(), None),
        ("PermitParent", 0, 1, Only(vec![B.0, A.0]), None),
        ("PermitAll", 0, 1, Glob, None),
    ] {
        let p = program(vec![
            Lit(int(6)),
            Request(B, 0),
            Request(A, 0),
            Pair(1, 2),
            Boundary(Release(i, grant.clone()), 3),
            Boundary(Protect(j, grant), 4),
            Var(0),
            Lit(int(77)),
            Handler(A, 5, 6, 7),
            Var(1),
            Handler(B, 8, 6, 9),
        ]);
        let data = vec![Capture(&p, vec![], 50)];
        let log = cases.record(name, &[], trial(&once, data, &[0], &[STEP, STOP]));
        assert_eq!(log.providers[0].0, ".done (.resume)");
        if let Some(row) = expected {
            assert_eq!(
                log.terminal(),
                format!(".request (2, 3) [{row}] (.leaf (.int (6)))")
            );
        } else {
            log.expect_int(77);
        }
    }
    cases.distinguish("Debt", "DebtOther");

    // A raw release can be negative even before any capture. A matching
    // handler may not catch it just because the sum of coordinates is 0.
    let debt = program(vec![
        unit(),
        Request(A, 0),
        Boundary(Release(0, Hidden), 1),
        Boundary(Protect(1, Hidden), 2),
        Var(0),
        Handler(A, 3, 4, 4),
    ]);
    let log = cases.record("HiddenDebt", &[], trial(&debt, vec![], &[], &[STOP]));
    assert_eq!(
        log.terminal(),
        ".request (2, 3) [-1,1,0,0,0] (.leaf (.unit))"
    );

    // The same parent grants both operations, but only a full key
    // comparison selects the correct wall. Both shots retain A's wall
    // and drop the matching sibling's wall.
    let sibling = (A.0, 99);
    let twice = program(vec![
        Var(0),
        Lit(int(1)),
        Lit(int(2)),
        App(0, 1),
        App(0, 2),
        Pair(3, 4),
    ]);
    for (name, key) in [("SkipAndRepeat", A), ("EscapeAgain", sibling)] {
        let p = program(vec![
            Lit(int(7)),
            Request(sibling, 0),
            Request(key, 0),
            Pair(1, 2),
            Var(0),
            Handler(A, 3, 4, 4),
            Boundary(Protect(1, Only(vec![A.0])), 5),
            Var(1),
            Handler(sibling, 6, 4, 7),
        ]);
        let data = vec![Capture(&p, vec![], 50)];
        let log = cases.record(name, &[], trial(&twice, data, &[0], &[STOP]));
        assert_eq!(log.providers[0].0, ".done (.resume)");
        if key == A {
            assert_eq!(
                log.terminal(),
                ".done (.pair (.leaf (.int (7))) (.leaf (.int (7))))"
            );
        } else {
            assert_eq!(
                log.terminal(),
                ".request (2, 99) [0,0,0,0,0] (.leaf (.int (7)))"
            );
        }
    }
}
