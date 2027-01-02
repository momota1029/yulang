use super::*;
use crate::recursive::branch::{Binding, Expr, Function};

fn program(a: bool, b: bool) -> Program {
    let n = |i: i32| Expr::Literal(Value::Num(i.into()));
    let mut bindings = vec![
        Expr::Literal(Value::Bit(a)),
        Expr::Literal(Value::Bit(b)),
        n(21),
        n(22),
    ];
    for i in 0..4 {
        // The first arm forwards through the preceding output. The
        // other arms have distinct cells and per-field literal offsets.
        let first = if i == 0 {
            Expr::Read(3)
        } else {
            Expr::Read(4 + i)
        };
        let second = if i == 1 {
            Expr::Read(4)
        } else {
            n(30 + i as i32)
        };
        bindings.push(Expr::Select(
            vec![(Expr::Read(1), first), (Expr::Read(2), second)],
            Box::new(n(-10 - i as i32)),
        ));
    }
    bindings.extend((5..=8).map(Expr::Read));
    let slots = (0..bindings.len()).map(Binding::Value).collect::<Vec<_>>();
    Program::module(
        vec![Function {
            bindings,
            body: n(0),
        }],
        &slots,
    )
    .unwrap()
}

fn private(i: usize) -> bool {
    (4..8).contains(&i)
}

#[test]
fn ordered_guards_match_the_original_at_every_entry() {
    for (a, b, expected) in [
        (true, true, [21; 4]),
        (true, false, [21; 4]),
        (false, true, [30, 22, 32, 33]),
        (false, false, [-10, -11, -12, -13]),
    ] {
        super::super::tests::each_storage(program(a, b), |code| {
            for offset in 0..4 {
                let mut original = (0..12).map(Step::Eval).collect::<Vec<_>>();
                original.insert(4, Step::Jump(5 + offset));
                let mut grouped = original.clone();
                code.group_selections(&mut grouped, private);
                assert!(
                    matches!(&grouped[5], Step::Select(batch) if matches!(batch.as_ref(),Selection::Rows(_)))
                );
                assert!(code.replay_assignments(&grouped, private).is_some());
                let run = |steps: &[Step]| {
                    let mut out = Vec::new();
                    let end = code.run_script(
                        steps,
                        4,
                        None,
                        None,
                        |_, _| None,
                        |i, x| {
                            if i? >= 8 {
                                out.push(x.clone());
                            }
                            Some(())
                        },
                    );
                    (end, out)
                };
                let got = run(&grouped);
                assert_eq!(got, run(&original));
                if offset == 0 {
                    assert_eq!(got.1, expected.map(|x| Value::Num(x.into())));
                }
            }
        });
    }
}

#[test]
fn only_the_live_row_reads_its_operands_and_writes_can_be_undone() {
    use super::super::super::LiveTag;
    let code = program(true, false);
    let mut steps = (0..12).map(Step::Eval).collect::<Vec<_>>();
    code.group_selections(&mut steps, private);
    let Step::Select(run) = &steps[4] else {
        panic!()
    };
    let num = |i: i32| Slot::scalar(Value::Num(i.into()));
    let mut cells = (0..12).map(num).collect::<Vec<_>>();
    cells[0] = Slot::scalar(Value::Bit(true));
    cells[3].atom_mut().unwrap().tag = Some(LiveTag::Inline { owner: 0, tag: 1 });
    let mut choices = Choices::default();
    choices.offer(0..2, 4, 8, true, 2, Default::default());
    // The invalid second test and tagged second arm stay unread.
    assert_eq!(run.execute(code.image(), &mut cells, &mut choices), Some(4));
    let values = |cells: &[Slot]| {
        (4..8)
            .map(|i| cells[i].atom().unwrap().value.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(values(&cells), vec![Value::Num(2.into()); 4]);
    assert!(choices.resolve(2, true, &mut cells).is_none());
    assert_eq!(values(&cells), [4, 5, 6, 7].map(|x| Value::Num(x.into())));
    cells[0] = Slot::scalar(Value::Bit(false));
    cells[1] = Slot::scalar(Value::Bit(true));
    assert_eq!(run.execute(code.image(), &mut cells, &mut choices), None);
    assert_eq!(values(&cells), [30, 5, 6, 7].map(|x| Value::Num(x.into())));
}

#[test]
fn replay_checks_all_rows_and_private_boundaries() {
    let code = program(false, true);
    let mut steps = (0..12).map(Step::Eval).collect::<Vec<_>>();
    code.group_selections(&mut steps, private);
    assert!(
        code.replay_assignments(&steps, |i| private(i) && i != 6)
            .is_none()
    );
    let Step::Select(run) = &mut steps[4] else {
        panic!()
    };
    let Selection::Rows(rows) = run.as_mut() else {
        panic!()
    };
    rows.values[0] = Source::Cell(3);
    assert!(code.replay_assignments(&steps, private).is_none());
}
