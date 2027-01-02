use super::super::super::{Value, primitive};
use super::*;

fn code() -> Code {
    Code {
        first: 1,
        body_end: 3,
        limit: 4,
        extent: 4,
        collect: None,
        snapshot: true,
        initial: Box::new([]),
        after: 0,
        clauses: vec![],
        value: None,
        out: None,
    }
}

fn slot(n: i32) -> Slot {
    Slot::scalar(Value::Num(n.into()))
}

fn check(cells: &[Slot], expected: &[i32]) {
    assert_eq!(cells.len(), expected.len());
    for (s, &n) in cells.iter().zip(expected) {
        assert_eq!(s.atom().unwrap().value, Value::Num(n.into()));
    }
}

// Compare all four-event traces with an eager private copy, including
// empty shots, edits on both sides of the window and a competing loan.
#[test]
fn writes_and_repeated_shots_match_eager_restoration() {
    for mut trace in 0..6usize.pow(4) {
        let mut cells = [0, 1, 2, 3].map(slot);
        let mut expected = [0, 1, 2, 3];
        let mut choices = Choices::default();
        let k = Locals::capture(&code(), &cells, &mut choices).unwrap();
        let Locals::Live(saved) = &k else { panic!() };
        let mut copied = false;
        for value in 4..8 {
            let event = trace % 6;
            trace /= 6;
            match event {
                4 => {
                    k.restore(&mut cells, &mut choices);
                    expected[1..3].copy_from_slice(&[1, 2]);
                }
                5 => {
                    let _second = Locals::capture(&code(), &cells, &mut choices).unwrap();
                    copied = true;
                }
                i => {
                    *choices.destination(&mut cells, i).unwrap() = slot(value);
                    expected[i] = value;
                }
            }
            check(&cells, &expected);
            assert_eq!(saved.get().is_some(), copied);
        }
    }
}

#[test]
fn enclosing_shot_returns_without_copying_an_untouched_inner_range() {
    let mut cells = [0, 1, 2, 3].map(slot);
    let mut choices = Choices::default();
    let inner = Locals::capture(&code(), &cells, &mut choices).unwrap();
    *choices.destination(&mut cells, 1).unwrap() = slot(7);
    let outer = Locals::capture(&Code { first: 0, ..code() }, &cells, &mut choices).unwrap();
    *choices.destination(&mut cells, 0).unwrap() = slot(8);
    outer.restore(&mut cells, &mut choices);
    check(&cells, &[0, 7, 2, 3]);
    drop(outer);
    *choices.destination(&mut cells, 0).unwrap() = slot(9);
    inner.restore(&mut cells, &mut choices);
    check(&cells, &[9, 1, 2, 3]);
    let Locals::Live(saved) = inner else { panic!() };
    assert!(saved.get().is_none());
}

#[test]
fn nested_loans_match_eager_copies_across_writes_and_either_resumption_order() {
    for mut trace in 0..6usize.pow(4) {
        let mut cells = [0, 1, 2, 3].map(slot);
        let mut choices = Choices::default();
        let inner = Locals::capture(&code(), &cells, &mut choices).unwrap();
        *choices.destination(&mut cells, 1).unwrap() = slot(7);
        let outer = Locals::capture(&Code { first: 0, ..code() }, &cells, &mut choices).unwrap();
        let mut expected = [0, 7, 2, 3];
        for n in 10..14 {
            let event = trace % 6;
            trace /= 6;
            match event {
                5 => {
                    outer.restore(&mut cells, &mut choices);
                    expected[..3].copy_from_slice(&[0, 7, 2]);
                }
                4 => {
                    inner.restore(&mut cells, &mut choices);
                    expected[1..3].copy_from_slice(&[1, 2]);
                }
                3 => {
                    choices.before_writes(&cells, 2..4);
                    cells[2..].fill_with(|| slot(n));
                    expected[2..].fill(n);
                }
                i => {
                    *choices.destination(&mut cells, i).unwrap() = slot(n);
                    expected[i] = n;
                }
            }
            check(&cells, &expected);
        }
    }
}

#[test]
fn choice_undo_preserves_the_value_at_capture() {
    let mut cells = [0, 1, 2, 3].map(slot);
    let mut choices = Choices::default();
    choices.offer(0..2, 1, 3, true, 4, Alternative::default());
    *choices.destination(&mut cells, 1).unwrap() = slot(9);
    let k = Locals::capture(&code(), &cells, &mut choices).unwrap();
    choices.resolve(2, true, &mut cells);
    check(&cells, &[0, 1, 2, 3]);
    k.restore(&mut cells, &mut choices);
    check(&cells, &[0, 9, 2, 3]);
}

#[test]
fn older_shot_restoring_across_the_current_loan_keeps_both_versions() {
    let mut cells = [0, 1, 2, 3].map(slot);
    let mut choices = Choices::default();
    let old = Locals::capture(&code(), &cells, &mut choices).unwrap();
    *choices.destination(&mut cells, 1).unwrap() = slot(7);
    let new = Locals::capture(&code(), &cells, &mut choices).unwrap();
    old.restore(&mut cells, &mut choices);
    check(&cells, &[0, 1, 2, 3]);
    new.restore(&mut cells, &mut choices);
    check(&cells, &[0, 7, 2, 3]);
}

#[test]
fn a_primitive_overlapping_only_at_its_second_output_preserves_the_range() {
    let mut cells = [
        Slot::scalar(Value::Text("42".into())),
        slot(1),
        slot(2),
        slot(3),
    ];
    let mut choices = Choices::default();
    let k = Locals::capture(&Code { first: 2, ..code() }, &cells, &mut choices).unwrap();
    let call = primitive::Call {
        op: primitive::Op::Decimal,
        args: [0; 3],
        result: 1,
    };
    assert!(matches!(
        call.execute(
            &mut cells,
            &mut choices,
            None,
            &mut primitive::TextState::default()
        ),
        Some(Ok(()))
    ));
    check(&cells[2..], &[42, 3]);
    k.restore(&mut cells, &mut choices);
    check(&cells[2..], &[2, 3]);
}

#[test]
fn cached_multi_output_still_snapshots_the_live_range() {
    // Force the arbitrary-precision path while retaining the same value.
    let memo = decimal_snapshots("000000000000000000042");
    assert_eq!(memo.hits, 1);
}

#[test]
fn short_decimal_bypasses_the_cache_but_still_snapshots_the_live_range() {
    let memo = decimal_snapshots("42");
    assert_eq!(memo.hits, 0);
}

fn decimal_snapshots(text: &str) -> primitive::Memo {
    let mut cells = [
        Slot::scalar(Value::Text(text.into())),
        slot(1),
        slot(2),
        slot(3),
    ];
    let mut choices = Choices::default();
    let call = primitive::Call {
        op: primitive::Op::Decimal,
        args: [0; 3],
        result: 1,
    };
    let mut memo = primitive::Memo::default();
    for original in [7, 11] {
        cells[2] = slot(original);
        let k = Locals::capture(&Code { first: 2, ..code() }, &cells, &mut choices).unwrap();
        assert!(matches!(
            call.execute(
                &mut cells,
                &mut choices,
                Some(&mut memo),
                &mut primitive::TextState::default()
            ),
            Some(Ok(()))
        ));
        check(&cells[2..], &[42, 3]);
        k.restore(&mut cells, &mut choices);
        check(&cells[2..], &[original, 3]);
    }
    memo
}

#[test]
fn unmodified_shot_still_records_the_branch_undo() {
    let mut cells = [0, 1, 2, 3].map(slot);
    let mut choices = Choices::default();
    let k = Locals::capture(&code(), &cells, &mut choices).unwrap();
    choices.offer(0..2, 1, 3, true, 4, Alternative::default());
    k.restore(&mut cells, &mut choices);
    let Locals::Live(saved) = k else { panic!() };
    assert!(saved.get().is_some());
    *choices.destination(&mut cells, 2).unwrap() = slot(8);
    choices.resolve(2, true, &mut cells);
    check(&cells, &[0, 1, 2, 3]);
}

#[test]
fn late_callbacks_keep_both_ranges_and_share_the_arm() {
    let mut cells = [0, 1, 2, 3, 4].map(slot);
    let mut choices = Choices::default();
    let k = Locals::capture(
        &Code {
            extent: 5,
            ..code()
        },
        &cells,
        &mut choices,
    )
    .unwrap();
    choices.before_writes(&cells, 0..5);
    cells.fill_with(|| slot(7));
    k.restore(&mut cells, &mut choices);
    check(&cells, &[7, 1, 2, 7, 4]);
}

#[test]
fn server_siblings_freeze_before_either_event_mutates_the_file() {
    let mut cells = [0, 1, 2, 3].map(slot);
    let mut choices = Choices::default();
    let k = Locals::capture(&code(), &cells, &mut choices).unwrap();
    let mut other = cells.clone();
    let mut sibling = choices.fork(&cells);
    *choices.destination(&mut cells, 1).unwrap() = slot(7);
    *sibling.destination(&mut other, 2).unwrap() = slot(8);
    k.restore(&mut cells, &mut choices);
    k.restore(&mut other, &mut sibling);
    check(&cells, &[0, 1, 2, 3]);
    check(&other, &[0, 1, 2, 3]);
}

#[test]
fn repeated_edits_save_one_original_and_reset_on_each_shot() {
    let mut cells = [0, 1, 2, 3].map(slot);
    let mut choices = Choices::default();
    let k = Locals::capture(&code(), &cells, &mut choices).unwrap();
    for _ in 0..3 {
        for n in 5..12 {
            *choices.destination(&mut cells, 1).unwrap() = slot(n);
        }
        assert_eq!(choices.watch.undo.len(), 1);
        k.restore(&mut cells, &mut choices);
        check(&cells, &[0, 1, 2, 3]);
        assert!(choices.watch.undo.is_empty());
    }
}

#[test]
fn register_transfers_use_the_live_source_and_keep_both_old_values_for_each_shot() {
    // Every sequence of three transfers inside, outside or across the
    // capture window. Include self-copies and overlapping chains.
    for mut moves in 0..16usize.pow(3) {
        let mut cells = [0, -1, 2, 3].map(slot);
        let mut expected = [0, -1, 2, 3];
        let mut choices = Choices::default();
        let k = Locals::capture(&code(), &cells, &mut choices).unwrap();
        let mut written = [false; 4];
        for _ in 0..3 {
            let (src, dst) = (moves % 4, moves / 4 % 4);
            moves /= 16;
            choices.transfer(&mut cells, src, dst).unwrap();
            expected[dst] = expected[src];
            written[dst] = true;
            check(&cells, &expected);
            assert_eq!(
                choices.watch.undo.len(),
                written[1] as usize + written[2] as usize
            );
        }
        for _ in 0..2 {
            k.restore(&mut cells, &mut choices);
            expected[1..3].copy_from_slice(&[-1, 2]);
            check(&cells, &expected);
            choices.transfer(&mut cells, 3, 1).unwrap();
        }
    }
}

#[test]
fn transfers_log_the_first_write_for_choice_and_frozen_continuation() {
    let mut cells = [0, 1, 2, 3].map(slot);
    let mut choices = Choices::default();
    choices.offer(0..2, 1, 3, true, 4, Alternative::default());
    choices.transfer(&mut cells, 3, 1).unwrap();
    let saved = Locals::capture(&code(), &cells, &mut choices).unwrap();
    choices.watch.freeze(&cells);
    choices.transfer(&mut cells, 1, 2).unwrap();
    choices.transfer(&mut cells, 0, 1).unwrap();
    check(&cells, &[0, 0, 3, 3]);
    choices.resolve(2, true, &mut cells);
    check(&cells, &[0, 1, 2, 3]);
    for _ in 0..2 {
        saved.restore(&mut cells, &mut choices);
        check(&cells, &[0, 3, 2, 3]);
        choices.transfer(&mut cells, 0, 2).unwrap();
    }
}

// Large enough to keep sparse versions even after several distinct writes.
fn window(first: usize) -> Code {
    Code {
        first,
        body_end: first + 12,
        limit: 32,
        extent: 32,
        ..code()
    }
}

fn deferred(k: &Locals) -> bool {
    matches!(k, Locals::Live(saved) if saved.get().is_none())
}

#[test]
fn disjoint_capture_can_end_without_copying_either_window() {
    for (a, b) in [(0, 20), (20, 0)] {
        let mut cells = [0; 32].map(slot);
        let mut choices = Choices::default();
        let first = Locals::capture(&window(a), &cells, &mut choices).unwrap();
        *choices.destination(&mut cells, a).unwrap() = slot(1);
        let second = Locals::capture(&window(b), &cells, &mut choices).unwrap();
        *choices.destination(&mut cells, b).unwrap() = slot(2);
        choices.before_writes(&cells, 12..20);
        cells[12..20].fill_with(|| slot(3));
        second.restore(&mut cells, &mut choices);
        assert!(deferred(&first) && deferred(&second));
        drop(second);
        first.restore(&mut cells, &mut choices);
        assert!(deferred(&first));
        check(&cells[..12], &[0; 12]);
        check(&cells[12..20], &[3; 8]);
        check(&cells[20..], &[0; 12]);
    }
}

#[test]
fn writes_inside_either_or_both_windows_preserve_each_original() {
    for (a, b) in [(0, 20), (20, 0), (3, 7), (7, 3), (2, 2)] {
        for start in 0..32 {
            for len in [1, 5, 12, 32] {
                let mut cells = [0; 32].map(slot);
                let mut choices = Choices::default();
                let first = Locals::capture(&window(a), &cells, &mut choices).unwrap();
                let mut live = [0; 32];
                *choices.destination(&mut cells, a + 6).unwrap() = slot(1);
                live[a + 6] = 1;
                let second = Locals::capture(&window(b), &cells, &mut choices).unwrap();
                let at_second = live;
                let range = start..32.min(start + len);
                if len == 1 {
                    *choices.destination(&mut cells, start).unwrap() = slot(2);
                } else {
                    choices.before_writes(&cells, range.clone());
                    cells[range.clone()].fill_with(|| slot(2));
                }
                live[range].fill(2);
                for (k, at, expected) in [
                    (&second, b, at_second),
                    (&first, a, [0; 32]),
                    (&second, b, at_second),
                ] {
                    k.restore(&mut cells, &mut choices);
                    live[at..at + 12].copy_from_slice(&expected[at..at + 12]);
                    check(&cells, &live);
                }
            }
        }
    }
}

#[test]
fn dropping_any_subset_of_shots_keeps_the_oldest_write_for_each_register() {
    for keep in 1..16 {
        for fork in [false, true] {
            let mut cells = [0; 32].map(slot);
            let mut choices = Choices::default();
            let mut shots = Vec::new();
            let mut live = [0; 32];
            for i in 1..=4 {
                let k = Locals::capture(&window(0), &cells, &mut choices).unwrap();
                shots.push((k, live));
                for j in [0, i] {
                    *choices.destination(&mut cells, j).unwrap() = slot(i as i32);
                    live[j] = i as i32;
                }
            }
            assert!(shots.iter().all(|(k, _)| deferred(k)));
            let retained: Vec<_> = shots
                .into_iter()
                .enumerate()
                .filter(|(i, _)| keep & (1 << i) != 0)
                .map(|(_, shot)| shot)
                .collect();
            if fork {
                choices = choices.fork(&cells);
            }
            for (k, expected) in retained.iter().rev().chain(&retained) {
                k.restore(&mut cells, &mut choices);
                check(&cells, expected);
                *choices.destination(&mut cells, 0).unwrap() = slot(99);
            }
        }
    }
}

#[test]
fn history_limit_and_choice_undo_keep_repeated_shots_independent() {
    let mut cells = [0; 32].map(slot);
    let mut choices = Choices::default();
    let mut shots = Vec::new();
    for i in 0..(2 * Watch::MAX_VERSIONS + 3) {
        *choices.destination(&mut cells, 0).unwrap() = slot(i as i32);
        shots.push(Locals::capture(&window(0), &cells, &mut choices).unwrap());
        assert!(choices.watch.earlier.len() < Watch::MAX_VERSIONS);
    }
    choices.offer(0..2, 0, 12, true, 4, Alternative::default());
    *choices.destination(&mut cells, 1).unwrap() = slot(9);
    shots.last().unwrap().restore(&mut cells, &mut choices);
    choices.resolve(2, true, &mut cells);
    check(&cells[..2], &[(shots.len() - 1) as i32, 0]);
    for (i, k) in shots.iter().enumerate() {
        k.restore(&mut cells, &mut choices);
        check(&cells[..2], &[i as i32, 0]);
    }
}

// Both windows have several versions when a bulk write touches only
// the older one. A fork must then preserve the newer window as well.
#[test]
fn parked_history_and_active_history_survive_separate_conflicts() {
    let mut cells = [0; 32].map(slot);
    let mut choices = Choices::default();
    let mut shots = Vec::new();
    for at in [0, 20] {
        for value in 0..3 {
            *choices.destination(&mut cells, at).unwrap() = slot(value);
            let shot = Locals::capture(&window(at), &cells, &mut choices).unwrap();
            shots.push((at, value, shot));
        }
    }
    assert!(shots.iter().all(|(_, _, k)| deferred(k)));
    choices.before_writes(&cells, 0..15);
    cells[..15].fill_with(|| slot(55));
    let mut sibling = choices.fork(&cells);
    let mut other = cells.clone();
    for (at, value, k) in &shots {
        k.restore(&mut cells, &mut choices);
        check(&cells[*at..*at + 2], &[*value, 0]);
    }
    for (at, value, k) in shots.iter().rev() {
        k.restore(&mut other, &mut sibling);
        check(&other[*at..*at + 2], &[*value, 0]);
    }
    check(&cells[12..15], &[55; 3]);
    check(&other[12..15], &[55; 3]);
}

#[test]
fn repeated_writes_forget_marks_at_restore_and_at_each_new_capture() {
    let frame = Code {
        first: 3,
        body_end: 135,
        limit: 136,
        extent: 136,
        ..code()
    };
    let mut cells = vec![slot(0); 136];
    let mut choices = Choices::default();
    let old = Locals::capture(&frame, &cells, &mut choices).unwrap();
    let write = |cells: &mut [Slot], choices: &mut Choices, n| {
        for i in [3, 66, 67, 131, 134, 3, 66, 67, 131, 134] {
            *choices.destination(cells, i).unwrap() = slot(n);
        }
        assert!(!choices.watch.written.is_empty());
        assert_eq!(choices.watch.undo.len(), 5);
    };
    write(&mut cells, &mut choices, 1);
    old.restore(&mut cells, &mut choices);
    check(&cells, &[0; 136]);
    write(&mut cells, &mut choices, 2);
    let second = Locals::capture(&frame, &cells, &mut choices).unwrap();
    write(&mut cells, &mut choices, 3);
    let third = Locals::capture(&frame, &cells, &mut choices).unwrap();
    write(&mut cells, &mut choices, 4);
    drop(third);
    choices.before_writes(&cells, 3..68);
    cells[3..68].fill(slot(5));
    second.restore(&mut cells, &mut choices);
    let mut expected = [0; 136];
    for i in [3, 66, 67, 131, 134] {
        expected[i] = 2;
    }
    check(&cells, &expected);
    old.restore(&mut cells, &mut choices);
    check(&cells, &[0; 136]);
    second.restore(&mut cells, &mut choices);
    check(&cells, &expected);
}

#[test]
fn sparse_or_single_writes_keep_only_the_first_write_log() {
    let frame = Code {
        first: 0,
        body_end: 512,
        limit: 512,
        extent: 512,
        ..code()
    };
    let mut cells = vec![slot(0); 512];
    let mut choices = Choices::default();
    let k = Locals::capture(&frame, &cells, &mut choices).unwrap();
    for _ in 0..5 {
        *choices.destination(&mut cells, 510).unwrap() = slot(1);
    }
    assert!(choices.watch.written.is_empty());
    k.restore(&mut cells, &mut choices);
    choices.before_writes(&cells, 1..90);
    cells[1..90].fill(slot(3));
    assert!(choices.watch.written.is_empty());
    k.restore(&mut cells, &mut choices);
    check(&cells, &[0; 512]);
}

#[test]
fn a_short_selection_preserves_the_rest_of_a_parked_capture() {
    use crate::recursive::branch::{Binding, Expr, Function, Program, Step};

    let n = |i: i32| Expr::Literal(Value::Num(i.into()));
    let program = Program::module(
        vec![Function {
            bindings: (1..=4).map(n).collect(),
            body: n(0),
        }],
        &(0..4).map(Binding::Value).collect::<Vec<_>>(),
    )
    .unwrap();
    let mut steps = (0..4).map(Step::Eval).collect::<Vec<_>>();
    program.group_selections(&mut steps, |_| true);
    let Step::Select(batch) = &steps[0] else {
        panic!()
    };
    let mut cells = [7; 32].map(slot);
    let mut choices = Choices::default();
    let first = Locals::capture(&window(0), &cells, &mut choices).unwrap();
    let second = Locals::capture(&window(20), &cells, &mut choices).unwrap();
    assert!(deferred(&first) && deferred(&second));
    assert_eq!(
        batch.execute(program.image(), &mut cells, &mut choices),
        Some(4)
    );
    check(&cells[..4], &[1, 2, 3, 4]);
    *choices.destination(&mut cells, 10).unwrap() = slot(8);
    first.restore(&mut cells, &mut choices);
    check(&cells, &[7; 32]);
    second.restore(&mut cells, &mut choices);
    check(&cells, &[7; 32]);
}
