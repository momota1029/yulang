use super::super::super::Value;
use super::*;

fn slot(i: i32) -> Slot {
    Slot::scalar(Value::Num(i.into()))
}

fn check(cells: &[Slot], expected: &[i32]) {
    assert_eq!(cells.len(), expected.len());
    for (cell, &i) in cells.iter().zip(expected) {
        assert_eq!(cell.atom().unwrap().value, Value::Num(i.into()));
    }
}

#[test]
fn clearing_the_callee_preserves_caller_arguments_and_pending_choices() {
    let mut cells = [0, 1, 2, 3].map(slot);
    let mut choices = Choices::default();
    choices.offer(0..2, 1, 3, true, 4, Alternative::default());
    let frame = Body::enter(1..3, &mut cells, &mut choices).unwrap();
    check(&frame.main.data, &[1, 2]);
    assert!(
        cells[1..3]
            .iter()
            .all(|s| s.atom().unwrap().value == Value::Bit(false))
    );
    check(&cells[..1], &[0]);
    check(&cells[3..], &[3]);
    choices.resolve(2, true, &mut cells);
    check(&cells, &[0, 1, 2, 3]);
}

#[test]
fn each_return_preserves_the_other_shots_and_logs_the_displaced_values() {
    let mut cells = [0, 1, 2, 3].map(slot);
    let mut choices = Choices::default();
    let frame = Body::enter(1..3, &mut cells, &mut choices).unwrap();
    for (i, saved) in [frame.main.clone(), frame.main].into_iter().enumerate() {
        let n = 4 + i as i32;
        cells = [8, n, n + 1, 9].map(slot);
        choices.offer(0..2, 1, 3, true, 4, Alternative::default());
        saved.restore_owned(&mut cells, &mut choices);
        check(&cells, &[8, 1, 2, 9]);
        choices.resolve(2, true, &mut cells);
        check(&cells, &[8, n, n + 1, 9]);
    }
}
