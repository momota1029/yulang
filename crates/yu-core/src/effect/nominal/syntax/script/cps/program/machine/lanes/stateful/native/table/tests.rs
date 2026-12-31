use super::*;

// A scalar carry, a read from the first row and two destinations. The
// last destination is also the loop index and may equal the first one.
fn change() -> Plan {
    Plan {
        inner: None,
        table: Some(rows::Table {
            place: Place::Cell(Src::Local(1)),
            layout: 0,
        }),
        inputs: vec![Input {
            place: Place::Cell(Src::Local(2)),
            kind: Kind::Int,
            slot: 2,
        }],
        vectors: SmallVec::new(),
        literals: vec![(3, 0), (4, 1)],
        code: vec![
            Op::Lookup(5, 0, 3),
            Op::Binary(9, Kind::Int, Arithmetic::Add, 2, 4),
            Op::Commit(0),
        ],
        exits: vec![Exit {
            writes: smallvec::smallvec![(2, 9)],
            indexed: None,
            rows: Box::new([(3, [9; MAX_ARRAYS]), (ITEM, [5, 6, 7, 8])]),
            calls: 0,
        }],
    }
}

fn window(first: i64, len: usize) -> Window {
    let mut w = Window {
        offset: 0,
        reaches_end: true,
        first,
        len,
        finite: true,
        slots: [0; BANK_WORDS],
    };
    w.slots[2] = 20;
    w.slots[4] = 1;
    w
}

fn check<const N: usize>() {
    let plan = change();
    let entry = site(&plan, N).unwrap();
    entry.completed.set(THRESHOLD);
    for first in [-1, 0, 1, 3, 4, 1 << 32] {
        let mut w = window(first, 256);
        let mut data = Vec::from(
            [[7, 11, 13, 19], [23; 4], [29; 4], [31; 4]]
                .map(|row| std::array::from_fn::<_, N, _>(|i| row[i])),
        );
        let mut expected = data.clone();
        let mut reference = window(first, 256);
        let n = portable::run::<false>(&plan, &mut reference, &mut expected, 0..256);
        let mut report = Report::default();
        assert_eq!(run(&plan, &mut w, &mut data, &mut report), n);
        assert_eq!(report.local_native_steps, n);
        assert_eq!(w.slots[2], 20 + n as i64);
        assert_eq!(data, expected);
        if first == 0 {
            assert_eq!(data[0], [24; N]);
            assert_eq!(data[1], std::array::from_fn(|i| [7, 11, 13, 19][i]));
        }
    }
}

#[test]
fn all_widths_check_the_last_destination_before_publishing_anything() {
    check::<1>();
    check::<2>();
    check::<3>();
    check::<4>();
}

#[test]
fn matching_uses_field_count_literals_and_store_order_even_with_equal_layout_numbers() {
    let mut plan = change();
    let entry = site(&plan, 2).unwrap();
    assert!(Rc::ptr_eq(&entry, &site(&plan.clone(), 2).unwrap()));
    assert!(!Rc::ptr_eq(&entry, &site(&plan, 3).unwrap()));
    plan.exits[0].rows.swap(0, 1);
    assert!(!Rc::ptr_eq(&entry, &site(&plan, 2).unwrap()));
    plan.exits[0].rows.swap(0, 1);
    for i in 2..=CAPACITY + 1 {
        plan.literals[1].1 = i as i64;
        assert!(!Rc::ptr_eq(&entry, &site(&plan, 2).unwrap()));
    }
    RECENT.with(|c| assert_eq!(c.borrow().len(), CAPACITY));
    assert!(!Rc::ptr_eq(&entry, &site(&change(), 2).unwrap()));
}

#[test]
fn hot_calls_rebind_inputs_and_leave_overflow_pending() {
    let lib = Prelude::standard().unwrap();
    let program = |k| {
        let source = format!(
            r#"struct pair {{lo: int, hi: int}}
my f k n =
    my initial = pair {{lo: k, hi: 4}}
    my $xs = [initial,initial]
    my $s = 0
    for i in 0..<n:
        my old = $xs[0]
        &s = $s+1
        &xs[1] = pair {{lo: old.lo, hi: $s}}
        &xs[0] = pair {{lo: old.lo+1, hi: i}}
    ($xs[0].lo, $xs[0].hi, $xs[1].lo, $xs[1].hi, $s, initial.lo, initial.hi)
say: f {k} 4096"#
        );
        lib.compile_cps_program_at(source.into(), None).unwrap()
    };
    let small = program(12_i64);
    let expected = small.observe(65536).unwrap().0;
    for i in 0..9 {
        let (actual, report) = small.evaluate_ssa(65536).unwrap();
        assert_eq!(actual, expected);
        assert_eq!(report.table_steps, 4096);
        assert_eq!(report.local_native_steps, if i < 8 { 0 } else { 4096 });
    }
    let overflow = program(i64::MAX - 6);
    let (actual, report) = overflow.evaluate_ssa(65536).unwrap();
    assert_eq!(actual, overflow.observe(65536).unwrap().0);
    assert_eq!(report.local_native_steps, 6);
    assert_eq!(report.table_steps, 6);
}
