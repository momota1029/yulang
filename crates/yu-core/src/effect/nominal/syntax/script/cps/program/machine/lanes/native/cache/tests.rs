use super::*;
use real::{Guarded, Op, Plan};

#[test]
fn short_maps_and_folds_accumulate_heat_across_fresh_vms() {
    let lib = Prelude::standard().unwrap();
    let program = |k: i64, n: i64| {
        let source = format!(
            r#"my apply k =
    my f i = if i<1003: k*i+1 else: i-k
    my xs = (0..<{n}).map: \i -> f i
    say: xs.fold 0: \s x -> s+k*x
apply ({k})"#
        );
        let p = lib.compile_cps_program_at(source.into(), None).unwrap();
        let expected = (0..n)
            .map(|i| k * if i < 1003 { k * i + 1 } else { i - k })
            .sum::<i64>();
        (p, format!("{expected}\n"))
    };
    let (p, expected) = program(2, 9001);
    for call in 1..=4 {
        let (out, report) = p.observe(65536).unwrap();
        assert_eq!(out, expected.as_bytes());
        assert!(report.grouped_steps > 2 * 8900);
        if call < 4 {
            assert_eq!(report.native_steps, 0);
        } else {
            assert!(report.native_steps > 2 * 8900);
        }
    }
    let (other, expected) = program(-7, 2003);
    let (out, report) = other.observe(65536).unwrap();
    assert_eq!(out, expected.as_bytes());
    assert!(report.native_steps > 2 * 1900);
    assert_eq!(other.run(65536).unwrap(), out);
}

fn shifted(k: i64) -> Kernel {
    let plan = Guarded {
        code: Plan {
            ops: Box::new([Op::Integer(1, k), Op::Binary(2, Arithmetic::Add, 0, 1)]),
            outputs: Box::new([2]),
            tuple: false,
        },
        inputs: Box::new([]),
    };
    Kernel::lower(&plan, &[Word::Unit; real::SLOTS], None, Kind::Int, None).unwrap()
}

fn grid(width: usize) -> Grid<'static> {
    Grid {
        rows: Axis::Range(0),
        cols: Axis::Range(0),
        columns: SmallVec::new(),
        height: 1,
        width,
    }
}

#[test]
fn changing_axis_storage_or_a_literal_needs_a_different_entry() {
    let kernel = shifted(5);
    let mut first = Cache::default();
    let original = first.get(&kernel, &grid(THRESHOLD)).unwrap();
    let mut second = Cache::default();
    let mut short = grid(3);
    let reused = second.get(&kernel, &short).unwrap();
    assert!(std::ptr::eq(original, reused));
    // An overflow at the very last store must leave the prefix private.
    let mut out = vec![99];
    short.cols = Axis::Range(i64::MAX - 6);
    assert!(
        reused
            .run(&short, &[0; real::SLOTS], scalar(0), &mut out)
            .is_none()
    );
    assert_eq!(out, [99]);
    short.cols = Axis::Range(-8);
    reused
        .run(&short, &[0; real::SLOTS], scalar(0), &mut out)
        .unwrap();
    assert_eq!(out, [99, -3, -2, -1]);
    assert!(second.get(&shifted(-5), &short).is_none());
    short.cols = Axis::Values(Cow::Borrowed(&[2, 8, -1]));
    assert!(second.get(&kernel, &short).is_none());
    short.cols = Axis::Range(0);
    short.rows = Axis::Values(Cow::Borrowed(&[1]));
    assert!(second.get(&kernel, &short).is_none());
    assert_eq!(second.0.len(), 4);
}

#[test]
fn local_admission_is_bounded_even_as_other_vms_evict_entries() {
    let mut local = Cache::default();
    let kernel = shifted(12);
    assert!(local.get(&kernel, &grid(THRESHOLD)).is_some());
    let pinned = local.0[0].clone();
    for k in 0..CAPACITY {
        let code = shifted(30 + k as i64);
        assert!(local.get(&code, &grid(100)).is_none());
        assert!(Cache::default().get(&code, &grid(100)).is_none());
    }
    assert_eq!(local.0.len(), CAPACITY);
    RECENT.with(|entries| {
        let entries = entries.borrow();
        assert_eq!(entries.len(), CAPACITY);
        assert!(entries.iter().all(|e| !Rc::ptr_eq(e, &pinned)));
    });
    assert!(local.get(&shifted(99), &grid(THRESHOLD)).is_none());
    assert!(local.get(&kernel, &grid(10)).is_some());
    assert!(Rc::ptr_eq(&local.0[0], &pinned));
}
