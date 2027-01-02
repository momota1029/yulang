// Only in the observation binary. Each row accumulates one paired pass
// across all invocations with the same real models and field tables.
const N: usize = 4;
const REPEATS: u64 = 64;
const ROUNDS: usize = 6;
thread_local! {
    static CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static NS: std::cell::RefCell<[[u64; N]; ROUNDS]> =
        const { std::cell::RefCell::new([[0; N]; ROUNDS]) };
}

pub fn reset() {
    NS.with(|n| *n.borrow_mut() = [[0; N]; ROUNDS]);
    CALLS.with(|n| n.set(0));
}

pub fn dump(case: &str) {
    let calls = CALLS.with(|n| n.get());
    NS.with(|n| {
        for (r, row) in n.borrow().iter().enumerate() {
            eprint!("{case},{r},{calls},{REPEATS}");
            for cost in row { eprint!(",{cost}"); }
            eprintln!();
        }
    });
}

#[inline(never)]
pub(crate) fn compare<T>(obj: &T, variants: [fn(&T) -> Option<()>; N]) -> Option<()> {
    use std::{hint::black_box, time::Instant};
    let expected = variants[0](obj);
    let index = CALLS.with(|n| { let i = n.get(); n.set(i+1); i });
    for run in variants {
        assert_eq!(run(obj), expected);
    }
    for r in 0..ROUNDS {
        let mut row = [0; N];
        for step in 0..N {
            let position = if (index / N + r) % 2 == 0 {step} else {N - 1 - step};
            let k = (index + position + r) % N;
            let run = black_box(variants[k]);
            let start = Instant::now();
            for _ in 0..REPEATS {
                let _ = black_box(run(black_box(obj)));
            }
            row[k] = start.elapsed().as_nanos() as u64;
        }
        NS.with(|n| {
            for (total, cost) in n.borrow_mut()[r].iter_mut().zip(row) { *total += cost; }
        });
    }
    expected
}
