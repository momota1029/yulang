use super::*;

const DATA: &str = r#"struct item {k: int, n: int}
my start = item {k: 9,n: 7}
my original = [start,start,start,start]
"#;
fn check(code: &str, steps: usize) {
    let lib = Prelude::standard().unwrap();
    let (script, p) = lib
        .compile_cps_at(format!("{DATA}{code}").into(), None)
        .unwrap();
    let mut out = Vec::new();
    script
        .run_with_host(
            &mut out,
            65536,
            crate::effect::nominal::syntax::script::Host::Preview,
        )
        .unwrap();
    let mut t = Report::default();
    assert_eq!(execute::<false>(&p.0, 65536, &mut t, None).unwrap(), out);
    assert_eq!(t.table_steps, steps);
    assert_eq!(p.observe(65536).unwrap().0, out);
}

#[test]
fn overlap_keeps_the_last_write_and_the_original_rows() {
    check(
        r#"my f n =
    my $xs = original
    for i in 0..<n:
        my j = std::int::mod i 4
        my x = $xs[j]
        &xs[j] = item {k: x.n, n: x.k+1}
        &xs[j] = item {k: x.k+i, n: x.n-2}
    $xs
say: (f 102,original)
say: start.k"#,
        102,
    )
}
#[test]
fn a_read_after_a_store_sees_the_new_row() {
    check(
        r#"my f n =
    my $xs = original
    for i in 0..<n:
        my j = std::int::mod i 4
        my x = $xs[j]
        &xs[j] = item {k: x.n, n: x.k+1}
        my y = $xs[j]
        &xs[j] = item {k: y.n, n: x.n+i}
    $xs
say: (f 106, original)"#,
        0,
    )
}
#[test]
fn a_late_overflow_resumes_before_the_first_write_of_the_step() {
    check(
        r#"my f n =
    my $xs = original
    for i in 0..<n:
        my p = $xs[0]
        my q = $xs[1]
        &xs[0] = item {k: p.k+1,n: i}
        &xs[1] = item {k: q.k,n: q.n*2}
    $xs
say: (f 100,original)"#,
        60,
    )
}

#[test]
fn repeated_reads_keep_all_fields_across_a_branch_and_scalar_update() {
    check(
        r#"struct packet {id: int, amount: int, count: int}
my initial = (0..<5).map \i -> packet {id: i, amount: 11, count: 0}
my move_each n =
    my $xs = initial
    my $changes = 0
    for k in 0..<n:
        my i = std::int::mod k 5
        my j = std::int::mod (2*k+1) 5
        my p = $xs[i]
        my q = $xs[j]
        if p.amount > 0 and not (i == j):
            my again = $xs[i]
            &xs[i] = packet {id: p.id, amount: again.amount-1, count: p.count+1}
            &xs[j] = packet {id: q.id, amount: q.amount+1, count: q.count+1}
            &changes = $changes+1
    ($changes, $xs)
say: (move_each 103, initial)"#,
        103,
    )
}

#[test]
fn invalid_late_destinations_never_publish_the_first_row() {
    use portable::Storage;
    let mut bank = [0; BANK_WORDS];
    bank[2] = 42;
    let exit = Exit {
        writes: SmallVec::new(),
        indexed: None,
        rows: Box::new([(0, [2; MAX_ARRAYS]), (1, [2; MAX_ARRAYS])]),
        calls: 0,
    };
    let original = vec![[7, 9, 11, 13], [17, 19, 23, 29]];
    let mut data = original.clone();
    for bad in [-1, 2, 1 << 32] {
        bank[1] = bad;
        assert_eq!(data.commit(&mut bank, &exit), None);
        assert_eq!(data, original);
        assert_eq!(data.lookup(&mut bank, 4, 0, bad), None);
    }
    bank[1] = 1;
    data.commit(&mut bank, &exit).unwrap();
    assert_eq!(data, [[42; 4]; 2]);
}

#[test]
fn narrow_reads_leave_the_next_slot_untouched() {
    use portable::Storage;
    let mut bank = [0; BANK_WORDS];
    bank[3] = 7;
    vec![[23]].lookup(&mut bank, 2, 0, 0).unwrap();
    assert_eq!(&bank[2..4], &[23, 7]);
}

#[test]
fn a_permuted_constructor_keeps_the_declared_slots_after_a_shared_read() {
    check(
        r#"my f n =
    my $xs = original
    for i in 0..<n:
        my j = std::int::mod i 4
        my p = $xs[j]
        &xs[j] = item {n: p.k+i, k: p.n+1}
    $xs
say: (f 137, original)"#,
        137,
    )
}
