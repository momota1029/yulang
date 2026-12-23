use hdf5::{File, H5Type};
use std::path::Path;
use yu_hdf5_matrix::{Block, Table, numbers::R_NA};

fn native<T: H5Type>(path: &Path, n: u64, offsets: &[u64], rows: &[u64], data: &[T]) {
    let f = File::create(path).unwrap();
    let g = f.create_group("matrix").unwrap();
    let shape = [n, offsets.len() as u64 - 1];
    for (name, xs) in [
        ("shape", &shape[..]),
        ("indptr", offsets),
        ("indices", rows),
    ] {
        g.new_dataset_builder().with_data(xs).create(name).unwrap();
    }
    g.new_dataset_builder()
        .with_data(data)
        .create("data")
        .unwrap();
}

#[test]
fn sparse_native_keeps_both_axes_and_implicit_zeros_without_storing_a_dense_table() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("sparse.h5");
    let n = 200_000_000;
    native(
        &path,
        n,
        &[0, 0, 3, 5, 5],
        &[n - 1, n - 3, n - 2, n - 2, n - 3],
        &[R_NA, 6.0, f64::NAN, -0.0, R_NA],
    );
    for r_order in [false, true] {
        let mut table = Table::open(&path, "/matrix", r_order).unwrap();
        let end = n as usize;
        assert_eq!(table.shape(), [end, 4]);
        assert_eq!(
            table.ids(0, end - 2..end).unwrap(),
            ["199999998", "199999999"]
        );
        assert_eq!(table.ids(1, 1..4).unwrap(), ["1", "2", "3"]);
        let b = table.read(end - 3..end, 1..4).unwrap();
        assert_eq!(b.values, [6.0, 0.0, 0.0, 0.0, -0.0, 0.0, 0.0, 0.0, 0.0]);
        assert_eq!(b.na, [1, 6]);
        assert_eq!(b.nan, [3]);
        assert_eq!(b.values[4].to_bits(), (-0.0_f64).to_bits());
        assert!(table.read(0..0, 0..4).unwrap().values.is_empty());
        assert!(table.read(end - 1..end + 1, 0..1).is_err());
        assert!(table.write(0..0, 0..0, Block::default()).is_err());
        assert!(table.save().is_err());
    }
}

#[test]
fn duplicates_abort_on_open_even_for_zeros_missing_values_or_nonadjacent_indices() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("dup.h5");
    for xs in [[0.0, 0.0], [1.0, 3.0], [R_NA, f64::NAN]] {
        native(&path, 2, &[0, 1, 3], &[0, 0, 0], &[1.0, xs[0], xs[1]]);
        let e = Table::open(&path, "/matrix", false).err().unwrap();
        assert!(e.to_string().contains("duplicate sparse coordinate"), "{e}");
    }
    // A single column crosses the 4096-entry read boundary. Its last
    // row is lower than its predecessor, and the first row repeats.
    let mut rows: Vec<u64> = (1..=4096).collect();
    rows.extend([0, 1]);
    let values: Vec<_> = rows.iter().map(|&i| i as f64).collect();
    native(&path, 4098, &[0, 0, 4098], &rows, &values);
    let e = Table::open(&path, "/matrix", true).err().unwrap();
    assert!(
        e.to_string()
            .contains("duplicate sparse coordinate at entry 4097"),
        "{e}"
    );
    rows[4097] = 4097;
    native(&path, 4098, &[0, 0, 4098], &rows, &values);
    let ok = Table::open(&path, "/matrix", true).unwrap();
    assert_eq!(
        ok.read(4095..4098, 1..2).unwrap().values,
        [4095.0, 4096.0, 1.0]
    );
}

#[test]
fn a_cut_checks_only_selected_values_but_always_checks_the_index() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("cut.h5");
    native(&path, 3, &[0, 2], &[0, 2], &[4_u64, 9007199254740993]);
    let t = Table::open(&path, "matrix", false).unwrap();
    assert_eq!(t.read(0..2, 0..1).unwrap().values, [4.0, 0.0]);
    assert!(t.read(2..3, 0..1).is_err());
    drop(t);
    native(&path, 2, &[0, 1, 2], &[0, 2], &[1.0, 2.0]);
    assert!(Table::open(&path, "matrix", false).is_err());
    native(&path, 3, &[0, 2, 1, 2], &[0, 2], &[1.0, 2.0]);
    assert!(Table::open(&path, "matrix", false).is_err());
    native(&path, 2, &[0], &[], &[] as &[f64]);
    let t = Table::open(&path, "matrix", false).unwrap();
    assert_eq!(t.shape(), [2, 0]);
    assert!(t.read(0..2, 0..0).unwrap().values.is_empty());
}
