use std::fs;

use yu_hdf5_matrix::{Block, Table};

fn data(xs: &[f64]) -> Block {
    Block {
        values: xs.to_vec(),
        ..Default::default()
    }
}

#[test]
fn disjoint_rows_and_columns_survive_publication_in_either_axis_order() {
    let dir = tempfile::tempdir().unwrap();
    let ids = ["a".into(), "北".into(), "NA".into()];
    let cols = ["x".into(), "y".into()];
    for reverse in [true, false] {
        let path = dir.path().join(format!("block-{reverse}.h5"));
        let mut table = Table::create(&path, "/data/sites", reverse, &ids, &cols).unwrap();
        assert!(!path.exists());
        table
            .write(
                0..3,
                1..2,
                Block {
                    values: vec![1.0, 0.0, 5.0],
                    na: vec![],
                    nan: vec![1],
                },
            )
            .unwrap();
        assert!(table.read(0..3, 0..2).is_err());
        assert_eq!(table.read(1..3, 1..2).unwrap().nan, [0]);
        table.write(1..3, 0..1, data(&[2.0, -0.0])).unwrap();
        table
            .write(
                0..1,
                0..1,
                Block {
                    na: vec![0],
                    ..data(&[0.0])
                },
            )
            .unwrap();
        table.write(2..3, 1..2, data(&[6.0])).unwrap();
        table.save().unwrap();
        let mut file = Table::open(&path, "/data/sites", reverse).unwrap();
        assert_eq!(file.shape(), [3, 2]);
        assert_eq!(file.ids(0, 1..3).unwrap(), ids[1..]);
        assert_eq!(file.ids(1, 0..2).unwrap(), cols);
        let all = file.read(0..3, 0..2).unwrap();
        assert_eq!(all.na, [0]);
        assert_eq!(all.nan, [3]);
        assert_eq!(all.values, [0.0, 1.0, 2.0, 0.0, -0.0, 6.0]);
        assert!(all.values[4].is_sign_negative());
        assert!(file.write(0..0, 0..0, Block::default()).is_err());
        assert!(file.save().is_err());
    }
}

#[test]
fn abort_close_wrong_counts_and_racing_destinations_never_publish() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("result.h5");
    let ids = ["1".into(), "2".into()];
    let fresh = || Table::create(&path, "/measure", false, &ids, &ids);
    let mut staged = fresh().unwrap();
    assert!(staged.write(0..2, 0..1, data(&[1.0])).is_err());
    assert!(
        staged
            .write(0..2, 0..1, data(&[1.0, f64::INFINITY]))
            .is_err()
    );
    assert!(
        staged
            .write(
                0..2,
                0..1,
                Block {
                    na: vec![0],
                    nan: vec![0],
                    ..data(&[0.0, 1.0])
                }
            )
            .is_err()
    );
    assert!(
        staged
            .write(
                0..1,
                1..2,
                Block {
                    na: vec![1],
                    ..data(&[0.0])
                }
            )
            .is_err()
    );
    assert!(staged.read(0..3, 0..0).is_err());
    assert!(staged.ids(1, 0..3).is_err());
    staged.write(1..2, 0..2, data(&[3.0, 4.0])).unwrap();
    staged.write(1..2, 0..2, data(&[3.0, 4.0])).unwrap();
    assert!(staged.save().is_err());
    drop(fresh().unwrap());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    let mut full = fresh().unwrap();
    full.write(0..2, 0..2, data(&[1.0, 2.0, 3.0, 4.0])).unwrap();
    fs::write(&path, b"other result").unwrap();
    assert!(full.save().is_err());
    assert!(fresh().is_err());
    assert_eq!(fs::read(&path).unwrap(), b"other result");
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
}

#[test]
fn empty_rectangles_and_empty_axes_keep_their_other_dimension() {
    let dir = tempfile::tempdir().unwrap();
    let ids = ["north".into(), "south".into()];
    for (i, (rows, cols)) in [(&ids[..], &[][..]), (&[], &ids[..]), (&[], &[])]
        .into_iter()
        .enumerate()
    {
        let path = dir.path().join(format!("{i}.h5"));
        let mut table = Table::create(&path, "/matrix", true, rows, cols).unwrap();
        table
            .write(0..rows.len(), 0..cols.len(), Block::default())
            .unwrap();
        table.save().unwrap();
        let item = Table::open(&path, "/matrix", true).unwrap();
        assert_eq!(item.shape(), [rows.len(), cols.len()]);
        assert_eq!(item.ids(0, 0..rows.len()).unwrap(), rows);
        assert_eq!(item.ids(1, 0..cols.len()).unwrap(), cols);
        assert!(
            item.read(0..rows.len(), 0..cols.len())
                .unwrap()
                .values
                .is_empty()
        );
    }
}
