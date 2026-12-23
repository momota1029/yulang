//! These checks require neither Python nor R.
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

fn run(root: &Path, args: &[&str], input: &[u8], error: Option<&str>) -> Vec<u8> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_yu-hdf5"))
        .args(args)
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input).unwrap();
    let output = child.wait_with_output().unwrap();
    let message = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.success(),
        error.is_none(),
        "{args:?} {message}"
    );
    assert!(!message.contains("panicked"), "{message}");
    if let Some(reason) = error {
        assert!(message.contains(reason), "{args:?} {message}");
    }
    output.stdout
}

#[test]
fn labels_strides_and_partial_final_blocks() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let input = "\"\",\"x\",\"y\",\"z\"\n\"a,\"\"\",1.0,-0.0,3.0\n\"海\n岸\",4.0,5.0,6.0\n\"NA\",7.0,8.0,9.0\n";
    for (file, opts) in [("native.h5", &[][..]), ("r.h5", &["--hdf5array"][..])] {
        let flags = ["--dataset", "/data/sites", "--block-rows", "2"];
        let write = [&["from-text", "-", file][..], &flags, opts].concat();
        run(root, &write, input.as_bytes(), None);
        let read = [&["to-text", file, "-"][..], &flags, opts].concat();
        assert_eq!(run(root, &read, b"", None), input.as_bytes());
        let pick = [
            &read[..],
            &[
                "--transpose",
                "--cols",
                "1",
                "3",
                "--rows",
                "1",
                "2",
                "--tsv",
            ],
        ]
        .concat();
        assert_eq!(
            run(root, &pick, b"", None),
            "\"\"\t\"海\n岸\"\t\"NA\"\n\"y\"\t5.0\t8.0\n".as_bytes()
        );
        let wrong = if opts.is_empty() {
            [read, vec!["--hdf5array"]].concat()
        } else {
            read[..read.len() - 1].to_vec()
        };
        run(root, &wrong, b"", Some("scale layout mismatch"));
    }
}

#[test]
fn missing_values_are_opt_in_and_keep_signed_zero() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let write = [
        "from-text",
        "-",
        "gaps.h5",
        "--block-rows",
        "1",
        "--allow-missing",
    ];
    for invalid in ["Inf", "-Inf", "NaN"] {
        let data = format!(",x,y\nA,,0\nB,-0.0,{invalid}\n");
        run(root, &write, data.as_bytes(), Some("nonfinite"));
        assert!(!root.join("gaps.h5").exists());
    }
    run(root, &write, b",x,y\nA,,0\nB,-0.0,NA\nNA,,\n", None);
    run(
        root,
        &["to-text", "gaps.h5", "strict.csv"],
        b"",
        Some("nonfinite"),
    );
    assert!(!root.join("strict.csv").exists());
    let read = [
        "to-text",
        "gaps.h5",
        "-",
        "--allow-missing",
        "--block-rows",
        "2",
    ];
    assert_eq!(
        run(root, &read, b"", None),
        b"\"\",\"x\",\"y\"\n\"A\",,0.0\n\"B\",-0.0,\n\"NA\",,\n"
    );
}

#[test]
fn r_na_and_nan_can_be_exchanged_separately_without_reinterpreting_ids() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let flag = "--distinguish-missing";
    let input = b",a,b,c\nNA,NA,NaN,-0.0\nNaN,,1.0,0.0\n";
    run(root, &["from-text", "-", "cells.h5", flag], input, None);
    let values = hdf5::File::open(root.join("cells.h5"))
        .unwrap()
        .dataset("matrix")
        .unwrap()
        .read_raw::<f64>()
        .unwrap();
    assert_eq!(values[0].to_bits(), 0x7ff0_0000_0000_07a2);
    assert_eq!(values[3].to_bits(), values[0].to_bits());
    assert!(values[1].is_nan() && values[1].to_bits() as u32 != 1954);
    let data = run(root, &["to-text", "cells.h5", "-", flag], b"", None);
    assert_eq!(
        data,
        b"\"\",\"a\",\"b\",\"c\"\n\"NA\",\"NA\",\"NaN\",-0.0\n\"NaN\",\"NA\",1.0,0.0\n"
    );
    run(
        root,
        &["to-text", "cells.h5", "-", flag, "--allow-missing"],
        b"",
        Some("cannot be used"),
    );
    run(
        root,
        &["from-text", "-", "out.h5", flag],
        b",a\nb,Inf\n",
        Some("nonfinite"),
    );
    assert!(!root.join("out.h5").exists());
}

#[test]
fn malformed_inputs_never_publish_and_existing_files_survive() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cmd = ["from-text", "-", "result.h5", "--block-rows", "1"];
    for (record, reason) in [
        ("b,9007199254740993", "exactly"),
        ("b,Inf", "nonfinite"),
        ("b,\"3", "end of data"),
        ("b,\"3\"4", "closing quote"),
        ("\nb,1", "empty record"),
        ("a,3", "duplicate"),
        ("b,3,4", "field count"),
        ("b,", "decimal"),
        ("b,NA", "decimal"),
    ] {
        run(
            root,
            &cmd,
            format!(",x\na,1\n{record}").as_bytes(),
            Some(reason),
        );
        assert_eq!(fs::read_dir(root).unwrap().count(), 0);
    }
    let path = root.join("result.h5");
    fs::write(&path, b"original").unwrap();
    run(root, &cmd, b",x\na,2", Some("already exists"));
    assert_eq!(fs::read(path).unwrap(), b"original");
}

#[test]
fn sparse_empty_columns_duplicates_and_large_indices() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let header = "%%MatrixMarket matrix coordinate real general\n";
    let from = ["from-mtx", "-", "matrix.h5", "--block-entries", "1"];
    for (body, reason) in [
        ("2 1 2\n1 1 4\n1 1 5", "column-ordered"),
        ("2 1 1\n1 1 0", "nonzeros"),
        ("2 1 1\n3 1 1", "bounds"),
        ("2 1 1", "missing"),
        ("2 2 0\n1 2 3", "unexpected"),
    ] {
        run(
            root,
            &from,
            format!("{header}{body}").as_bytes(),
            Some(reason),
        );
        assert_eq!(fs::read_dir(root).unwrap().count(), 0);
    }
    for body in ["0 0 0\n", "3 0 0\n", "0 4 0\n", "5 3 0\n"] {
        let canonical = format!("{header}{body}");
        run(root, &from, canonical.as_bytes(), None);
        assert_eq!(
            run(root, &["to-mtx", "matrix.h5", "-"], b"", None),
            canonical.as_bytes()
        );
        fs::remove_file(root.join("matrix.h5")).unwrap();
    }
    let huge =
        format!("{header}9007199254740995 5 2\n9007199254740994 3 1.0\n9007199254740995 3 -3.0\n");
    run(root, &from, huge.as_bytes(), None);
    let to = [
        "to-mtx",
        "matrix.h5",
        "-",
        "--block-entries",
        "1",
        "--transpose",
        "--cols",
        "9007199254740993",
        "9007199254740995",
        "--rows",
        "2",
        "3",
    ];
    assert_eq!(
        run(root, &to, b"", None),
        format!("{header}1 2 2\n1 1 1.0\n1 2 -3.0\n").as_bytes()
    );
}
