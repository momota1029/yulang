#![cfg(feature = "syntax")]
//! §8.5. Only the terminal provider needs to be linked with HDF5.
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError},
};

#[test]
fn catch_and_replay_a_block_without_opening_a_file() {
    let lib = Prelude::standard().unwrap();
    let src = r#"my mock (x: [hdf5] _) = catch x:
    hdf5::read (id,i,j,k,l), resume -> resume ([id*1.0,i*1.0],[j],[k])
mock: hdf5::read (9,0,1,0,2)"#;
    let script = lib.compile_script(src.into()).unwrap();
    for host in [Host::Native, Host::Preview, Host::Unsupported] {
        assert_eq!(
            script.run_with_host(&mut Vec::new(), 128, host).unwrap(),
            ["([9.0, 0.0], [1], [0])"]
        );
    }
    for bad in [
        "hdf5::read (1,0.5,2,0,2)",
        "hdf5::open (\"path\",\"/x\",false)",
        "hdf5::create (false,\"/x\",false,[\"a\"],[\"b\"])",
        "hdf5::write (1,0,1,0,1,[true],[],[])",
        "hdf5::row_ids (1,0,false)",
        "hdf5::save \"id\"",
        "hdf5::close false",
    ] {
        assert!(lib.compile_script(bad.into()).is_err(), "{bad}");
    }
    let bad = src.replace("[j],[k]", "[true],[k]");
    assert!(lib.compile_script(bad.as_str().into()).is_err(), "{bad}");
}

#[test]
fn non_native_hosts_reject_only_uncaught_requests() {
    let lib = Prelude::standard().unwrap();
    for src in ["hdf5::rows 1", "hdf5::read (1,0,1,0,1)", "hdf5::close 77"] {
        let image = lib.compile_script(src.into()).unwrap();
        for host in [Host::Preview, Host::Unsupported] {
            assert!(
                matches!(image.run_with_host(&mut Vec::new(),128,host),Err(RunError::Abort(e)) if e.contains("std::io::hdf5"))
            );
        }
        #[cfg(not(feature = "hdf5-system"))]
        assert!(
            matches!(image.run(&mut Vec::new(),128),Err(RunError::Abort(e)) if e.contains("std::io::hdf5"))
        );
    }
}

#[test]
fn published_host_types_are_inferred_without_a_provider() {
    let lib = Prelude::standard().unwrap();
    let source = r#"our read id = std::io::hdf5::read (id,0,1,0,2)
our write id xs na nan = hdf5::write (id,0,1,0,2,xs,na,nan)
our size id = hdf5::rows id"#;
    let (_, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(
        types
            .iter()
            .map(|(_, t)| t.as_deref().unwrap())
            .collect::<Vec<_>>(),
        [
            "int -> [hdf5] (list float, list int, list int)",
            "int -> list float -> list int -> list int -> [hdf5] ()",
            "int -> [hdf5] int"
        ]
    );
}

const BLOCKS: &str =
    "use std::bioc::hdf5::*\nuse std::bioc::delayed::*\nuse std::bioc::missing::*\n";

#[test]
fn absent_positions_skip_delayed_reads_and_zero_width_survives() {
    let lib = Prelude::standard().unwrap();
    let src = format!(
        r#"{BLOCKS}
my v = delayed 2 3: \i j ->
    if i == j: builtin::abort "absent read"
    (i*3+j)*1.0
my a = h5_from_masked: with_missing [0,1] [0,1] v
(a.values,a.na,a.nan)
a.h5_masked.row_nobs
my empty = h5_from_masked: with_missing [] [] (delayed 3 0 (\i j -> 1.0))
(empty.values,empty.na,empty.h5_complete.rows,empty.h5_complete.cols)
my b = h5_from_source [[1.0,2.0],[3.0,4.0]]
b.h5_complete.row_sums
"#
    );
    let script = lib.compile_script(src.as_str().into()).unwrap();
    assert_eq!(
        script
            .run_with_host(&mut Vec::new(), 4096, Host::Preview)
            .unwrap(),
        [
            "([0.0, 1.0, 2.0, 3.0, 0.0, 5.0], [0, 4], [])",
            "[2, 2]",
            "([], [], 3, 0)",
            "[3.0, 7.0]"
        ]
    );
}

#[test]
fn invalid_blocks_are_rejected_before_statistics_run() {
    let lib = Prelude::standard().unwrap();
    for (fields, view, error) in [
        (
            "values:[],na:[],nan:[]",
            "h5_complete",
            "invalid HDF5 block shape",
        ),
        (
            "values:[0.0],na:[0],nan:[]",
            "h5_complete",
            "incomplete HDF5",
        ),
        (
            "values:[0.0],na:[],nan:[0]",
            "h5_complete",
            "incomplete HDF5",
        ),
        (
            "values:[1.0],na:[0],nan:[0]",
            "h5_masked",
            "duplicate HDF5 offset",
        ),
        (
            "values:[1.0],na:[],nan:[1]",
            "h5_masked",
            "invalid HDF5 offset",
        ),
    ] {
        let src =
            format!("{BLOCKS}my block = h5_block {{rows:1,cols:1,{fields}}}\nmy _ = block.{view}");
        let script = lib.compile_script(src.as_str().into()).unwrap();
        let got = script.run_with_host(&mut Vec::new(), 4096, Host::Preview);
        assert!(
            matches!(got,Err(RunError::Abort(ref e)) if e.contains(error)),
            "{src}\n{got:?}"
        );
    }
}

#[test]
fn tiles_skip_empty_axes_and_reject_bad_sizes_before_any_request() {
    let lib = Prelude::standard().unwrap();
    let src = format!(
        r#"{BLOCKS}
my narrow = h5_table {{id:0,rows:3,cols:0}}
my short = h5_table {{id:0,rows:0,cols:2}}
my add s i j b = s+b.rows*b.cols
narrow.fold_h5_tiles 2 3 17 add
short.fold_h5_tiles 2 3 29 add
short.fold_h5_blocks 3 7 (\n i b -> n+b.rows)
narrow.fold_h5_col_blocks 2 5 (\n j b -> n+b.cols)
"#
    );
    let script = lib.compile_script(src.as_str().into()).unwrap();
    assert_eq!(
        script
            .run_with_host(&mut Vec::new(), 4096, Host::Preview)
            .unwrap(),
        ["17", "29", "7", "5"]
    );
    for (call, error) in [
        ("short.fold_h5_tiles 0 2 1 add", "nonpositive HDF5 tile"),
        ("narrow.fold_h5_tiles 1 (-2) 1 add", "nonpositive HDF5 tile"),
        (
            r"short.fold_h5_col_blocks 0 1 (\s j b -> s+b.cols)",
            "nonpositive HDF5 block",
        ),
        ("short.write_h5_rows 0 one", "HDF5 row width mismatch"),
        ("narrow.write_h5_cols 0 one", "HDF5 column height mismatch"),
    ] {
        let input = format!("{src}my one = h5_from_source [[1.0]]\n{call}");
        let script = lib.compile_script(input.as_str().into()).unwrap();
        let got = script.run_with_host(&mut Vec::new(), 4096, Host::Preview);
        assert!(
            matches!(got,Err(RunError::Abort(ref e)) if e.contains(error)),
            "{call}\n{got:?}"
        );
    }
}

#[cfg(all(feature = "hdf5-system", not(target_family = "wasm")))]
mod native {
    use super::*;
    use std::{fs, path::Path, process::Command};

    fn run(folder: &Path, src: &str, error: Option<&str>) -> String {
        let entry = folder.join("main.yu");
        fs::write(&entry, src).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_yulang"))
            .current_dir(folder)
            .arg("run")
            .arg(entry)
            .output()
            .unwrap();
        let message = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), error.is_none(), "{src}\n{message}");
        if let Some(reason) = error {
            assert!(
                message.contains(reason) && !message.contains("panicked"),
                "{message}"
            );
        }
        String::from_utf8(output.stdout).unwrap()
    }

    const CREATE: &str = r#"my path = std::text::path::of_bytes: std::text::str::to_bytes "new.h5"
my id = std::io::hdf5::create (path,"/a/b",true,["one","two"],["a","海","c"])
"#;

    #[test]
    fn write_and_read_snapshots_across_loaded_files_and_closed_handles() {
        let dir = tempfile::tempdir().unwrap();
        let src = format!(
            r#"{CREATE}
my $xs = [1.0,2.0,3.0,4.0]
hdf5::write (id,0,2,1,3,$xs,[1],[2])
&xs[0] = 9.0
hdf5::write (id,0,2,0,1,[-0.0,0.0],[],[])
say: hdf5::read (id,1,2,0,3)
hdf5::save id"#
        );
        assert_eq!(run(dir.path(), &src, None), "([0.0, 0.0, 4.0], [], [1])\n");
        fs::write(
            dir.path().join("reader.yu"),
            r#"pub take () =
    my path = std::text::path::of_bytes: std::text::str::to_bytes "new.h5"
    my id = std::io::hdf5::open (path,"/a/b",true)
    my rows = hdf5::row_ids (id,0,hdf5::rows id)
    my cols = hdf5::col_ids (id,1,hdf5::cols id)
    my block = hdf5::read (id,0,2,0,3)
    hdf5::close id
    (rows,cols,block)"#,
        )
        .unwrap();
        let got = run(dir.path(), "mod reader;\nsay: reader::take()", None);
        assert_eq!(
            got,
            "([one, two], [海, c], ([-0.0, 1.0, 0.0, 0.0, 0.0, 4.0], [2], [4]))\n"
        );
        run(dir.path(), &src, Some("already exists"));
    }

    #[test]
    fn tile_order_short_edges_and_missing_positions_follow_logical_axes() {
        let dir = tempfile::tempdir().unwrap();
        let src = format!(
            r#"{BLOCKS}
my path = std::text::path::of_bytes: std::text::str::to_bytes "tiles.h5"
my dest = create_h5(hdf5array=true,path,["a","b","c"],["x","y","z"])
dest.write_h5_cols 0 (h5_from_source [[1.0,2.0],[4.0,5.0],[7.0,8.0]])
dest.write_h5_cols 2 (h5_block {{rows:3,cols:1,values:[3.0,6.0,0.0],na:[],nan:[2]}})
dest.write_h5_rows 0 (h5_block {{rows:1,cols:3,values:[0.0,2.0,3.0],na:[0],nan:[]}})
dest.save_h5
my source = open_h5(hdf5array=true,path)
my tile n i j block =
    say: (i,j,block.rows,block.cols,block.values,block.na,block.nan)
    n+block.rows*block.cols
say: source.fold_h5_tiles 2 2 0 tile
my column n j block =
    say: (j,block.values,block.na,block.nan)
    n+block.cols
say: source.fold_h5_col_blocks 2 0 column
my last = source.read_h5_cols 2 3
source.close_h5
say last.values"#
        );
        assert_eq!(
            run(dir.path(), &src, None),
            concat!(
                "(0, 0, 2, 2, [0.0, 2.0, 4.0, 5.0], [0], [])\n",
                "(0, 2, 2, 1, [3.0, 6.0], [], [])\n",
                "(2, 0, 1, 2, [7.0, 8.0], [], [])\n",
                "(2, 2, 1, 1, [0.0], [], [0])\n",
                "9\n",
                "(0, [0.0, 2.0, 4.0, 5.0, 7.0, 8.0], [0], [])\n",
                "(2, [3.0, 6.0, 0.0], [], [2])\n",
                "3\n",
                "[3.0, 6.0, 0.0]\n",
            )
        );
    }

    #[test]
    fn an_unpublished_file_is_removed_on_close_on_error_and_at_normal_exit() {
        let dir = tempfile::tempdir().unwrap();
        for (body, error) in [
            ("hdf5::close id", None),
            ("hdf5::rows id", None),
            ("hdf5::close id\nhdf5::close id", Some("invalid table ID")),
            ("hdf5::save id", Some("incomplete table")),
            ("hdf5::read (id,1,2,0,1)", Some("unwritten")),
            (
                "hdf5::write (id,0,1,0,1,[1.0],[0],[0])",
                Some("duplicate missing offset"),
            ),
            (
                "hdf5::write (id,0,1,0,1,[1.0],[],[1])",
                Some("missing offset out of range"),
            ),
            ("hdf5::write (id,0,1,0,3,[1.0],[],[])", Some("wrong number")),
            ("hdf5::read (id,1,0,0,1)", Some("interval")),
            ("hdf5::read (id,1,3,0,3)", Some("interval")),
            ("hdf5::read (id,-1,0,0,0)", Some("nonnegative")),
            (
                "hdf5::read (id,0,999999999999999999999999,0,1)",
                Some("nonnegative"),
            ),
            ("builtin::abort \"discard\"", Some("discard")),
        ] {
            run(dir.path(), &format!("{CREATE}{body}"), error);
            assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1, "{body}");
        }
    }

    #[test]
    fn executions_start_with_no_open_tables() {
        let script = Prelude::standard()
            .unwrap()
            .compile_script("hdf5::rows 1".into())
            .unwrap();
        for _ in 0..2 {
            assert!(
                matches!(script.run(&mut Vec::new(),128),Err(RunError::Abort(e)) if e.contains("invalid table ID"))
            );
        }
    }
}
