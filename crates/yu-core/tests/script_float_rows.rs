#![cfg(feature = "syntax")]
//! §8.5. The table is host state. Rows passed to a program are immutable values.
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError},
};

#[test]
fn signatures_and_packet_types_are_checked() {
    let lib = Prelude::standard().unwrap();
    let src = r#"our make () = std::io::float_rows::create()
our add id x = std::io::float_rows::push (id,x)
our read id i = std::io::float_rows::get (id,i)
our dispose id = std::io::float_rows::close id"#;
    let (_, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types
            .iter()
            .map(|(_, t)| t.as_deref().unwrap())
            .collect::<Vec<_>>(),
        [
            "() -> [float_rows] int",
            "int -> list float -> [float_rows] ()",
            "int -> int -> [float_rows] list float",
            "int -> [float_rows] ()",
        ]
    );
    for bad in [
        "float_rows::create 1",
        "float_rows::close true",
        "float_rows::get (1,0.5)",
        "float_rows::push (false,[1.0])",
        "float_rows::push (0,[true])",
        "my xs: list int = [1]\nfloat_rows::push (1,xs)",
    ] {
        assert!(lib.compile_script(bad.into()).is_err(), "{bad}");
    }
}

#[test]
fn only_unhandled_requests_need_the_native_provider() {
    let lib = Prelude::standard().unwrap();
    let src = r#"my mock (x: [float_rows] _) = catch x:
    float_rows::get (id,i), k -> k [id*1.0, i*1.0]
mock: float_rows::get (123, 2)"#;
    let image = lib.compile_script(src.into()).unwrap();
    for host in [Host::Preview, Host::Unsupported] {
        assert_eq!(
            image.run_with_host(&mut Vec::new(), 100, host).unwrap(),
            ["[123.0, 2.0]"]
        );
        let direct = lib.compile_script("float_rows::create()".into()).unwrap();
        assert!(matches!(direct.run_with_host(&mut Vec::new(),100,host),
            Err(RunError::Abort(e)) if e.contains("std::io::float_rows")));
    }
    assert!(
        lib.compile_script(src.replace("k [id*1.0, i*1.0]", "k [true]").into())
            .is_err()
    );
}

#[cfg(not(target_family = "wasm"))]
mod native {
    use super::*;

    #[test]
    fn two_resumptions_append_to_the_same_table() {
        let src = r#"act ask:
    our get: () -> int
my id = float_rows::create()
my both (x: [_] _) = catch x:
    ask::get(), k ->
        my a = k 3
        my b = k 7
        a+b
both:
    my n = ask::get()
    float_rows::push (id,[1.0*n])
    n
float_rows::get (id,0)
float_rows::get (id,1)"#;
        let image = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .unwrap();
        assert_eq!(
            image.run(&mut Vec::new(), 100).unwrap(),
            ["10", "[3.0]", "[7.0]"]
        );
    }

    #[test]
    fn views_survive_mutation_reloads_and_close() {
        let src = r#"my a = float_rows::create()
my b = float_rows::create()
my $x = [3.0,-0.0]
float_rows::push (a,$x)
&x[0] = 7.0
float_rows::push (b,[0.25])
for i in 1..<8195:
    float_rows::push (a,[1.0*i,0.5])
my first = float_rows::get (a,0)
my middle = float_rows::get (a,4096)
my last = float_rows::get (a,8194)
float_rows::close a
(first,middle,last,float_rows::get (b,0))"#;
        let image = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .unwrap();
        for _ in 0..2 {
            let mut out = Vec::new();
            let roots = image.run(&mut out, 100).unwrap();
            assert_eq!(
                roots.last().unwrap(),
                "([3.0, -0.0], [4096.0, 0.5], [8194.0, 0.5], [0.25])"
            );
        }
    }

    #[test]
    fn invalid_rows_indices_and_handles_abort() {
        let lib = Prelude::standard().unwrap();
        let start = "my id = float_rows::create()\nfloat_rows::push (id,[1.0])\n";
        for (bad, reason) in [
            ("float_rows::push (id,[])", "empty row"),
            ("float_rows::push (id,[1.0,2.0])", "row width mismatch"),
            ("float_rows::get (id,-1)", "row index out of range"),
            ("float_rows::get (id,1)", "row index out of range"),
            (
                "float_rows::get (id,100000000000000000000000000)",
                "row index out of range",
            ),
            ("float_rows::get (-1,0)", "invalid table ID"),
            ("float_rows::push (id+1,[2.0])", "invalid table ID"),
            (
                "float_rows::close id\nfloat_rows::close id",
                "invalid table ID",
            ),
            (
                "float_rows::close id\nmy b=float_rows::create()\nfloat_rows::push (b,[1.0])\nfloat_rows::get (id,0)",
                "invalid table ID",
            ),
        ] {
            let image = lib.compile_script(format!("{start}{bad}").into()).unwrap();
            assert!(
                matches!(image.run(&mut Vec::new(),100), Err(RunError::Abort(e)) if e.contains(reason)),
                "{bad}"
            );
        }
    }

    #[test]
    fn linked_library_can_be_the_only_user_of_float_rows() {
        let dir = tempfile::tempdir().unwrap();
        let entry = dir.path().join("main.yu");
        std::fs::write(&entry, "mod rows;\nsay: rows::fetch()").unwrap();
        std::fs::write(
            dir.path().join("rows.yu"),
            r#"pub fetch () =
    my id = std::io::float_rows::create()
    std::io::float_rows::push (id,[7.0])
    std::io::float_rows::get (id,0)"#,
        )
        .unwrap();
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_yulang"))
            .arg("run")
            .arg(entry)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"[7.0]\n");
    }

    // Set a process-local temporary directory. Neither a script abort
    // nor normal completion may leave a named copy of the input.
    #[cfg(target_os = "linux")]
    #[test]
    fn fit_replays_the_disk_prefix_and_tail_or_runs_without_temp_storage() {
        use std::{fs, process::Command};
        let dir = tempfile::tempdir().unwrap();
        let scratch = dir.path().join("scratch");
        fs::create_dir(&scratch).unwrap();
        let train = dir.path().join("train.csv");
        let test = dir.path().join("test.csv");
        // Four binary64 values per row. Cross 2,048 rows and finish
        // with a partial block whose final line has no trailing LF.
        let data = include_str!("../../../examples/fit-train.csv")
            .repeat(129)
            .replace('\n', "\r\n");
        fs::write(&train, data.trim_end()).unwrap();
        fs::write(&test, include_bytes!("../../../examples/fit-test.csv")).unwrap();
        let run = |reread: bool, tmp: &std::path::Path| {
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_yulang"));
            cmd.env("TMPDIR", tmp)
                .args(["run", "../../examples/22_variable_fit.yu", "--"])
                .arg(&train)
                .arg(&test);
            if reread {
                cmd.arg("--reread");
            }
            cmd.output().unwrap()
        };
        let cached = run(false, &scratch);
        assert!(cached.status.success(), "{cached:?}");
        assert!(fs::read_dir(&scratch).unwrap().next().is_none());
        let unavailable = run(false, &train);
        assert!(!unavailable.status.success());
        assert!(
            String::from_utf8_lossy(&unavailable.stderr)
                .contains("temporary file operation failed")
        );
        let streamed = run(true, &train);
        assert!(streamed.status.success(), "{streamed:?}");
        assert_eq!(cached.stdout, streamed.stdout);
        assert!(String::from_utf8_lossy(&cached.stdout).contains("logistic passes 5"));
        fs::write(&train, format!("{data}1,2,3,4")).unwrap();
        let malformed = run(false, &scratch);
        assert!(!malformed.status.success());
        assert!(String::from_utf8_lossy(&malformed.stderr).contains("expected label 0 or 1"));
        assert!(fs::read_dir(&scratch).unwrap().next().is_none());
    }
}
