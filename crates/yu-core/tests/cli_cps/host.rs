//! Actual host selection is part of each case. Fallback would mask a missing lowering.
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError, RunTarget, ScriptError},
};

fn run_host(text: &str, host: Host, args: &[String]) -> (Vec<u8>, Result<(), ScriptError>) {
    let lib = Prelude::standard().unwrap();
    let mut output = Vec::new();
    let result = lib.run_selected(text.into(), None, false, true, |target| {
        let RunTarget::Registers(program) = target else {
            panic!("required the register interpreter for {text}")
        };
        program.run_with_args(&mut output, 1000, host, args)?;
        Ok(Vec::new())
    });
    (output, result.map(drop))
}

fn same_host(text: &str, host: Host, args: &[String]) -> Vec<u8> {
    let mut old = Vec::new();
    let expected = Prelude::standard()
        .unwrap()
        .run_at(text.into(), None, &mut old, 1000, host, args)
        .map(drop);
    let (new, result) = run_host(text, host, args);
    assert_eq!(format!("{result:?}"), format!("{expected:?}"), "{text}");
    assert_eq!(new, old, "{text}");
    assert!(
        !matches!(expected, Err(ScriptError::Compile(_))),
        "{text}: {expected:?}"
    );
    new
}

#[test]
fn host_arguments_belong_to_each_invocation() {
    let text = "my argv() = std::io::args::get()\nsay (argv())\nsay (args::get())";
    let lib = Prelude::standard().unwrap();
    lib.run_selected(text.into(), None, false, true, |target| {
        let RunTarget::Registers(program) = target else {
            panic!("arguments")
        };
        let mut buf = Vec::new();
        program.run_to(&mut buf, 100)?;
        assert_eq!(buf, b"[]\n[]\n");
        let mut output = Vec::new();
        program.run_with_args(
            &mut output,
            100,
            Host::Native,
            &["--".into(), "a b".into(), "猫".into()],
        )?;
        assert_eq!(output, "[--, a b, 猫]\n[--, a b, 猫]\n".as_bytes());
        Ok(Vec::new())
    })
    .unwrap();
}

#[test]
fn an_argument_handler_precedes_the_host() {
    let code = "my run (x: [args] _) = catch x: args::get(), k -> k [\"mock\"]\nsay (run (std::io::args::get()))";
    assert_eq!(
        same_host(code, Host::Preview, &["external".into()]),
        b"[mock]\n"
    );
    same_host("args::get()", Host::Unsupported, &[]);
}

#[test]
fn clock_is_read_at_the_visible_request() {
    let code = "say 1\nsay ((std::time::clock::now()).epoch_nanos > 0)";
    let (bytes, result) = run_host(code, Host::Native, &[]);
    result.unwrap();
    assert_eq!(bytes, b"1\ntrue\n");
    assert_eq!(same_host(code, Host::Preview, &[]), b"1\n");
    let intercepted = r#"my fake(x: [std::time::clock] _) = catch x:
    std::time::clock::now(), k -> k (std::time::instant { epoch_nanos: 123 })
    value -> value
say ((fake (std::time::clock::now())).epoch_nanos)"#;
    assert_eq!(same_host(intercepted, Host::Preview, &[]), b"123\n");
}

#[test]
fn argument_requests_use_the_explicit_register_host() {
    let lib = Prelude::standard().unwrap();
    let mut output = Vec::new();
    lib.run_selected(
        "say 1\nsay (args::get())".into(),
        None,
        false,
        true,
        |target| {
            let RunTarget::Registers(script) = target else {
                panic!("expected argument support")
            };
            script.run_with_args(&mut output, 20, Host::Preview, &["--x".into()])?;
            Ok(Vec::new())
        },
    )
    .unwrap();
    assert_eq!(output, b"1\n[--x]\n");
}

#[test]
fn the_application_owns_the_diagnostic_even_for_a_first_class_operation() {
    for text in [
        "my read = std::time::clock::now\nsay ((read()).epoch_nanos)",
        "my invoke f = f()\nsay ((invoke std::time::clock::now).epoch_nanos)",
    ] {
        assert_eq!(same_host(text, Host::Preview, &[]), b"");
        let (_, error) = run_host(text, Host::Preview, &[]);
        let Err(ScriptError::Runtime(RunError::Abort(message))) = error else {
            panic!("{error:?}")
        };
        assert!(
            message.contains("std::time::clock") && message.contains("^^\n"),
            "{message}"
        );
    }
}

#[test]
fn shadowing_and_replaying_an_argument_request_do_not_invoke_the_host() {
    let local = "act args:\n    our get: () -> int\nsay (catch args::get(): args::get(), k -> 3)";
    assert_eq!(same_host(local, Host::Native, &[]), b"3\n");
    let twice = r#"my run (x: [args] _) = catch x:
    args::get(), k -> k ["first"] + k ["second"]
    y -> y
say (run (args::get()))"#;
    assert_eq!(
        same_host(twice, Host::Preview, &["outer".into()]),
        b"[first, second]\n"
    );
}

fn path(p: &std::path::Path) -> String {
    format!("my p = std::text::path::of_bytes (std::text::str::to_bytes {p:?})\n")
}

#[test]
fn a_file_request_can_resume_twice_or_return_a_typed_error_without_io() {
    let p = path(std::path::Path::new("virtual"));
    let both = r#"my both(x: [_] _) = catch x:
    std::io::file::file::load path, k -> k (result::ok "x") + k (result::ok path.show)
    v -> v
say (both (std::io::file::read_text p))"#;
    assert_eq!(
        same_host(&format!("{p}{both}"), Host::Preview, &[]),
        b"xvirtual\n"
    );
    let error = r#"my v = std::io::file::io_err::wrap:
    catch std::io::file::read_text p:
        std::io::file::file::load path, k -> k (result::err (std::io::file::io_err::not_found path))
        value -> value
say: case v:
    result::err err -> case err:
        std::io::file::io_err::not_found path -> path.show
        _ -> "other"
    result::ok _ -> "success""#;
    assert_eq!(
        same_host(&format!("{p}{error}"), Host::Preview, &[]),
        b"virtual\n"
    );
    let load = format!("{p}say 1\nsay (std::io::file::read_text p)");
    assert_eq!(same_host(&load, Host::Preview, &[]), b"1\n");
    assert!(
        matches!(run_host(&load, Host::Preview, &[]).1, Err(ScriptError::Runtime(RunError::Abort(m))) if m.contains("std::io::file::file") && m.contains("application occurs here"))
    );
}

#[test]
fn metadata_in_a_resumption_keeps_the_bundled_enum_owner() {
    let mock = r#"enum file_kind = file | dir
my p = std::text::path::of_bytes (std::text::str::to_bytes "virtual")
my t = std::time::instant { epoch_nanos: 42 }
my f = catch std::io::file::meta p:
    std::io::file::file::meta path, k ->
        k (std::io::file::file_meta {
            kind: std::io::file::file_kind::dir,
            size: 5, readonly: true,
            modified: just t,
        })
    value -> value
say (f.kind.debug, f.size, f.readonly)
say: case f.modified:
    opt::just time -> time.epoch_nanos
    opt::nil -> 0"#;
    assert_eq!(
        same_host(mock, Host::Preview, &[]),
        b"(file_kind::dir, 5, true)\n42\n"
    );
}

#[cfg(not(target_family = "wasm"))]
mod native {
    use super::*;
    use std::fs;

    #[test]
    fn terminal_error_paths_keep_quoting_tags_and_failure_order() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("missing 猫.txt");
        let p = path(&file);
        let code = format!(
            "{p}say (std::io::file::file::load p)\nsay (std::io::file::file::load p).debug\nsay (std::io::file::read_text p)\nsay 2"
        );
        let expected = format!(
            "err(not_found {file:?})\nresult::err(std::io::file::io_err::not_found {file:?})\n"
        );
        assert_eq!(same_host(&code, Host::Native, &[]), expected.as_bytes());
        assert!(
            matches!(run_host(&code,Host::Native,&[]).1, Err(ScriptError::Runtime(RunError::Abort(m))) if &*m=="unhandled std::io::file::io_err::not_found")
        );
        assert!(!file.exists());
    }

    #[test]
    fn a_forwarded_chunk_reads_once_and_returns_the_utf8_byte_position() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("例.txt");
        fs::write(&file, "猫\n").unwrap();
        let p = path(&file);
        let code = r#"my run(x: [_] _) = catch x:
    std::io::file::file::read_chunk (path, 1, 1), k -> k (result::ok ("mock", 2))
    value -> value
say: run: std::io::file::read_chunk p 0 1
say: run: std::io::file::read_chunk p 1 1
say ((std::io::file::meta p).size, std::io::file::is_file p, std::io::file::is_dir p)"#;
        assert_eq!(
            same_host(&format!("{p}{code}"), Host::Native, &[]),
            "(猫, 3)\n(mock, 2)\n(4, true, false)\n".as_bytes()
        );
    }

    #[test]
    fn whole_file_range_and_immediate_writes_survive_abort_in_order() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("edit");
        fs::write(&file, "before").unwrap();
        let p = path(&file);
        let code = r#"my (before,r) = std::io::file::read_at p (2..<5)
for x in r: say x
my _ = std::io::file::write_at p r (before + "!")
say (std::io::file::read_text p)
builtin::abort "stop""#;
        let (out, answer) = run_host(&format!("{p}{code}"), Host::Native, &[]);
        assert!(matches!(answer,Err(ScriptError::Runtime(RunError::Abort(m))) if &*m=="stop"));
        assert_eq!(out, b"2\n3\n4\nbefore!\n");
        assert_eq!(fs::read(&file).unwrap(), b"before!");
    }

    #[test]
    fn shots_share_the_buffer_but_only_success_flushes_it() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("buffer");
        fs::write(&file, "start").unwrap();
        let p = path(&file);
        let code = r#"pub act split:
    pub pick: () -> str
my pair (x: [_] _) = catch x:
    split::pick(), k -> (k "a", k "b")
    v -> (v,v)
my _ = std::io::file::file::ambient_touch p
my out = pair:
    my suffix = split::pick()
    my s = std::io::file::file::ambient_get p
    std::io::file::file::ambient_set (p,s + suffix)
    std::io::file::file::ambient_get p
say out"#;
        let (out, answer) = run_host(
            &format!("{p}{code}\nbuiltin::abort \"stop\""),
            Host::Native,
            &[],
        );
        assert_eq!(out, b"(starta, startab)\n");
        assert!(matches!(answer,Err(ScriptError::Runtime(RunError::Abort(m))) if &*m=="stop"));
        assert_eq!(fs::read(&file).unwrap(), b"start");
        let (out, result) = run_host(&format!("{p}{code}"), Host::Native, &[]);
        result.unwrap();
        assert_eq!(out, b"(starta, startab)\n");
        assert_eq!(fs::read(&file).unwrap(), b"startab");
    }

    #[test]
    fn file_folds_run_the_grouped_and_streaming_examples() {
        std::thread::Builder::new()
            .stack_size(32 << 20)
            .spawn(check_file_examples)
            .unwrap()
            .join()
            .unwrap();
    }

    fn check_file_examples() {
        let fixture = |file: &str| {
            std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../examples")
                .join(file)
                .to_str()
                .unwrap()
                .to_owned()
        };
        let grouped = same_host(
            include_str!("../../../../examples/16_grouped_file.yu"),
            Host::Native,
            &[fixture("grouped-input.csv")],
        );
        assert!(!grouped.is_empty());
        let fit = same_host(
            include_str!("../../../../examples/21_streaming_fit.yu"),
            Host::Native,
            &[fixture("fit-train.csv"), fixture("fit-test.csv")],
        );
        assert!(fit.starts_with(b"linear "), "{fit:?}");
        assert!(fit.windows(11).any(|s| s == b"TN FP FN TP"));
    }

    #[test]
    fn parser_captures_span_file_blocks_and_restart_for_each_file() {
        let dir = tempfile::tempdir().unwrap();
        let paths = ["requests", "empty", "last"].map(|name| dir.path().join(name));
        // The first byte of 猫 would end the first block. The CR LF after
        // the number must be accounted for by the final capture.
        let mut log = "x".repeat(65535 - "GET /api/".len() - 1) + "\n";
        log.push_str("GET /api/猫 took 9 ms\r\nGET /api/slow took bad ms\n");
        log.push_str("GET /api/extra took 40 ms extra\nPOST /api/a took 25 ms\n");
        log.push_str("GET /api/tie took 9 ms\nGET /api/end took 2 ms");
        fs::write(&paths[0], log).unwrap();
        fs::write(&paths[1], "").unwrap();
        fs::write(&paths[2], "GET /api/start_2 took 0 ms\n").unwrap();
        let args = paths.map(|p| p.to_str().unwrap().to_owned());
        let output = same_host(
            include_str!("../../../../examples/config-file-text/slowest.yu"),
            Host::Native,
            &args,
        );
        let [first, empty, last] = args;
        assert_eq!(
            String::from_utf8(output).unwrap(),
            format!(
                "{first}  requests=3 total=20ms peak=9ms /api/猫\n\
                 {empty}  no samples\n\
                 {last}  requests=1 total=0ms peak=0ms /api/start_2\n"
            )
        );
    }

    #[test]
    fn delimited_file_keeps_the_tail_including_further_pipes() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("error log.txt");
        // Cross a file block in the first field. Include a malformed
        // line, CRLF and a final record with no line ending.
        let data = "x".repeat(65535)
            + "猫|INFO|ERROR|ignored\nbad row\n10:01|ERROR|東京|注文失敗\r\n10:03|ERROR|再試行";
        fs::write(&file, data).unwrap();
        let name = file.to_str().unwrap().to_owned();
        let output = same_host(
            include_str!("../../../../examples/config-file-text/errors.yu"),
            Host::Native,
            std::slice::from_ref(&name),
        );
        assert_eq!(
            String::from_utf8(output).unwrap(),
            format!("10:01  東京|注文失敗\n10:03  再試行\n{name}  errors=2\n")
        );
    }

    #[test]
    fn long_lines_multi_byte_boundaries_and_partial_failures_match() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("rows");
        let p = path(&file);
        let code = format!(
            "{p}say: std::io::file::fold_lines p 0: \\n line ->\n    say line.len\n    n + 1"
        );
        fs::write(&file, format!("{}猫\r\nb\n", "x".repeat(3 * 65536 - 1))).unwrap();
        let out = same_host(&code, Host::Native, &[]);
        assert!(out.ends_with(b"2\n0\n3\n"), "{out:?}");
        fs::write(&file, b"first\nsecond\n\xff").unwrap();
        assert_eq!(same_host(&code, Host::Native, &[]), b"6\n7\n");
        fs::write(&file, b"").unwrap();
        assert_eq!(same_host(&code, Host::Native, &[]), b"0\n1\n");
    }
}

#[test]
fn already_open_reference_globs_share_the_installed_definition() {
    let body = "my $n = 2\n&n = $n + 1\nsay: $n";
    for path in ["std::prelude", "std::control::var"] {
        let code = format!("use {path}::*\n{body}");
        assert_eq!(same_host(&code, Host::Preview, &[]), b"3\n");
        assert!(matches!(
            Prelude::standard()
                .unwrap()
                .compile_cps_program_at(code.into(), None),
            Err(yu_core::effect::nominal::syntax::script::cps::Error::OutsideSubset(_))
        ));
    }
    let code = "use std::control::var::*\nuse std::prelude::*\nsay: {my $x = 0; for i in 0..<8: &x = $x+i; $x}";
    assert_eq!(same_host(code, Host::Preview, &[]), b"28\n");
}

#[test]
fn transitive_reads_of_later_values_fail_before_any_output() {
    for bad in [
        r#"my read() = later
my indirect() = read()
say "prefix"
say: indirect()
my later = 1+2"#,
        r#"my read() = xs[0]
say: read()
my xs = [1,2]"#,
    ] {
        let (bytes, result) = run_host(bad, Host::Preview, &[]);
        assert!(bytes.is_empty());
        assert!(matches!(result, Err(ScriptError::Compile(_))));
        let mut old = Vec::new();
        let expected = Prelude::standard()
            .unwrap()
            .run_at(bad.into(), None, &mut old, 1000, Host::Preview, &[])
            .map(drop);
        assert_eq!(format!("{result:?}"), format!("{expected:?}"));
        assert!(old.is_empty());
    }
    assert_eq!(
        same_host(
            r#"my read() = later
my indirect() = read()
my later = 1+2
say: indirect()"#,
            Host::Preview,
            &[]
        ),
        b"3\n"
    );
    assert_eq!(
        same_host(
            r#"my read() = xs[0]
my xs = [1,2]
say: read()"#,
            Host::Preview,
            &[]
        ),
        b"1\n"
    );
}
