#![cfg(feature = "syntax")]
//! §5.7 and §8.5. The provider only runs after the outermost delimiter.
use std::fs;
use yu_core::effect::nominal::syntax::{
    Cause, Prelude,
    script::{Host, RunError},
};

const PATH: &str = r#"my p = std::text::path::of_bytes (std::text::str::to_bytes "/mock")
"#;

#[test]
fn declarations_and_helpers_distinguish_returning_from_throwing() {
    let src = r#"our load p = std::io::file::file::load p
our store p x = std::io::file::file::store (p, x)
our read p = std::io::file::read_text p
our write p x = std::io::file::write_text p x
our edit p f = std::io::file::text_with p f
our map r f = case r: result::ok x -> result::ok (f x), result::err e -> result::err e"#;
    let lib = Prelude::standard().unwrap();
    let (_, types) = lib.inspect_script(src.into()).unwrap();
    let actual: Vec<_> = types.iter().map(|(_, t)| t.as_deref().unwrap()).collect();
    assert_eq!(
        actual,
        [
            "std::text::path::path -> [file] result str std::io::file::io_err",
            "std::text::path::path -> str -> [file] result () std::io::file::io_err",
            "std::text::path::path -> [file, std::io::file::io_err] str",
            "std::text::path::path -> str -> [file, std::io::file::io_err] ()",
            "std::text::path::path -> (str -> ['e] ('a, str)) -> ['e, file, std::io::file::io_err] 'a",
            "result 'a 'b -> ('a -> ['e] 'c) -> ['e] result 'c 'b",
        ]
    );
    for bad in [
        "our bad p = std::io::file::file::store (p, 2)",
        "our bad() = std::io::file::read_text 1",
    ] {
        assert!(matches!(
            lib.compile_script(bad.into()).err().unwrap().cause,
            Cause::InconsistentTypes
        ));
    }
}

#[test]
fn the_continuation_accepts_the_declared_result_on_each_shot() {
    let lib = Prelude::standard().unwrap();
    let src = r#"my both(x: [_] _) = catch x:
    std::io::file::file::load path, k -> k (result::ok "x") + k (result::ok path.show)
    v -> v
both (std::io::file::read_text p)"#;
    let code = lib.compile_script(format!("{PATH}{src}").into()).unwrap();
    assert_eq!(
        code.run_with_host(&mut Vec::new(), 100, Host::Unsupported)
            .unwrap(),
        [r#""x/mock""#]
    );
    for wrong in ["result::ok 42", "result::err 1", r#""bare""#] {
        let bad = format!(
            "{PATH}catch std::io::file::read_text p:\n    std::io::file::file::load path, k -> k ({wrong})\n    v -> v"
        );
        assert!(lib.compile_script(bad.into()).is_err());
    }
    let bad = format!(
        "{PATH}catch std::io::file::write_text p \"text\":\n    std::io::file::file::store packet, k -> k (result::ok 1)\n    v -> v"
    );
    assert!(lib.compile_script(bad.into()).is_err());
}

#[test]
fn qualified_error_values_and_wrap_keep_the_mock_path() {
    let src = r#"my v=std::io::file::io_err::wrap:
    catch std::io::file::read_text p:
        std::io::file::file::load path, k -> k (result::err (std::io::file::io_err::not_found path))
        v -> v
case v:
    result::err err -> case err:
        std::io::file::io_err::not_found path -> path.show
        _ -> "other"
    result::ok _ -> "success""#;
    let code = Prelude::standard()
        .unwrap()
        .compile_script(format!("{PATH}{src}").into())
        .unwrap();
    assert_eq!(
        code.run_with_host(&mut Vec::new(), 100, Host::Unsupported)
            .unwrap(),
        [r#""/mock""#]
    );
}

#[test]
fn a_nonreturning_edit_does_not_store_or_destructure_the_result() {
    let src = r#"error edit_err:
    abort
my run(backing, x: [_] _) = catch x:
    std::io::file::file::load path, k -> run backing: k (result::ok backing)
    std::io::file::file::store (path, text), k -> run text: k (result::ok ())
    value -> (value, backing)
run "start": edit_err::wrap:
    std::io::file::text_with p: \text0 -> edit_err::abort.throw"#;
    let code = Prelude::standard()
        .unwrap()
        .compile_script(format!("{PATH}{src}").into())
        .unwrap();
    assert_eq!(
        code.run_with_host(&mut Vec::new(), 100, Host::Unsupported)
            .unwrap(),
        [r#"(result::err edit_err::abort, "start")"#]
    );
}

#[test]
fn native_io_runs_only_at_execution_with_a_provider() {
    struct Folder(std::path::PathBuf);
    impl Drop for Folder {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }
    let dir = std::env::temp_dir().join(format!("yu-file-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let folder = Folder(dir);
    let file = folder.0.join("例.txt");
    let lib = Prelude::standard().unwrap();
    let src = format!(
        r#"my path = std::text::path::of_bytes (std::text::str::to_bytes {file:?})
my written = std::io::file::write_text path "before"
my old = std::io::file::text_with path: \s -> (s, s + "!")
(old, std::io::file::read_text path)"#
    );
    let code = lib.compile_script(src.into()).unwrap();
    assert!(!file.exists());
    assert!(
        matches!(code.run_with_host(&mut Vec::new(),100,Host::Unsupported),
        Err(RunError::Abort(msg)) if msg.contains("host capability std::io::file::file"))
    );
    assert!(!file.exists());
    assert_eq!(
        code.run(&mut Vec::new(), 100).unwrap(),
        [r#"("before", "before!")"#]
    );
    assert_eq!(fs::read_to_string(file).unwrap(), "before!");
    let invalid = r#"my invalid = std::text::path::of_bytes (std::text::str::to_bytes "bad\0path")
my v=std::io::file::io_err::wrap: std::io::file::read_text invalid
case v:
    result::err err -> case err:
        std::io::file::io_err::invalid_path _ -> true
        _ -> false
    result::ok _ -> false"#;
    assert_eq!(
        lib.compile_script(invalid.into())
            .unwrap()
            .run(&mut Vec::new(), 100)
            .unwrap(),
        ["true"]
    );
}

#[test]
fn a_local_file_act_does_not_gain_host_access() {
    let src = r#"act file:
    our load: () -> str
our read p = std::io::file::read_text p
our local() = file::load ()"#;
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types[0].1.as_deref(),
        Some("std::text::path::path -> [std::io::file::file, std::io::file::io_err] str")
    );
    assert_eq!(types[1].1.as_deref(), Some("() -> [file] str"));
    let src = r#"act file:
    our load: str -> str
our read p = std::io::file::read_text p
file::load "user""#;
    assert!(matches!(
        Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap()
            .cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn metadata_projections_and_qualified_patterns_keep_the_file_row() {
    let src = r#"our metadata p = std::io::file::meta p
our size p = (std::io::file::file::meta p).size
our exists p = std::io::file::exists p
our file p = case (std::io::file::meta p).kind:
    std::io::file::file_kind::file -> true
    _ -> false
our modified p = case (std::io::file::meta p).modified:
    std::data::opt::opt::just t -> t.epoch_nanos > 0
    std::data::opt::opt::nil -> false"#;
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    let actual: Vec<_> = types.iter().map(|(_, t)| t.as_deref().unwrap()).collect();
    assert_eq!(
        actual,
        [
            "std::text::path::path -> [file] std::io::file::file_meta",
            "std::text::path::path -> [file] int",
            "std::text::path::path -> [file] bool",
            "std::text::path::path -> [file] bool",
            "std::text::path::path -> [file] bool",
        ]
    );
}

#[test]
fn metadata_mock_keeps_nominal_identity_and_needs_no_host() {
    let src = r#"enum file_kind = file | dir
my p=std::text::path::of_bytes (std::text::str::to_bytes "/mock")
my t = std::time::instant {epoch_nanos:42}
my f=catch std::io::file::meta p:
    std::io::file::file::meta path, k ->
        k (std::io::file::file_meta {
            kind: std::io::file::file_kind::dir,
            size: 5, readonly: true,
            modified: just t,
        })
    value -> value
(f.kind, f.size, f.readonly, f.modified)"#;
    let lib = Prelude::standard().unwrap();
    let script = lib.compile_script(src.into()).unwrap();
    assert_eq!(
        script
            .run_with_host(&mut Vec::new(), 100, Host::Unsupported)
            .unwrap(),
        ["(file_kind::dir, 5, true, opt::just(instant { epoch_nanos: 42 }))"]
    );
    for (from, to) in [
        ("std::io::file::file_kind::dir", "file_kind::dir"),
        ("just t", "just 42"),
        ("size: 5", "size: false"),
    ] {
        let bad = src.replace(from, to);
        assert_eq!(
            lib.compile_script(bad.into()).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{to}"
        );
    }
}

#[test]
fn metadata_queries_a_live_path_only_with_the_native_provider() {
    struct Folder(std::path::PathBuf);
    impl Drop for Folder {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap()
        }
    }
    let root = std::env::temp_dir().join(format!("yu-meta-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let folder = Folder(root);
    let file = folder.0.join("a.txt");
    let src = format!(
        r#"my p=std::text::path::of_bytes (std::text::str::to_bytes {file:?})
my m=std::io::file::meta p
(m.kind,m.size,std::io::file::exists p,std::io::file::is_file p,std::io::file::is_dir p,std::io::file::file::load p)"#
    );
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap();
    assert!(
        matches!(script.run_with_host(&mut Vec::new(),100,Host::Unsupported),Err(RunError::Abort(e)) if e.contains("std::io::file::file"))
    );
    assert_eq!(
        script.run(&mut Vec::new(), 100).unwrap(),
        [format!(
            "(file_kind::missing, 0, false, false, false, result::err(std::io::file::io_err::not_found {file:?}))"
        )]
    );
    fs::write(&file, "hello").unwrap();
    assert_eq!(
        script.run(&mut Vec::new(), 100).unwrap(),
        [r#"(file_kind::file, 5, true, true, false, result::ok "hello")"#]
    );
}
