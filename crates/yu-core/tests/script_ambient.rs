#![cfg(feature = "syntax")]
//! The terminal file state belongs to one execution, outside captured frames.
use yu_core::effect::nominal::syntax::{
    Cause, Prelude,
    script::{Host, RunError},
};

const PATH: &str = r#"my p = std::text::path::of_bytes (std::text::str::to_bytes "/mock")
"#;
const EDIT: &str = r#"my _ = std::io::file::file::ambient_touch p
my s = std::io::file::file::ambient_get p
my _ = std::io::file::file::ambient_set (p,s + "!")
"#;

#[test]
fn ambient_operations_infer_open_signatures_before_execution() {
    let source = r#"our touch p = std::io::file::file::ambient_touch p
our read p = std::io::file::file::ambient_get p
our write p s = std::io::file::file::ambient_set (p,s)"#;
    let lib = Prelude::standard().unwrap();
    let (_, types) = lib.inspect_script(source.into()).unwrap();
    let actual: Vec<_> = types.iter().map(|(_, t)| t.as_deref().unwrap()).collect();
    assert_eq!(
        actual,
        [
            "std::text::path::path -> [file] result () std::io::file::io_err",
            "std::text::path::path -> [file] str",
            "std::text::path::path -> str -> [file] ()"
        ]
    );
    assert!(matches!(
        lib.compile_script("our bad p = std::io::file::file::ambient_set (p,2)".into())
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    ));
}

#[test]
fn mocks_resume_with_the_declared_types_without_a_provider() {
    let mock = r#"my mock backing (x: [_] _) = catch x:
    std::io::file::file::ambient_touch path, k -> mock backing: k (result::ok ())
    std::io::file::file::ambient_get path, k -> mock backing: k backing
    std::io::file::file::ambient_set (path, text), k -> mock text: k ()
    value -> (value,backing)
mock "first":
    my _ = std::io::file::file::ambient_touch p
    my s = std::io::file::file::ambient_get p
    std::io::file::file::ambient_set (p,s + "!")
    std::io::file::file::ambient_get p"#;
    let lib = Prelude::standard().unwrap();
    let source = format!("{PATH}{mock}");
    let image = lib.compile_script(source.clone().into()).unwrap();
    assert_eq!(
        image
            .run_with_host(&mut Vec::new(), 100, Host::Unsupported)
            .unwrap(),
        [r#"("first!", "first!")"#]
    );
    for (good, bad) in [
        ("result::ok ()", "result::ok 1"),
        (": k backing", ": k 1"),
        (": k ()", ": k 1"),
    ] {
        assert!(matches!(
            lib.compile_script(source.replace(good, bad).into())
                .err()
                .unwrap()
                .cause,
            Cause::InconsistentTypes
        ));
    }
    for call in ["ambient_touch p", "ambient_get p", r#"ambient_set (p,"x")"#] {
        let image = lib
            .compile_script(format!("{PATH}std::io::file::file::{call}").into())
            .unwrap();
        assert!(
            matches!(image.run_with_host(&mut Vec::new(),100,Host::Unsupported),Err(RunError::Abort(m)) if m.contains("yulang.unsupported-host-capability")&&m.contains("std::io::file::file"))
        );
    }
}

#[cfg(not(target_arch = "wasm32"))]
#[test]
fn terminal_buffers_are_shared_across_shots_and_flushed_only_on_success() {
    use std::fs;
    struct Folder(std::path::PathBuf);
    impl Drop for Folder {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let directory = std::env::temp_dir().join(format!("yu-ambient-{}", std::process::id()));
    fs::create_dir(&directory).unwrap();
    let folder = Folder(directory);
    let file = folder.0.join("名前.txt");
    let path = PATH.replace("\"/mock\"", &format!("{file:?}"));
    let lib = Prelude::standard().unwrap();
    let run = |s: &str| {
        lib.compile_script(format!("{path}{s}").into())
            .unwrap()
            .run(&mut Vec::new(), 100)
    };
    let missing = run("std::io::file::file::ambient_touch p").unwrap();
    assert!(missing[0].contains("io_err::not_found"));
    for (op, args) in [("ambient_get", "p"), ("ambient_set", r#"(p,"x")"#)] {
        assert!(
            matches!(run(&format!("std::io::file::file::{op} {args}")),Err(RunError::Abort(m)) if m.contains("yulang.host-io-error") && m.contains(op) && m.contains("(not_found)"))
        );
    }
    assert!(!file.exists());
    fs::write(&file, "start").unwrap();
    assert!(matches!(
        run(&format!("{EDIT}builtin::abort \"stop\"")),
        Err(RunError::Abort(_))
    ));
    assert_eq!(fs::read_to_string(&file).unwrap(), "start");
    let image = lib
        .compile_script(
            format!(
                "{path}{EDIT}(s,std::io::file::read_text p,std::io::file::file::ambient_get p)"
            )
            .into(),
        )
        .unwrap();
    for initial in ["start", "reset"] {
        fs::write(&file, initial).unwrap();
        assert_eq!(
            image.run(&mut Vec::new(), 100).unwrap(),
            [format!(r#"("{initial}", "{initial}", "{initial}!")"#)]
        );
        assert_eq!(fs::read_to_string(&file).unwrap(), format!("{initial}!"));
    }
    let shots = r#"pub act split:
    pub pick: () -> str
my pair (x: [_] _) = catch x:
    split::pick(), k -> (k "a", k "b")
    v -> (v,v)
pair:
    my suffix = split::pick()
    my s = std::io::file::file::ambient_get p
    std::io::file::file::ambient_set (p,s + suffix)
    std::io::file::file::ambient_get p"#;
    assert_eq!(run(shots).unwrap(), [r#"("reset!a", "reset!ab")"#]);
    assert_eq!(fs::read_to_string(file).unwrap(), "reset!ab");
}

#[test]
fn text_keeps_the_file_row_and_read_exits_before_writeback() {
    let lib = Prelude::standard().unwrap();
    let (_, types) = lib
        .inspect_script("pub doc x = std::io::file::text x".into())
        .unwrap();
    assert_eq!(
        types[0].1.as_deref(),
        Some("std::text::path::path -> [file, std::io::file::io_err] ref '[file] str")
    );
    let edit = r#"my edit() = (\&text ->
    my before = $text
    &text = before + "!"
    (before, $text)
) (std::io::file::text p)
my mock backing writes (x: [_] _) = catch x:
    std::io::file::file::ambient_touch path, k -> mock backing writes: k (result::ok ())
    std::io::file::file::ambient_get path, k -> mock backing writes: k backing
    std::io::file::file::ambient_set (path, text), k -> mock text (writes + 1): k ()
    value -> (value, backing, writes)
mock "start" 0: edit()"#;
    let image = lib.compile_script(format!("{PATH}{edit}").into()).unwrap();
    assert_eq!(
        image
            .run_with_host(&mut Vec::new(), 1000, Host::Unsupported)
            .unwrap(),
        [r#"(("start", "start!"), "start!", 1)"#]
    );
}
