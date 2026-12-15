#![cfg(feature = "syntax")]
//! Y2 file::read_at preserves the range as a value and reads the whole text.
use yu_core::effect::nominal::syntax::{Prelude, script::Host};

#[test]
fn open_range_payloads_and_host_result_are_shared_with_resumptions() {
    let lib = Prelude::standard().unwrap();
    let src = r#"our read p r = std::io::file::read_at p r
our write p r s = std::io::file::write_at p r s
our raw p r = std::io::file::file::read_at (p,r)"#;
    let (_, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types[0].1.as_deref(),
        Some("std::text::path::path -> range -> [file, std::io::file::io_err] (str, range)")
    );
    assert_eq!(
        types[1].1.as_deref(),
        Some("std::text::path::path -> range -> str -> [file, std::io::file::io_err] ()")
    );
    assert_eq!(
        types[2].1.as_deref(),
        Some("std::text::path::path -> range -> [file] result (str, range) std::io::file::io_err")
    );
    let code = r#"my p = std::text::path::of_bytes (std::text::str::to_bytes "/mock")
my (text,r) = catch std::io::file::read_at p (2..<5):
    std::io::file::file::read_at (path,region), k -> k (result::ok (path.show,region))
    v -> v
my first = sub::sub:
    for x in r: return x
    -1
(text,first)"#;
    for (range, first) in [("2..<5", 2), ("8..", 8), ("3..<3", -1)] {
        let image = lib
            .compile_script(code.replace("2..<5", range).into())
            .unwrap();
        assert_eq!(
            image
                .run_with_host(&mut Vec::new(), 100, Host::Unsupported)
                .unwrap(),
            [format!(r#"("/mock", {first})"#)]
        );
    }
    assert!(
        lib.compile_script(code.replace("path.show,region", "path.show,42").into())
            .is_err()
    );
}

#[cfg(not(target_arch = "wasm32"))]
#[test]
fn read_preserves_half_open_bounds_and_write_replaces_all_text() {
    use std::fs;
    let path = std::env::temp_dir().join(format!("yu-at-{}.txt", std::process::id()));
    fs::write(&path, "start").unwrap();
    let src = format!(
        r#"my p = std::text::path::of_bytes (std::text::str::to_bytes {path:?})
my (before,r) = std::io::file::read_at p (2..<5)
for x in r: say x
my _ = std::io::file::write_at p r "next"
(before,std::io::file::read_text p)"#
    );
    let lib = Prelude::standard().unwrap();
    let image = lib.compile_script(src.into()).unwrap();
    let mut out = Vec::new();
    assert_eq!(
        image.run(&mut out, 100).unwrap(),
        [String::from("()"), String::from(r#"("start", "next")"#)]
    );
    assert_eq!(out, b"2\n3\n4\n");
    assert_eq!(fs::read_to_string(&path).unwrap(), "next");
    fs::remove_file(path).unwrap();
}

#[test]
fn mock_write_at_checks_the_packet_and_the_unit_result() {
    let lib = Prelude::standard().unwrap();
    let src = r#"my p=std::text::path::of_bytes (std::text::str::to_bytes "/mock")
catch std::io::file::write_at p (2..<5) "demo":
    std::io::file::file::write_at (path,region,text),k ->
        k (result::ok ())
        path.show + text
    v -> """#;
    let image = lib.compile_script(src.into()).unwrap();
    assert_eq!(
        image
            .run_with_host(&mut Vec::new(), 100, Host::Unsupported)
            .unwrap(),
        [r#""/mockdemo""#]
    );
    for bad in [
        src.replace("result::ok ()", "result::ok 3"),
        src.replace("(2..<5)", "2"),
    ] {
        assert!(lib.compile_script(bad.into()).is_err());
    }
}
