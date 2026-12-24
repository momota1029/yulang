//! §2.6. The same starting scope is used for direct imports, aliases,
//! groups and reexports. The destination scope does not change.
use super::*;

#[test]
fn an_explicit_root_bypasses_a_nearer_module_but_a_bare_import_keeps_it() {
    let source = r#"mod inner:
    our value = 12
    pub second = 14
mod other:
    mod inner:
        pub value = 1
        pub second = 2
    use inner::value as nearby
    use band::inner::{value as original, second as extra}
    pub use band::inner::value as answer
    pub pair = (original, nearby, extra)
(other::pair, other::answer)"#;
    assert_eq!(run(source), ["((12, 1, 14), 12)"]);
    let glob = r#"mod inner:
    our value = 12
mod other:
    mod inner:
        pub value = 1
    use band::inner::*
    pub answer = value
other::answer"#;
    assert_eq!(run(glob), ["12"]);
}

#[test]
fn missing_or_private_items_are_not_retried_in_a_nearer_scope() {
    for (root, problem) in [
        ("", "inner"),
        ("mod inner:\n    my value = 12\n", "value"),
        ("mod inner:\n    pub other = 12\n", "value"),
    ] {
        let source = format!(
            "{root}mod other:
    mod inner:
        pub value = 1
    use band::inner::value
    pub answer = value
other::answer"
        );
        let err = compile(&source).err().unwrap();
        assert_eq!(err.cause, Cause::Unknown(problem.into()));
    }
    let private = r#"my value = 9
mod other:
    our value = 5
    use band::value as root
    pub read = root
other::read"#;
    assert_eq!(
        compile(private).err().unwrap().cause,
        Cause::Unknown("value".into())
    );
}

#[test]
fn a_file_module_and_its_descendants_keep_the_entry_root() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.yu");
    let src = r#"our number = 23
mod inner:
    our value = 42
use mod child::read
read ()"#;
    fs::write(&entry, src).unwrap();
    fs::write(
        dir.path().join("child.yu"),
        r#"mod inner:
    pub value = 99
mod nested:
    use band::number as root
    use band::inner::value as absolute
    use inner::value as local
    our read () = (absolute, local, root)
pub read () = nested::read ()"#,
    )
    .unwrap();
    let script = Prelude::standard()
        .unwrap()
        .compile_at(src.into(), Some(&entry), false)
        .unwrap();
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["(42, 99, 23)"]);
}
