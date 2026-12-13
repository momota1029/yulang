#![cfg(feature = "syntax")]
//! §§2.1–4. One linked declaration order, distinct lexical and export names.
use std::{fs, path::PathBuf, process::Command};
use yu_core::effect::nominal::syntax::{
    Cause, Diagnostic, ModuleError, Prelude,
    script::{RunError, Script},
};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> Vec<String> {
    compile(src)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .run(&mut Vec::new(), 100)
        .unwrap()
}

#[test]
fn case_imports_resolve_at_the_original_arm() {
    let src = "my n=100\nmod m:\n    my n=42\n    pub f x=case x: 1 -> n, _ -> 0\nm::f 1";
    assert_eq!(run(src), ["42"]);
    let src =
        "mod a:\n    pub n=42\nmod b:\n    pub n=10\nuse a::*\nuse b::*\ncase 1: 1 -> n, _ -> 0";
    assert_eq!(
        compile(src).err().unwrap().cause,
        Cause::Ambiguous("n".into())
    );
}

#[test]
fn lexical_parents_and_qualified_exports_are_distinct() {
    for src in [
        "my secret=41\nmod inner:\n    pub get=secret+1\ninner::get",
        "my a=2\nmod m:\n    our f x=x+a\nm::f 40",
        "mod m:\n    pub x=41\n    my x=0\nm::x + 1",
        "mod m:\n    pub mod n:\n        pub x=42\nm::n::x",
        "my a=41\nmod m:\n    pub a=a+1\nm::a",
        "mod m:\n    my a=1\n    pub f x y = a+x+y\nm::f 40 1",
    ] {
        assert_eq!(run(src), ["42"]);
    }
    assert_eq!(
        run("mod geometry:\n    pub origin=(0,0)\ngeometry::origin"),
        ["(0, 0)"]
    );
    for src in [
        "mod m:\n    my x=42\nm::x",
        "mod m:\n    my x=42\nuse m::x\nx",
        "mod m:\n    mod n:\n        pub x=42\nm::n::x",
        "mod m:\n    my f x = missing x\n42",
    ] {
        assert!(
            matches!(compile(src).err().unwrap().cause, Cause::Unknown(_)),
            "{src}"
        );
    }
}

#[test]
fn transitive_initialization_across_modules_uses_the_ordinary_graph() {
    assert_eq!(run("my a=m::f 41\nmod m:\n    pub f x=x+1\na"), ["42"]);
    let src = "my answer=m::f 40\nmod m:\n    pub f x=x+offset\n    my offset=1+1\nanswer";
    assert_eq!(
        compile(src).err().unwrap().cause,
        Cause::BeforeInitialization("offset".into())
    );
    assert_eq!(
        run("mod m:\n    pub f x=x+offset\n    my offset=1+1\nm::f 40"),
        ["42"]
    );
}

#[test]
fn imports_preserve_identity_and_report_ambiguity_at_use() {
    let src = "mod a:\n    pub x=41\nmod b:\n    pub x=12\nuse a::*\nuse b::*\n";
    assert_eq!(run(&format!("{src}my ok=42\nok")), ["42"]);
    assert_eq!(run(&format!("{src}my x=42\nx")), ["42"]);
    assert_eq!(run(&format!("{src}use a::x as other\nother+1")), ["42"]);
    assert_eq!(run(&format!("{src}use a::x\nx+1")), ["42"]);
    assert_eq!(
        compile(&format!("{src}x")).err().unwrap().cause,
        Cause::Ambiguous("x".into())
    );
    assert_eq!(run("mod a:\n    pub x=42\nuse a::*\nuse a::*\nx"), ["42"]);
}

#[test]
fn prelude_constructors_participate_in_globs_after_local_and_explicit_names() {
    let src = "mod names:\n    pub ok=1\n    pub err=2\nuse names::*\n";
    assert_eq!(run(&format!("{src}my answer=42\nanswer")), ["42"]);
    for name in ["ok", "err"] {
        assert_eq!(
            compile(&format!("{src}{name}")).err().unwrap().cause,
            Cause::Ambiguous(name.into())
        );
    }
    assert_eq!(run(&format!("{src}use names::ok\nok")), ["1"]);
    assert_eq!(run(&format!("{src}my err=4\nerr")), ["4"]);
    assert_eq!(run(&format!("{src}names::err")), ["2"]);
    assert_eq!(run(&format!("{src}my fail n=n+1\nfail 41")), ["42"]);
}

#[test]
fn ordinary_execution_skips_test_modules_and_test_execution_runs_both() {
    let lib = Prelude::standard().unwrap();
    let src = "mod test named:\n    my t = say 1\n    my passing = assert true\nmod test:\n    my t = say 2\n    my anon = assert true\n42";
    let mut output = Vec::new();
    assert_eq!(compile(src).unwrap().run(&mut output, 10).unwrap(), ["42"]);
    assert!(output.is_empty());
    let test = lib.compile_at(src.into(), None, true).unwrap();
    assert_eq!(test.run(&mut output, 10).unwrap(), ["42"]);
    assert_eq!(output, b"1\n2\n");
    let failing = "mod test:\n    my bad = assert false\n42";
    assert_eq!(run(failing), ["42"]);
    assert!(
        matches!(lib.compile_at(failing.into(),None,true).unwrap().run(&mut Vec::new(),10),
        Err(RunError::Abort(msg)) if &*msg=="assertion failed")
    );
}

struct Folder(PathBuf);
impl Drop for Folder {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn child_files_load_relative_to_their_parent_and_keep_diagnostic_origins() {
    let dir = std::env::temp_dir().join(format!("yu-module-test-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let file = dir.join("entry.yu");
    let flat = dir.join("helper.yu");
    let nested = dir.join("helper/mod.yu");
    let src = "my secret=41\nmod helper;\nhelper::answer";
    fs::write(&file, src).unwrap();
    let lib = Prelude::standard().unwrap();
    let build = || lib.compile_at(src.into(), Some(&file), false);
    assert!(
        matches!(build().err().unwrap().cause,Cause::ModuleLoad(e) if matches!(*e,ModuleError::Missing(..)))
    );
    fs::create_dir(dir.join("helper")).unwrap();
    fs::write(&flat, "pub answer=secret+1").unwrap();
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_yulang"))
            .args(args)
            .arg(&file)
            .output()
            .unwrap()
    };
    assert_eq!(cli(&["run", "--print-roots"]).stdout, b"run roots [42]\n");
    fs::write(&nested, "pub answer=42").unwrap();
    assert!(
        matches!(build().err().unwrap().cause,Cause::ModuleLoad(e) if matches!(*e,ModuleError::Conflict(..)))
    );
    fs::remove_file(&flat).unwrap();
    assert_eq!(build().unwrap().run(&mut Vec::new(), 10).unwrap(), ["42"]);
    for code in ["pub answer = true+1", "pub answer = missing"] {
        fs::write(&nested, code).unwrap();
        let err = build().err().unwrap();
        assert_eq!(err.source.as_deref(), Some(nested.as_path()));
        let error = cli(&["check"]);
        assert!(!error.status.success());
        assert!(String::from_utf8_lossy(&error.stderr).contains("helper/mod.yu"));
    }
    fs::write(&file, "mod test:\n    my bad=assert false\n42").unwrap();
    assert!(cli(&["run"]).status.success());
    let test = cli(&["test"]);
    assert!(!test.status.success());
    assert!(String::from_utf8_lossy(&test.stderr).contains("assertion failed"));
}
