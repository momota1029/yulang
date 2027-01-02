#![cfg(feature = "syntax")]
//! The documentation command checks the same module graph as the normal CLI.
use serde_json::Value;
use std::{
    fs,
    process::{Command, Output},
};
use tempfile::{TempDir, tempdir};

fn project(text: &str) -> TempDir {
    let dir = tempdir().unwrap();
    fs::write(dir.path().join("main.yu"), text).unwrap();
    dir
}

fn doc(dir: &TempDir, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_yuami"))
        .current_dir(dir.path())
        .arg("doc")
        .args(args)
        .output()
        .unwrap()
}

fn index(dir: &TempDir, args: &[&str]) -> Vec<Value> {
    let out = doc(dir, args);
    assert!(out.status.success(), "{out:?}");
    serde_json::from_slice(&out.stdout).unwrap()
}

#[test]
fn associates_types_with_destructured_bindings_methods_and_modules() {
    let dir = project(
        "-- 最初の値\npub first = std::data::list::first\n\
         my private = 2\nour shared = \"yes\"\n\
         -- Two values\npub (left, right) = (10, \"abc\")\n\
         pub mod inner:\n    -- 二倍にする。\n    pub twice(n: int) = n + n\n\
         pub type sample with:\n    struct self { x: int }\n    pub p.value = p.x\n",
    );
    let rows = index(&dir, &["--json"]);
    assert_eq!(rows.len(), 7);
    assert_eq!(rows[0]["type"], "list 'a -> opt 'a");
    assert_eq!(rows[0]["doc"], "最初の値");
    for (row, (name, ty)) in rows[1..3].iter().zip([("left", "int"), ("right", "str")]) {
        assert_eq!(row["name"], name);
        assert_eq!(row["doc"], "Two values");
        assert_eq!(row["type"], ty);
    }
    assert_eq!(rows[3]["header"], "pub mod inner");
    assert_eq!(rows[4]["module"], "inner::");
    assert_eq!(rows[4]["doc"], "二倍にする。");
    assert_eq!(rows[4]["type"], "int -> int");
    assert_eq!(rows[5]["name"], "sample");
    assert!(rows[5].get("type").is_none());
    assert_eq!(rows[6]["owner"], "sample");
    assert_eq!(rows[6]["type"], "sample -> int");
    let all = index(&dir, &["main.yu", "--json", "--private"]);
    assert_eq!(all[1]["name"], "private");
    assert!(all[1].get("type").is_none());
    assert_eq!(all[2]["type"], "str");
}

#[test]
fn follows_the_checked_files_and_respects_their_visibility() {
    let dir = project("pub mod one;\nmod secret;\npub twice = \"hello\"\n");
    fs::write(
        dir.path().join("one.yu"),
        "-- child\npub twice(n: int) = n + n\n",
    )
    .unwrap();
    fs::write(dir.path().join("secret.yu"), "pub hidden = 7\n").unwrap();
    let rows = index(&dir, &["--json"]);
    assert_eq!(rows.len(), 3);
    assert_eq!(rows[1]["type"], "str");
    assert_eq!(rows[2]["type"], "int -> int");
    assert_eq!(rows[2]["doc"], "child");
    assert_eq!(rows[2]["line"], 2);
    assert_eq!(rows[2]["module"], "one::");
    assert_eq!(rows[2]["file"], "one.yu");
    let out = doc(&dir, &["--private", "--json", "-o", "api.json"]);
    assert!(out.status.success() && out.stdout.is_empty(), "{out:?}");
    let all: Vec<Value> =
        serde_json::from_slice(&fs::read(dir.path().join("api.json")).unwrap()).unwrap();
    assert!(
        all.iter()
            .any(|r| r["module"] == "secret::" && r["name"] == "hidden")
    );
}

#[test]
fn renders_inert_yumark_and_never_runs_the_library() {
    let dir = project(
        r#"---
# <img src=x onerror=alert(1)>
**Careful** with *italics*.

```yuami
say "hi"
```

\danger()
---
pub keep x = x
-- second
pub twice(n: int) = n * 2 -- extra
my danger() = say "ran"
say "this is an effect"
"#,
    );
    let rows = index(&dir, &["--json"]);
    assert_eq!(rows[1]["doc"], "second\nextra");
    let out = doc(&dir, &[]);
    assert!(out.status.success() && out.stdout.is_empty(), "{out:?}");
    let html = fs::read_to_string(dir.path().join("doc/index.html")).unwrap();
    assert!(html.contains("&lt;img src=x onerror=alert(1)&gt;") && !html.contains("<img"));
    assert!(html.contains("<strong>Careful</strong>") && html.contains("<em>italics</em>"));
    assert!(html.contains("<pre><code>\nsay \"hi\"\n</code></pre>"));
    assert!(html.contains("\\danger()"));
    assert!(html.contains("int -&gt; int"));
    assert!(!html.contains("this is an effect"));
}

#[test]
fn errors_leave_the_previous_document_and_source_intact() {
    let dir = project("pub bad = missing_name\n");
    let path = dir.path().join("previous.html");
    fs::write(&path, "old").unwrap();
    assert!(!doc(&dir, &["-o", "previous.html"]).status.success());
    assert_eq!(fs::read_to_string(path).unwrap(), "old");
    let source = dir.path().join("main.yu");
    fs::write(&source, "pub n = 42\n").unwrap();
    for args in [
        &["--std", "main.yu"][..],
        &["--json", "--open"],
        &["--json", "--pdf"],
        &["-o"],
        &["-o", "main.yu"],
        &["--json", "-o", "other.yu"],
    ] {
        assert!(!doc(&dir, args).status.success(), "{args:?}");
    }
    assert_eq!(fs::read_to_string(source).unwrap(), "pub n = 42\n");
    assert!(doc(&dir, &["--help"]).status.success());
}

#[test]
fn standard_companion_types_require_the_defining_module_and_receiver() {
    use yu_core::effect::nominal::syntax::Prelude;
    let lib = Prelude::standard().unwrap();
    let method = |module, owner, name| lib.standard_method_type(module, owner, name).unwrap();

    assert_eq!(
        method("std::data::list", "list", "first").as_deref(),
        Some("list 'a -> opt 'a")
    );
    assert_eq!(
        method("std::text::str", "str", "len").as_deref(),
        Some("str -> int")
    );
    assert_eq!(
        method("std::text::bytes", "bytes", "len").as_deref(),
        Some("std::text::bytes::bytes -> int")
    );
    assert!(method("std::text::bytes", "str", "len").is_none());
    assert!(method("std::text::str", "ref", "len").is_none());
    assert!(method("std::data::result", "list", "map").is_none());
    assert!(method("std::text::str", "str", "index_raw").is_none());
}
