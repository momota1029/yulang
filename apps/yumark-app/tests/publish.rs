#![cfg(not(target_family = "wasm"))]
//! File and argument handling shared by the installed CLI and the host.
use std::{fs, path::Path, process::Command};

fn app(dir: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_yumark-app"));
    cmd.current_dir(dir).env_clear().env("PATH", dir);
    cmd
}

#[test]
fn help_can_be_piped_to_a_reader_that_stops_early() {
    let empty = tempfile::tempdir().unwrap();
    for mode in ["web", "paper"] {
        let (reader, writer) = std::io::pipe().unwrap();
        drop(reader);
        let output = app(empty.path())
            .args([mode, "--help"])
            .stdout(writer)
            .output()
            .unwrap();
        assert!(
            output.status.success() && output.stderr.is_empty(),
            "{output:?}"
        );
    }
}

#[test]
fn help_and_finite_pages_need_no_wasm_compiler_or_fonts() {
    let empty = tempfile::tempdir().unwrap();
    let dir = empty.path();
    for mode in ["paper", "web"] {
        let help = app(dir).args([mode, "--help"]).output().unwrap();
        assert!(help.status.success());
        let help = String::from_utf8(help.stdout).unwrap();
        assert!(help.contains(&format!("yulang {mode}")));
        assert_eq!(help.contains("--lazy-data"), mode == "paper");
    }
    fs::write(
        dir.join("球面 & 分散.yu"),
        include_str!("../examples/variance.yu"),
    )
    .unwrap();
    for suffix in [vec![], vec!["out.html"], vec!["-o", "other name.html"]] {
        let result = app(dir)
            .args(["web", "--precompute", "球面 & 分散.yu"])
            .args(suffix)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
    let first = fs::read_to_string(dir.join("球面 & 分散.html")).unwrap();
    assert!(first.contains("<title>球面 &amp; 分散</title>"));
    assert!(!first.contains("<h1") && !first.contains("box-shadow"));
    assert!(first.contains("data-next="));
    assert!(!first.contains("Worker"));
    for name in ["out.html", "other name.html"] {
        assert_eq!(fs::read_to_string(dir.join(name)).unwrap(), first);
    }
}

#[test]
fn lazy_data_is_only_for_manuscript_controls() {
    let work = tempfile::tempdir().unwrap();
    let dir = work.path();
    fs::write(dir.join("page.yu"), "ignored").unwrap();
    fs::write(dir.join("page.html"), "published").unwrap();
    for args in [
        &["web", "--lazy-data", "page.yu"][..],
        &["paper", "--lazy-data", "--lazy-data", "page.yu"],
        &["paper", "--standalone", "--lazy-data", "page.yu"],
        &["paper", "--lazy-data", "--input", "p", "page.yu"],
        &["paper", "--input", "p", "--lazy-data", "page.yu"],
        &["paper", "--preset", "2", "--lazy-data", "page.yu"],
        &["paper", "--lazy-data", "--slider", "1", "page.yu"],
        &["paper", "--lazy-data", "page.yu", "page.html", "a", "b"],
    ] {
        let result = app(dir).args(args).output().unwrap();
        assert!(!result.status.success(), "{args:?}");
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(error.contains("usage: yulang"), "{args:?}: {error}");
        assert_eq!(
            fs::read_to_string(dir.join("page.html")).unwrap(),
            "published"
        );
    }
    assert_eq!(fs::read_dir(dir).unwrap().count(), 2);
}

#[test]
fn external_scripts_are_shared_by_precomputed_pages() {
    let test = tempfile::tempdir().unwrap();
    let dir = test.path();
    fs::write(dir.join("a.yu"), include_str!("../examples/variance.yu")).unwrap();
    fs::create_dir(dir.join("with space")).unwrap();
    for args in [
        ["--precompute", "--external-js", "a.yu", "with space/a.html"],
        ["--external-js", "--precompute", "a.yu", "with space/b.html"],
    ] {
        let result = app(dir).arg("web").args(args).output().unwrap();
        assert!(result.status.success(), "{result:?}");
    }
    let published = dir.join("with space");
    let html = fs::read_to_string(published.join("a.html")).unwrap();
    assert_eq!(html, fs::read_to_string(published.join("b.html")).unwrap());
    assert!(!html.contains("<script>"));
    assert!(html.contains("Var(√n X₁) = 2/3"));
    let file = html
        .split_once("<script src=\"")
        .unwrap()
        .1
        .split('"')
        .next()
        .unwrap();
    assert!(file.starts_with("yumark-events-") && file.ends_with(".js"));
    let js = fs::read_to_string(published.join(file)).unwrap();
    assert!(js.contains("button[data-next]") && !js.contains("Worker"));
    assert_eq!(fs::read_dir(published).unwrap().count(), 3);
}

#[test]
fn invalid_modes_or_inputs_preserve_an_existing_page() {
    let work = tempfile::tempdir().unwrap();
    let dir = work.path();
    fs::write(dir.join("book.yu"), include_str!("../examples/book.yu")).unwrap();
    let output = dir.join("book.html");
    fs::write(&output, "published").unwrap();
    for args in [
        &["web", "--precompute", "book.yu"][..],
        &["web", "book.yu", "-o"],
        &["web", "--external-js", "--standalone", "book.yu"],
        &["web", "--standalone", "--external-js", "book.yu"],
        &["paper", "--external-js", "--external-js", "book.yu"],
        &[
            "web",
            "--precompute",
            "--standalone",
            "book.yu",
            "book.html",
        ],
        &["web", "book.yu", "book.html", "extra"],
        &[
            "paper",
            "--slider",
            "absent",
            "book.yu",
            "book.html",
            "a",
            "b",
        ],
        &["paper", "book.html"],
        &["web", "--input", "other.txt", "book.yu"],
        &["paper", "--standalone", "book.yu"],
        &["paper", "--preset", "2", "book.yu"],
        &["web", "--preset", "2", "book.yu"],
        &["paper", "--input", "input", "--slider", "a", "book.yu"],
        &["paper", "--slider", "a", "--input", "input", "book.yu"],
        &["paper", "--input", "input", "book.yu", "book.html", "one"],
        &[
            "paper",
            "--external-js",
            "--standalone",
            "--input",
            "input",
            "book.yu",
        ],
    ] {
        let result = app(dir).args(args).output().unwrap();
        assert!(!result.status.success(), "unexpected success {args:?}");
        assert_eq!(fs::read_to_string(&output).unwrap(), "published");
    }
    assert_eq!(fs::read_dir(dir).unwrap().count(), 2);
}

#[test]
fn editable_inputs_are_distinct_utf8_siblings_and_never_the_output() {
    let work = tempfile::tempdir().unwrap();
    let dir = work.path();
    fs::write(dir.join("book.yu"), "ignored").unwrap();
    fs::write(dir.join("book.html"), "published").unwrap();
    fs::write(dir.join("data"), "first\n").unwrap();
    fs::write(dir.join("broken"), [0xff]).unwrap();
    fs::write(dir.join("nul"), [0]).unwrap();
    for (files, reason) in [
        (&["book.yu"][..], "distinct"),
        (&["book.html"], "distinct"),
        (&["label=book.html"], "distinct"),
        (&["data", "other=data"], "unique"),
        (&["missing"], "regular"),
        (&["other/missing"], "unique"),
        (&["../outside"], "unique"),
        (&["..\\outside"], "unique"),
        (&["=data"], "unique"),
        (&["broken"], "read input"),
        (&["nul"], "NUL"),
    ] {
        let mut cmd = app(dir);
        cmd.arg("paper");
        for file in files {
            cmd.args(["--input", *file]);
        }
        let result = cmd.arg("book.yu").output().unwrap();
        assert!(!result.status.success());
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(error.contains(reason), "{files:?} {error}");
        assert_eq!(
            fs::read_to_string(dir.join("book.html")).unwrap(),
            "published"
        );
    }
    assert_eq!(fs::read_dir(dir).unwrap().count(), 5);
}
